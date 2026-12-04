// Copyright (c) 2025 Jonas van den Berg
// This file is licensed under the BSD 3-Clause License.

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/sysctl.h>
#include <unistd.h>
#include <dlfcn.h>
#include <objc/message.h>
#include <objc/runtime.h>

#import <AppKit/AppKit.h>
#import <CoreFoundation/CoreFoundation.h>
#import <Foundation/Foundation.h>

#import "MediaRemote.h"
#import "MediaRemoteAdapter.h"
#import "MediaRemoteAdapterKeys.h"

static CFRunLoopRef _runLoop = NULL;
static dispatch_queue_t _queue;
static dispatch_block_t _debounce_block = NULL;
static pid_t _parentPID = 0;
static dispatch_source_t _parentMonitorTimer = NULL;
static dispatch_source_t _stdinSource = NULL;
static NSMutableData *_stdinBuffer = nil;

static void printOut(NSString *message) {
    fprintf(stdout, "%s\n", [message UTF8String]);
    fflush(stdout);
}

static void printErr(NSString *message) {
    fprintf(stderr, "%s\n", [message UTF8String]);
    fflush(stderr);
}

static void debugLog(NSString *format, ...) NS_FORMAT_FUNCTION(1, 2);
static void debugLog(NSString *format, ...) {
    static BOOL enabled;
    static dispatch_once_t once;
    dispatch_once(&once, ^{ enabled = getenv("MEDIAREMOTE_DEBUG") != NULL; });
    if (!enabled) return;
    va_list args;
    va_start(args, format);
    NSString *message = [[[NSString alloc] initWithFormat:format arguments:args] autorelease];
    va_end(args);
    printErr([@"debug: " stringByAppendingString:message]);
}

static NSString *formatError(NSError *error) {
    return
        [NSString stringWithFormat:@"%@ (%@:%ld)", [error localizedDescription],
                                   [error domain], (long)[error code]];
}

static NSString *serializeData(NSDictionary *data, BOOL diff) {
    NSError *error;
    NSDictionary *wrappedData = @{
        @"type" : @"data",
        @"diff" : @(diff),
        @"payload" : data,
    };
    NSData *serialized = [NSJSONSerialization dataWithJSONObject:wrappedData
                                                         options:0
                                                           error:&error];
    if (!serialized) {
        printErr([NSString stringWithFormat:@"Failed for serialize data: %@",
                                            formatError(error)]);
        return nil;
    }
    return [[NSString alloc] initWithData:serialized
                                 encoding:NSUTF8StringEncoding];
}

static NSMutableDictionary *
convertNowPlayingInformation(NSDictionary *information) {
    NSMutableDictionary *data = [NSMutableDictionary dictionary];

    void (^setKey)(id, id) = ^(id key, id fromKey) {
      id value = [NSNull null];
      if (information != nil) {
          id result =
              information[fromKey];
          if (result != nil) {
              value = result;
          }
      }
      [data setObject:value forKey:key];
    };

    void (^setValue)(id, id (^)(void)) = ^(id key, id (^evaluate)(void)) {
      id value = nil;
      if (information != nil) {
          value = evaluate();
      }
      if (value != nil) {
          [data setObject:value forKey:key];
      } else {
          [data setObject:[NSNull null] forKey:key];
      }
    };

    setKey((NSString *)kTitle, (id)kMRMediaRemoteNowPlayingInfoTitle);
    setKey((NSString *)kArtist, (id)kMRMediaRemoteNowPlayingInfoArtist);
    setKey((NSString *)kAlbum, (id)kMRMediaRemoteNowPlayingInfoAlbum);
    setValue((NSString *)kDurationMicros, ^id {
      id duration =
          information[(NSString *)kMRMediaRemoteNowPlayingInfoDuration];
      if (duration != nil) {
          NSTimeInterval durationMicros = [duration doubleValue] * 1000 * 1000;
          if (isinf(durationMicros) || isnan(durationMicros)) {
              return nil;
          }
          return @(floor(durationMicros));
      }
      return nil;
    });
    setValue((NSString *)kElapsedTimeMicros, ^id {
      id elapsedTimeValue =
          information[(NSString *)kMRMediaRemoteNowPlayingInfoElapsedTime];
      if (elapsedTimeValue != nil) {
          NSTimeInterval elapsedTimeMicros =
              [elapsedTimeValue doubleValue] * 1000 * 1000;
          if (isinf(elapsedTimeMicros) || isnan(elapsedTimeMicros)) {
              return nil;
          }
          return @(floor(elapsedTimeMicros));
      }
      return nil;
    });
    setValue((NSString *)kTimestampEpochMicros, ^id {
      NSDate *timestampValue =
          information[(NSString *)kMRMediaRemoteNowPlayingInfoTimestamp];
      if (timestampValue != nil) {
          NSTimeInterval timestampEpoch = [timestampValue timeIntervalSince1970];
          NSTimeInterval timestampEpochMicro = timestampEpoch * 1000 * 1000;
          return @(floor(timestampEpochMicro));
      }
      return nil;
    });
    setKey((NSString *)kArtworkMimeType,
           (id)kMRMediaRemoteNowPlayingInfoArtworkMIMEType);
    setValue((NSString *)kArtworkDataBase64, ^id {
      NSData *artworkDataValue =
          (NSData *)information[(NSString *)kMRMediaRemoteNowPlayingInfoArtworkData];
      if (artworkDataValue != nil) {
          return [artworkDataValue base64EncodedStringWithOptions:0];
      }
      return nil;
    });
    setValue((NSString *)kShuffleMode, ^id {
      NSNumber *mode = information[(NSString *)kMRMediaRemoteNowPlayingInfoShuffleMode];
      return mode;
    });
    setValue((NSString *)kRepeatMode, ^id {
      NSNumber *mode = information[(NSString *)kMRMediaRemoteNowPlayingInfoRepeatMode];
      return mode;
    });
    setValue((NSString *)kPlaybackRate, ^id {
      NSNumber *rate = information[(NSString *)kMRMediaRemoteNowPlayingInfoPlaybackRate];
      return rate;
    });
    setKey((NSString *)kContentItemIdentifier, (id)kMRMediaRemoteNowPlayingInfoContentItemIdentifier);
    setKey((NSString *)kAlbumiTunesStoreAdamIdentifier, (id)kMRMediaRemoteNowPlayingInfoAlbumiTunesStoreAdamIdentifier);

    return data;
}

// Always sends the full data payload.
static void printData(NSDictionary *data) {
    NSString *serialized = serializeData(data, false);
    if (serialized != nil) {
        printOut(serialized);
    }
}

static void appForPID(int pid, void (^block)(NSRunningApplication *)) {
    if (pid <= 0) return;
    NSRunningApplication *process =
        [NSRunningApplication runningApplicationWithProcessIdentifier:pid];
    if (process != nil && process.bundleIdentifier != nil) {
        block(process);
    }
}

// Last emitted state, so the periodic resync stays quiet when nothing
// changed. Only touched on _queue.
static NSString *_lastSignature = nil;
// Artwork often lands after the metadata; recheck until it arrives.
static BOOL _lastEmitHadArtwork = NO;

static void setLastSignature(NSString *signature) {
    [_lastSignature release];
    _lastSignature = [signature copy];
}

static void printNil(void) {
    setLastSignature(@"NIL");
    _lastEmitHadArtwork = NO;
    printOut(@"NIL");
}

static BOOL hasTitle(NSDictionary *nowPlayingInfo) {
    id title = nowPlayingInfo[(NSString *)kMRMediaRemoteNowPlayingInfoTitle];
    return [title isKindOfClass:[NSString class]] && [(NSString *)title length] > 0;
}

// Converts, filters, and prints the final JSON data. identity holds the
// bundleIdentifier/applicationName/PID keys of the source app, if known.
static void processNowPlayingInfoWithIdentity(NSDictionary *nowPlayingInfo, BOOL isPlaying, NSDictionary *identity) {
    if (nowPlayingInfo == nil || [nowPlayingInfo count] == 0) {
        printNil();
        return;
    }
    if (!hasTitle(nowPlayingInfo)) return;

    NSMutableDictionary *data = convertNowPlayingInformation(nowPlayingInfo);
    [data setObject:@(isPlaying) forKey:(NSString *)kIsPlaying];
    if (identity) {
        [data addEntriesFromDictionary:identity];
    }

    printData(data);
}

static NSDictionary *identityForApplication(NSRunningApplication *application) {
    if (application == nil) return nil;
    return @{
        (NSString *)kBundleIdentifier : application.bundleIdentifier,
        (NSString *)kApplicationName : application.localizedName ?: application.bundleIdentifier,
        (NSString *)kPID : [NSString stringWithFormat:@"%d", application.processIdentifier],
    };
}

// Centralized function to process track info.
static void processNowPlayingInfo(NSDictionary *nowPlayingInfo, BOOL isPlaying, NSRunningApplication *application) {
    processNowPlayingInfoWithIdentity(nowPlayingInfo, isPlaying, identityForApplication(application));
}

static void callDone(dispatch_block_t done) {
    if (done) done();
}

// Legacy path: reads only the system-elected now-playing client. Used when
// the per-player API is unavailable.
static void fetchAndProcess(int pid, dispatch_block_t done) {
    MRMediaRemoteGetNowPlayingInfo(_queue, ^(CFDictionaryRef information) {
        if (information == NULL) {
            printNil();
            callDone(done);
            return;
        }
        NSDictionary *infoDict = [(__bridge NSDictionary *)information copy];
        MRMediaRemoteGetNowPlayingApplicationIsPlaying(_queue, ^(Boolean isPlaying) {
            void (^processWithPid)(int) = ^(int finalPid) {
                if (finalPid > 0) {
                    __block bool appFound = false;
                    appForPID(finalPid, ^(NSRunningApplication *process) {
                        appFound = true;
                        processNowPlayingInfo(infoDict, isPlaying, process);
                    });
                    if (!appFound) {
                        processNowPlayingInfo(infoDict, isPlaying, nil);
                    }
                } else {
                    processNowPlayingInfo(infoDict, isPlaying, nil);
                }
                callDone(done);
            };

            if (pid > 0) {
                processWithPid(pid);
            } else {
                MRMediaRemoteGetNowPlayingApplicationPID(_queue, ^(int fetchedPid) {
                    processWithPid(fetchedPid);
                });
            }
        });
    });
}

#pragma mark - Per-player resolution

// The system elects one "now playing" client. On macOS 27 that election
// stays with the last client that started playing, even after it pauses
// while another app keeps playing. Reading every client's own player and
// choosing here keeps a still-playing app visible.

typedef void (*MRGetClientsFn)(dispatch_queue_t, void (^)(CFArrayRef));
typedef void (*MRGetInfoForPlayerFn)(id, Boolean, dispatch_queue_t, void (^)(CFDictionaryRef, void *));
typedef void (*MRGetStateForPlayerFn)(id, dispatch_queue_t, void (^)(unsigned int));
typedef id (*MRGetLocalOriginFn)(void);

static const unsigned int kMRPlaybackStatePlaying = 1;

static MRGetClientsFn _getClients = NULL;
static MRGetInfoForPlayerFn _getInfoForPlayer = NULL;
static MRGetStateForPlayerFn _getStateForPlayer = NULL;
static MRGetLocalOriginFn _getLocalOrigin = NULL;

// Lowercased bundle identifier to prefer, or nil to choose automatically.
// Only touched on _queue after bootstrap.
static NSString *_preferredBundleId = nil;

static void setPreferredBundleId(NSString *bundleId) {
    NSString *trimmed = [bundleId stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceAndNewlineCharacterSet]];
    [_preferredBundleId release];
    _preferredBundleId = nil;
    if (trimmed.length > 0 && ![trimmed isEqualToString:@"any"]) {
        _preferredBundleId = [[trimmed lowercaseString] copy];
    }
}

static BOOL perPlayerAvailable(void) {
    static BOOL available = NO;
    static dispatch_once_t once;
    dispatch_once(&once, ^{
        // Signatures were read from macOS 27, where the sticky election
        // appears. Older systems keep the elected-client path.
        NSOperatingSystemVersion minimum = {27, 0, 0};
        if (![[NSProcessInfo processInfo] isOperatingSystemAtLeastVersion:minimum]) return;
        if (getenv("MEDIAREMOTE_DISABLE_PER_PLAYER") != NULL) return;
        void *handle = dlopen("/System/Library/PrivateFrameworks/MediaRemote.framework/MediaRemote", RTLD_NOW);
        if (!handle) return;
        _getClients = (MRGetClientsFn)dlsym(handle, "MRMediaRemoteGetNowPlayingClients");
        _getInfoForPlayer = (MRGetInfoForPlayerFn)dlsym(handle, "MRMediaRemoteGetNowPlayingInfoForPlayer");
        _getStateForPlayer = (MRGetStateForPlayerFn)dlsym(handle, "MRMediaRemoteGetPlaybackStateForPlayer");
        _getLocalOrigin = (MRGetLocalOriginFn)dlsym(handle, "MRMediaRemoteGetLocalOrigin");
        Class pathClass = objc_getClass("MRPlayerPath");
        available = _getClients && _getInfoForPlayer && _getStateForPlayer && pathClass &&
            [pathClass instancesRespondToSelector:NSSelectorFromString(@"initWithOrigin:client:player:")];
    });
    return available;
}

static id clientValue(id client, NSString *key) {
    if (![client respondsToSelector:NSSelectorFromString(key)]) return nil;
    return [client valueForKey:key];
}

// Returns nil if MediaRemote rejects the client (it throws on type
// mismatches); callers fall back to the elected-client path.
static id playerPathForClient(id client) {
    @try {
        id origin = _getLocalOrigin ? _getLocalOrigin() : nil;
        id path = ((id (*)(id, SEL, id, id, id))objc_msgSend)(
            [objc_getClass("MRPlayerPath") alloc],
            NSSelectorFromString(@"initWithOrigin:client:player:"),
            origin, client, nil);
        return [path autorelease];
    } @catch (NSException *exception) {
        printErr([NSString stringWithFormat:@"MRPlayerPath failed: %@", exception.reason]);
        return nil;
    }
}

// Web content plays from a helper process (com.apple.WebKit.GPU); report
// the app that owns it.
static NSString *effectiveBundleId(id client) {
    NSString *parent = clientValue(client, @"parentApplicationBundleIdentifier");
    if ([parent isKindOfClass:[NSString class]] && parent.length > 0) return parent;
    NSString *bundle = clientValue(client, @"bundleIdentifier");
    return [bundle isKindOfClass:[NSString class]] ? bundle : nil;
}

static int clientPID(id client) {
    NSNumber *pid = clientValue(client, @"processIdentifier");
    return [pid isKindOfClass:[NSNumber class]] ? pid.intValue : 0;
}

static NSDictionary *identityForClient(id client) {
    NSString *bundleId = effectiveBundleId(client);
    NSString *name = nil;
    int pid = clientPID(client);
    if (bundleId) {
        NSRunningApplication *app = [[NSRunningApplication runningApplicationsWithBundleIdentifier:bundleId] firstObject];
        if (app) {
            name = app.localizedName;
            pid = app.processIdentifier;
        }
    }
    if (name == nil) {
        NSString *displayName = clientValue(client, @"displayName");
        if ([displayName isKindOfClass:[NSString class]]) name = displayName;
    }
    NSMutableDictionary *identity = [NSMutableDictionary dictionary];
    if (bundleId) identity[(NSString *)kBundleIdentifier] = bundleId;
    if (name) identity[(NSString *)kApplicationName] = name;
    if (pid > 0) identity[(NSString *)kPID] = [NSString stringWithFormat:@"%d", pid];
    return identity;
}

// Preferred app (playing first), then the elected client if it is
// playing, then any playing client, then the elected client.
static NSUInteger chooseClient(NSArray *clients, NSArray<NSNumber *> *states, int electedPID) {
    NSInteger elected = -1, firstPlaying = -1, preferred = -1, preferredPlaying = -1;
    for (NSUInteger i = 0; i < clients.count; i++) {
        id client = clients[i];
        BOOL playing = states[i].unsignedIntValue == kMRPlaybackStatePlaying;
        if (elected < 0 && electedPID > 0 && clientPID(client) == electedPID) elected = (NSInteger)i;
        if (firstPlaying < 0 && playing) firstPlaying = (NSInteger)i;
        if (_preferredBundleId && [[effectiveBundleId(client) lowercaseString] isEqualToString:_preferredBundleId]) {
            if (preferred < 0) preferred = (NSInteger)i;
            if (preferredPlaying < 0 && playing) preferredPlaying = (NSInteger)i;
        }
    }
    if (preferredPlaying >= 0) return (NSUInteger)preferredPlaying;
    if (preferred >= 0) return (NSUInteger)preferred;
    if (elected >= 0 && states[elected].unsignedIntValue == kMRPlaybackStatePlaying) return (NSUInteger)elected;
    if (firstPlaying >= 0) return (NSUInteger)firstPlaying;
    if (elected >= 0) return (NSUInteger)elected;
    return 0;
}

// Where playback is anchored, coarsely: the wall time the track would have
// started while playing, the position while paused. Steady playback keeps
// it constant; a seek or restart moves it.
static NSString *playbackAnchor(NSDictionary *info) {
    double elapsed = [info[(NSString *)kMRMediaRemoteNowPlayingInfoElapsedTime] doubleValue];
    double rate = [info[(NSString *)kMRMediaRemoteNowPlayingInfoPlaybackRate] doubleValue];
    NSDate *timestamp = info[(NSString *)kMRMediaRemoteNowPlayingInfoTimestamp];
    if (rate > 0 && [timestamp isKindOfClass:[NSDate class]]) {
        return [NSString stringWithFormat:@"t%.0f", floor(([timestamp timeIntervalSince1970] - elapsed / rate) / 5)];
    }
    return [NSString stringWithFormat:@"p%.0f", floor(elapsed / 5)];
}

// Identity of a payload without artwork or raw elapsed time, so a periodic
// resync does not re-emit for a player that is only advancing.
static NSString *signatureFor(NSDictionary *info, BOOL isPlaying, NSDictionary *identity) {
    NSArray *keys = @[
        (NSString *)kMRMediaRemoteNowPlayingInfoTitle,
        (NSString *)kMRMediaRemoteNowPlayingInfoArtist,
        (NSString *)kMRMediaRemoteNowPlayingInfoAlbum,
        (NSString *)kMRMediaRemoteNowPlayingInfoDuration,
        (NSString *)kMRMediaRemoteNowPlayingInfoPlaybackRate,
        (NSString *)kMRMediaRemoteNowPlayingInfoContentItemIdentifier,
        @"kMRMediaRemoteNowPlayingInfoArtworkIdentifier",
    ];
    NSMutableArray *parts = [NSMutableArray arrayWithCapacity:keys.count + 2];
    for (NSString *key in keys) {
        id value = info[key];
        [parts addObject:value ? [value description] : @""];
    }
    [parts addObject:isPlaying ? @"1" : @"0"];
    [parts addObject:identity[(NSString *)kBundleIdentifier] ?: @""];
    [parts addObject:playbackAnchor(info)];
    return [parts componentsJoinedByString:@"\x1f"];
}

static void emitForClient(id client, BOOL isPlaying, BOOL force, dispatch_block_t done) {
    id path = playerPathForClient(client);
    if (path == nil) {
        fetchAndProcess(0, done);
        return;
    }
    NSDictionary *identity = identityForClient(client);
    // Metadata first, without artwork: cheap enough to poll.
    _getInfoForPlayer(path, false, _queue, ^(CFDictionaryRef information, void *error) {
        NSDictionary *info = (NSDictionary *)information;
        debugLog(@"info %@ keys=%lu", identity[(NSString *)kBundleIdentifier], (unsigned long)info.count);
        if (info.count == 0) {
            if (force || ![_lastSignature isEqualToString:@"NIL"]) printNil();
            callDone(done);
            return;
        }
        if (!hasTitle(info)) {
            // A player with no current item (queue ended) still lists a
            // client. Say nothing is playing, or the last track looks live.
            if (!isPlaying && (force || ![_lastSignature isEqualToString:@"NIL"])) printNil();
            callDone(done);
            return;
        }
        NSString *signature = signatureFor(info, isPlaying, identity);
        BOOL unchanged = !force && [signature isEqualToString:_lastSignature];
        if (unchanged && _lastEmitHadArtwork) {
            callDone(done);
            return;
        }
        _getInfoForPlayer(path, true, _queue, ^(CFDictionaryRef fullInformation, void *fullError) {
            NSDictionary *full = fullInformation ? (NSDictionary *)fullInformation : info;
            BOOL hasArtwork = [full[(NSString *)kMRMediaRemoteNowPlayingInfoArtworkData] length] > 0;
            if (unchanged && !hasArtwork) {
                callDone(done);
                return;
            }
            setLastSignature(signature);
            _lastEmitHadArtwork = hasArtwork;
            processNowPlayingInfoWithIdentity(full, isPlaying, identity);
            callDone(done);
        });
    });
}

// Resolves which client to report and prints it. force re-emits even when
// nothing changed (events, explicit requests); the periodic resync does not.
static void resolveAndEmit(BOOL force, dispatch_block_t done) {
    if (!perPlayerAvailable()) {
        fetchAndProcess(0, done);
        return;
    }
    debugLog(@"resolve force=%d", force);
    _getClients(_queue, ^(CFArrayRef clientsRef) {
        NSArray *clients = clientsRef ? [[(NSArray *)clientsRef copy] autorelease] : @[];
        debugLog(@"clients=%lu", (unsigned long)clients.count);
        if (clients.count == 0) {
            fetchAndProcess(0, done);
            return;
        }
        MRMediaRemoteGetNowPlayingApplicationPID(_queue, ^(int electedPID) {
            NSMutableArray<NSNumber *> *states = [NSMutableArray arrayWithCapacity:clients.count];
            for (NSUInteger i = 0; i < clients.count; i++) [states addObject:@0];
            dispatch_group_t group = dispatch_group_create();
            for (NSUInteger i = 0; i < clients.count; i++) {
                id path = playerPathForClient(clients[i]);
                if (path == nil) continue; // stays 0: not playing
                dispatch_group_enter(group);
                debugLog(@"state request %@", effectiveBundleId(clients[i]));
                _getStateForPlayer(path, _queue, ^(unsigned int state) {
                    debugLog(@"state %@ = %u", effectiveBundleId(clients[i]), state);
                    states[i] = @(state);
                    dispatch_group_leave(group);
                });
            }
            dispatch_group_notify(group, _queue, ^{
                NSUInteger index = chooseClient(clients, states, electedPID);
                debugLog(@"chose %@ elected=%d", effectiveBundleId(clients[index]), electedPID);
                BOOL playing = states[index].unsignedIntValue == kMRPlaybackStatePlaying;
                emitForClient(clients[index], playing, force, done);
            });
            dispatch_release(group);
        });
    });
}

// Check if parent process is still alive
static void checkParentProcess(void) {
    if (_parentPID > 0) {
        // Use kill(pid, 0) to check if process exists without sending a signal
        if (kill(_parentPID, 0) != 0) {
            // Parent process is dead, terminate this process
            printErr(@"Parent process died, terminating");
            exit(0);
        }
    }
}

// Set up periodic parent process monitoring
static void setupParentMonitoring(void) {
    _parentPID = getppid(); // Get parent process ID

    // Create a timer that checks parent process every 5 seconds
    _parentMonitorTimer = dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, _queue);
    if (_parentMonitorTimer) {
        dispatch_source_set_timer(_parentMonitorTimer,
                                 dispatch_time(DISPATCH_TIME_NOW, 5 * NSEC_PER_SEC),
                                 5 * NSEC_PER_SEC,
                                 1 * NSEC_PER_SEC);

        dispatch_source_set_event_handler(_parentMonitorTimer, ^{
            checkParentProcess();
        });

        dispatch_resume(_parentMonitorTimer);
    }
}

// C function implementations to be called from Perl
void bootstrap(void) {
    _queue = dispatch_queue_create("mediaremote-adapter", DISPATCH_QUEUE_SERIAL);

    const char *preferred = getenv("MEDIAREMOTE_PREFERRED_BUNDLE_ID");
    if (preferred != NULL) {
        setPreferredBundleId([NSString stringWithUTF8String:preferred]);
    }

    // Set up parent process monitoring
    setupParentMonitoring();
}

static void executeInlineCommand(NSString *line) {
    NSString *trimmed = [line stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceAndNewlineCharacterSet]];
    if (trimmed.length == 0) return;

    NSArray<NSString *> *parts = [trimmed componentsSeparatedByString:@" "];
    NSString *cmd = parts[0];

    if ([cmd isEqualToString:@"play"]) {
        MRMediaRemoteSendCommand(kMRPlay, nil);
    } else if ([cmd isEqualToString:@"pause"]) {
        MRMediaRemoteSendCommand(kMRPause, nil);
    } else if ([cmd isEqualToString:@"toggle_play_pause"]) {
        MRMediaRemoteSendCommand(kMRTogglePlayPause, nil);
    } else if ([cmd isEqualToString:@"next_track"]) {
        MRMediaRemoteSendCommand(kMRNextTrack, nil);
    } else if ([cmd isEqualToString:@"previous_track"]) {
        MRMediaRemoteSendCommand(kMRPreviousTrack, nil);
    } else if ([cmd isEqualToString:@"stop"]) {
        MRMediaRemoteSendCommand(kMRStop, nil);
    } else if ([cmd isEqualToString:@"toggle_shuffle"]) {
        MRMediaRemoteSendCommand(kMRToggleShuffle, nil);
    } else if ([cmd isEqualToString:@"toggle_repeat"]) {
        MRMediaRemoteSendCommand(kMRToggleRepeat, nil);
    } else if ([cmd isEqualToString:@"start_forward_seek"]) {
        MRMediaRemoteSendCommand(kMRStartForwardSeek, nil);
    } else if ([cmd isEqualToString:@"end_forward_seek"]) {
        MRMediaRemoteSendCommand(kMREndForwardSeek, nil);
    } else if ([cmd isEqualToString:@"start_backward_seek"]) {
        MRMediaRemoteSendCommand(kMRStartBackwardSeek, nil);
    } else if ([cmd isEqualToString:@"end_backward_seek"]) {
        MRMediaRemoteSendCommand(kMREndBackwardSeek, nil);
    } else if ([cmd isEqualToString:@"go_back_fifteen_seconds"]) {
        MRMediaRemoteSendCommand(kMRGoBackFifteenSeconds, nil);
    } else if ([cmd isEqualToString:@"skip_fifteen_seconds"]) {
        MRMediaRemoteSendCommand(kMRSkipFifteenSeconds, nil);
    } else if ([cmd isEqualToString:@"like_track"]) {
        MRMediaRemoteSendCommand(kMRLikeTrack, nil);
    } else if ([cmd isEqualToString:@"ban_track"]) {
        MRMediaRemoteSendCommand(kMRBanTrack, nil);
    } else if ([cmd isEqualToString:@"add_to_wish_list"]) {
        MRMediaRemoteSendCommand(kMRAddTrackToWishList, nil);
    } else if ([cmd isEqualToString:@"remove_from_wish_list"]) {
        MRMediaRemoteSendCommand(kMRRemoveTrackFromWishList, nil);
    } else if ([cmd isEqualToString:@"set_time"] && parts.count >= 2) {
        MRMediaRemoteSetElapsedTime([parts[1] doubleValue]);
    } else if ([cmd isEqualToString:@"set_shuffle_mode"] && parts.count >= 2) {
        MRMediaRemoteSetShuffleMode([parts[1] intValue]);
    } else if ([cmd isEqualToString:@"set_repeat_mode"] && parts.count >= 2) {
        MRMediaRemoteSetRepeatMode([parts[1] intValue]);
    } else if ([cmd isEqualToString:@"set_preferred_bundle"]) {
        setPreferredBundleId(parts.count >= 2 ? parts[1] : nil);
        resolveAndEmit(YES, nil);
    } else {
        printErr([NSString stringWithFormat:@"Unknown inline command: %@", cmd]);
    }
}

static void setupStdinReader(void) {
    _stdinBuffer = [[NSMutableData alloc] init];

    int flags = fcntl(STDIN_FILENO, F_GETFL, 0);
    if (flags >= 0) {
        fcntl(STDIN_FILENO, F_SETFL, flags | O_NONBLOCK);
    }

    _stdinSource = dispatch_source_create(DISPATCH_SOURCE_TYPE_READ, STDIN_FILENO, 0, _queue);
    if (_stdinSource == NULL) return;

    dispatch_source_set_event_handler(_stdinSource, ^{
        char buf[1024];
        while (1) {
            ssize_t n = read(STDIN_FILENO, buf, sizeof(buf));
            if (n > 0) {
                [_stdinBuffer appendBytes:buf length:(NSUInteger)n];
                continue;
            }
            if (n == 0) {
                // EOF: parent closed stdin. Stop reading further.
                dispatch_source_cancel(_stdinSource);
                break;
            }
            // n < 0
            if (errno == EAGAIN || errno == EWOULDBLOCK) break;
            if (errno == EINTR) continue;
            dispatch_source_cancel(_stdinSource);
            break;
        }

        while (1) {
            const char *bytes = (const char *)[_stdinBuffer bytes];
            NSUInteger len = [_stdinBuffer length];
            NSUInteger i = 0;
            while (i < len && bytes[i] != '\n') i++;
            if (i >= len) break;
            NSString *line = [[NSString alloc] initWithBytes:bytes
                                                      length:i
                                                    encoding:NSUTF8StringEncoding];
            [_stdinBuffer replaceBytesInRange:NSMakeRange(0, i + 1)
                                    withBytes:NULL
                                       length:0];
            if (line != nil) {
                executeInlineCommand(line);
                [line release];
            }
        }
    });

    dispatch_resume(_stdinSource);
}

void loop(void) {
    _runLoop = CFRunLoopGetCurrent();

    setupStdinReader();

    MRMediaRemoteRegisterForNowPlayingNotifications(
        dispatch_get_global_queue(DISPATCH_QUEUE_PRIORITY_DEFAULT, 0));

    // --- Initial Fetch ---
    // Fetch the current state immediately when the loop starts, so we don't
    // have to wait for a media change event.
    // We schedule this on our serial queue to ensure the run loop is active.
    dispatch_async(_queue, ^{
        resolveAndEmit(YES, nil);
    });

    // A non-elected player's changes do not reliably post notifications,
    // so resync periodically. Quiet unless the resolved state changed.
    if (perPlayerAvailable()) {
        dispatch_source_t resync = dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, _queue);
        dispatch_source_set_timer(resync,
                                  dispatch_time(DISPATCH_TIME_NOW, 3 * NSEC_PER_SEC),
                                  3 * NSEC_PER_SEC,
                                  1 * NSEC_PER_SEC);
        dispatch_source_set_event_handler(resync, ^{
            resolveAndEmit(NO, nil);
        });
        dispatch_resume(resync);
    }

    void (^handler)(NSNotification *) = ^(NSNotification *notification) {
      // If there's an existing block scheduled, cancel it.
      if (_debounce_block) {
          dispatch_block_cancel(_debounce_block);
      }

      // Create a new block to be executed after the delay.
      _debounce_block = dispatch_block_create(0, ^{
          if (perPlayerAvailable()) {
              resolveAndEmit(YES, nil);
          } else {
              id pidValue = notification.userInfo[(NSString *)kMRMediaRemoteNowPlayingApplicationPIDUserInfoKey];
              int pid = (pidValue != nil) ? [pidValue intValue] : 0;
              fetchAndProcess(pid, nil);
          }
      });
      
      // Schedule the new block to run after a 100ms delay.
      dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(0.1 * NSEC_PER_SEC)), _queue, _debounce_block);
    };
    
    [[NSNotificationCenter defaultCenter]
        addObserverForName:(NSString *)kMRMediaRemoteNowPlayingInfoDidChangeNotification
                    object:nil
                     queue:nil
                usingBlock:handler];

    // Some players (notably browser media sessions) do not always emit
    // kMRMediaRemoteNowPlayingInfoDidChangeNotification for play/pause toggles.
    // Listening to the dedicated isPlaying notification keeps the exported
    // TrackInfo payload in sync for pause/resume automation logic.
    [[NSNotificationCenter defaultCenter]
        addObserverForName:(NSString *)kMRMediaRemoteNowPlayingApplicationIsPlayingDidChangeNotification
                    object:nil
                     queue:nil
                usingBlock:handler];

    CFRunLoopRun();
}

void play(void) {
    MRMediaRemoteSendCommand(kMRPlay, nil);
}

void pause_command(void) {
    MRMediaRemoteSendCommand(kMRPause, nil);
}

void toggle_play_pause(void) {
    MRMediaRemoteSendCommand(kMRTogglePlayPause, nil);
}

void next_track(void) {
    MRMediaRemoteSendCommand(kMRNextTrack, nil);
}

void previous_track(void) {
    MRMediaRemoteSendCommand(kMRPreviousTrack, nil);
}

void stop_command(void) {
    MRMediaRemoteSendCommand(kMRStop, nil);
}

void toggle_shuffle(void) {
    MRMediaRemoteSendCommand(kMRToggleShuffle, nil);
}

void toggle_repeat(void) {
    MRMediaRemoteSendCommand(kMRToggleRepeat, nil);
}

void start_forward_seek(void) {
    MRMediaRemoteSendCommand(kMRStartForwardSeek, nil);
}

void end_forward_seek(void) {
    MRMediaRemoteSendCommand(kMREndForwardSeek, nil);
}

void start_backward_seek(void) {
    MRMediaRemoteSendCommand(kMRStartBackwardSeek, nil);
}

void end_backward_seek(void) {
    MRMediaRemoteSendCommand(kMREndBackwardSeek, nil);
}

void go_back_fifteen_seconds(void) {
    MRMediaRemoteSendCommand(kMRGoBackFifteenSeconds, nil);
}

void skip_fifteen_seconds(void) {
    MRMediaRemoteSendCommand(kMRSkipFifteenSeconds, nil);
}

void like_track(void) {
    MRMediaRemoteSendCommand(kMRLikeTrack, nil);
}

void ban_track(void) {
    MRMediaRemoteSendCommand(kMRBanTrack, nil);
}

void add_to_wish_list(void) {
    MRMediaRemoteSendCommand(kMRAddTrackToWishList, nil);
}

void remove_from_wish_list(void) {
    MRMediaRemoteSendCommand(kMRRemoveTrackFromWishList, nil);
}

void set_time_from_env(void) {
    const char *timeStr = getenv("MEDIAREMOTE_SET_TIME");
    if (timeStr == NULL) {
        return;
    }

    double time = atof(timeStr);
    MRMediaRemoteSetElapsedTime(time);
}

void set_shuffle_mode(void) {
    const char *modeStr = getenv("MEDIAREMOTE_SET_SHUFFLE_MODE");
    if (modeStr == NULL) {
        return;
    }

    int mode = atoi(modeStr);
    MRMediaRemoteSetShuffleMode(mode);
}

void set_repeat_mode(void) {
    const char *modeStr = getenv("MEDIAREMOTE_SET_REPEAT_MODE");
    if (modeStr == NULL) {
        return;
    }

    int mode = atoi(modeStr);
    MRMediaRemoteSetRepeatMode(mode);
}

void get(void) {
    __block BOOL completed = NO;

    if (perPlayerAvailable()) {
        dispatch_async(_queue, ^{
            resolveAndEmit(YES, ^{ completed = YES; });
        });
        NSDate *deadline = [NSDate dateWithTimeIntervalSinceNow:2.0];
        while (!completed && [[NSDate date] compare:deadline] == NSOrderedAscending) {
            [[NSRunLoop currentRunLoop] runMode:NSDefaultRunLoopMode beforeDate:[NSDate dateWithTimeIntervalSinceNow:0.1]];
        }
        return;
    }

    MRMediaRemoteGetNowPlayingInfo(_queue, ^(CFDictionaryRef information) {
        if (information == NULL) {
            printOut(@"NIL");
            completed = YES;
            return;
        }
        NSDictionary *infoDict = [(__bridge NSDictionary *)information copy];
        MRMediaRemoteGetNowPlayingApplicationIsPlaying(_queue, ^(Boolean isPlaying) {
            MRMediaRemoteGetNowPlayingApplicationPID(_queue, ^(int fetchedPid) {
                if (fetchedPid > 0) {
                    __block bool appFound = false;
                    appForPID(fetchedPid, ^(NSRunningApplication *process) {
                        appFound = true;
                        processNowPlayingInfo(infoDict, isPlaying, process);
                    });
                    if (!appFound) {
                        processNowPlayingInfo(infoDict, isPlaying, nil);
                    }
                } else {
                    processNowPlayingInfo(infoDict, isPlaying, nil);
                }
                completed = YES;
            });
        });
    });

    // Wait for completion with timeout
    NSDate *timeout = [NSDate dateWithTimeIntervalSinceNow:2.0];
    while (!completed && [[NSDate date] compare:timeout] == NSOrderedAscending) {
        [[NSRunLoop currentRunLoop] runMode:NSDefaultRunLoopMode beforeDate:[NSDate dateWithTimeIntervalSinceNow:0.1]];
    }
} 
