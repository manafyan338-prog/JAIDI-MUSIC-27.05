package com.jaidimusic.app.service;

import android.app.Notification;
import android.app.NotificationChannel;
import android.app.NotificationManager;
import android.app.PendingIntent;
import android.app.Service;
import android.bluetooth.BluetoothDevice;
import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;
import android.content.IntentFilter;
import android.content.SharedPreferences;
import android.content.pm.ServiceInfo;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.media.AudioAttributes;
import android.media.AudioFocusRequest;
import android.media.AudioManager;
import android.Manifest;
import android.content.pm.PackageManager;
import android.media.MediaPlayer;
import android.media.audiofx.Visualizer;
import android.media.PlaybackParams;
import android.net.Uri;
import android.os.Binder;
import android.os.Build;
import android.os.Handler;
import android.os.IBinder;
import android.os.Looper;
import android.os.PowerManager;
import android.util.LruCache;
import android.support.v4.media.MediaMetadataCompat;
import android.support.v4.media.session.MediaSessionCompat;
import android.support.v4.media.session.PlaybackStateCompat;

import androidx.annotation.Nullable;
import androidx.core.app.NotificationCompat;
import androidx.core.content.ContextCompat;

import com.jaidimusic.app.MainActivity;
import com.jaidimusic.app.R;
import com.jaidimusic.app.data.MediaScannerHelper;
import com.jaidimusic.app.model.SongItem;
import com.jaidimusic.app.widget.JaidiCompactWidgetProvider;
import com.jaidimusic.app.widget.JaidiWideWidgetProvider;

import org.json.JSONObject;

import java.io.File;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.Set;
import java.util.List;
import java.util.Random;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.atomic.AtomicInteger;

public class MusicPlaybackService extends Service {
    public static final String CHANNEL_ID = "jaidi_music_playback";
    public static final int NOTIFICATION_ID = 1001;
    public static final String ACTION_PLAY_PAUSE = "com.jaidimusic.action.PLAY_PAUSE";
    public static final String ACTION_NEXT = "com.jaidimusic.action.NEXT";
    public static final String ACTION_PREV = "com.jaidimusic.action.PREV";
    public static final String ACTION_STOP = "com.jaidimusic.action.STOP";
    public static final String ACTION_TOGGLE_SHUFFLE = "com.jaidimusic.action.TOGGLE_SHUFFLE";
    public static final String ACTION_CYCLE_REPEAT = "com.jaidimusic.action.CYCLE_REPEAT";

    public static final String KEY_SPEED = "playback_speed";
    public static final String KEY_PITCH = "playback_pitch";
    public static final String KEY_CROSSFADE_SEC = "crossfade_sec";
    public static final String KEY_GAPLESS = "gapless_enabled";
    public static final String KEY_HEADSET_AUTO_PAUSE = "headset_auto_pause";
    public static final String KEY_HEADSET_AUTO_RESUME = "headset_auto_resume";

    public interface PlaybackListener {
        void onStateChanged();
    }

    public interface VisualizerListener {
        void onBands(float[] bands);
    }

    public class LocalBinder extends Binder {
        public MusicPlaybackService getService() {
            return MusicPlaybackService.this;
        }
    }

    private final IBinder binder = new LocalBinder();
    private final ExecutorService artExecutor = Executors.newSingleThreadExecutor();
    private final Handler mainHandler = new Handler(Looper.getMainLooper());
    private final Random random = new Random();

    private MediaPlayer mediaPlayer;
    private MediaPlayer nextMediaPlayer;
    private boolean isNextPrepared = false;
    private String nextPreparedPath = null;
    private int fadeGeneration = 0;
    private boolean crossfadeOutStarted = false;
    private MediaSessionCompat mediaSession;
    private AudioManager audioManager;
    private AudioFocusRequest focusRequest;

    private final List<SongItem> queue = new ArrayList<>();
    private final List<Integer> shuffledOrder = new ArrayList<>();
    private int shuffledPos = -1;
    private int currentIndex = -1;
    private boolean shuffle = false;
    private String repeatMode = "all"; // "off" | "all" | "one"
    private boolean isPrepared = false;
    private PlaybackListener listener;
    private VisualizerListener visualizerListener;
    private Visualizer visualizer;
    private long lastVisualizerPushMs = 0L;

    private volatile Bitmap currentArtBitmap = null;
    private volatile String currentArtPath = null;
    private volatile String lastMetadataMediaId = "";
    private Bitmap fallbackArtBitmap = null;
    private volatile boolean isPreparingTrack = false;
    private final AtomicInteger artLoadToken = new AtomicInteger(0);
    private final LruCache<String, Bitmap> artLruCache = new LruCache<String, Bitmap>(4 * 1024 * 1024) {
        @Override
        protected int sizeOf(String key, Bitmap value) {
            return value == null ? 0 : value.getByteCount();
        }
    };

    // Pro audio & headset options
    private float playbackSpeed = 1.0f;
    private float playbackPitch = 1.0f;
    private int crossfadeSeconds = 0;
    private boolean gaplessEnabled = true;
    private boolean headsetAutoPause = true;
    private boolean headsetAutoResume = false;
    private boolean pausedByDisconnect = false;
    private boolean pausedByFocusLoss = false;
    private boolean isDucked = false;
    private float currentDuckVolume = 1.0f;
    private int duckGeneration = 0;
    private volatile boolean isServiceDestroyed = false;
    private boolean receiverRegistered = false;

    private final BroadcastReceiver headsetReceiver = new BroadcastReceiver() {
        @Override
        public void onReceive(Context context, Intent intent) {
            if (isServiceDestroyed || intent == null || intent.getAction() == null) return;
            try {
                String action = intent.getAction();
                if (AudioManager.ACTION_AUDIO_BECOMING_NOISY.equals(action)) {
                    if (headsetAutoPause && isPlaying()) {
                        pausedByDisconnect = true;
                        pause();
                    }
                } else if (Intent.ACTION_HEADSET_PLUG.equals(action)) {
                    int state = intent.getIntExtra("state", -1);
                    if (state == 1 && headsetAutoResume && pausedByDisconnect && !isPlaying()) {
                        pausedByDisconnect = false;
                        resume();
                    } else if (state == 0 && headsetAutoPause && isPlaying()) {
                        pausedByDisconnect = true;
                        pause();
                    }
                } else if (BluetoothDevice.ACTION_ACL_CONNECTED.equals(action)) {
                    if (headsetAutoResume && pausedByDisconnect && !isPlaying()) {
                        pausedByDisconnect = false;
                        mainHandler.postDelayed(() -> {
                            try {
                                if (!isServiceDestroyed && !isPlaying()) resume();
                            } catch (Throwable ignored) {}
                        }, 900);
                    }
                }
            } catch (Throwable ignored) {}
        }
    };

    private final Runnable crossfadeWatchdog = new Runnable() {
        @Override
        public void run() {
            if (mediaPlayer == null || !isPrepared || !isPlaying()) return;
            if (crossfadeSeconds > 0 && queue.size() > 1 && !"one".equals(repeatMode)) {
                long dur = getDurationMs();
                long pos = getCurrentPositionMs();
                long cfMs = crossfadeSeconds * 1000L;
                if (dur > cfMs + 2000L) {
                    long remaining = dur - pos;
                    if (!crossfadeOutStarted && remaining <= cfMs && remaining > 300L) {
                        crossfadeOutStarted = true;
                        startCrossfadeOutAndAdvance(Math.max(400L, remaining - 120L));
                        return;
                    }
                }
                mainHandler.postDelayed(this, 250L);
            }
        }
    };

    private void animateDuckVolume(float targetVol, long durationMs) {
        final int gen = ++duckGeneration;
        final float startVol = currentDuckVolume;
        final int steps = 6;
        final long stepDelay = Math.max(20L, durationMs / steps);
        for (int i = 1; i <= steps; i++) {
            final float frac = (float) i / steps;
            final float vol = clamp(startVol + (targetVol - startVol) * frac, 0.05f, 1.0f);
            mainHandler.postDelayed(() -> {
                if (isServiceDestroyed || gen != duckGeneration) return;
                currentDuckVolume = vol;
                try {
                    if (mediaPlayer != null && isPrepared) {
                        mediaPlayer.setVolume(vol, vol);
                    }
                } catch (Throwable ignored) {}
            }, i * stepDelay);
        }
    }

    private final AudioManager.OnAudioFocusChangeListener focusListener = change ->
            mainHandler.post(() -> {
                if (isServiceDestroyed) return;
                try {
                    switch (change) {
                        case AudioManager.AUDIOFOCUS_LOSS:
                            pausedByFocusLoss = false;
                            isDucked = false;
                            duckGeneration++;
                            currentDuckVolume = 1.0f;
                            if (isPlaying()) pause();
                            break;
                        case AudioManager.AUDIOFOCUS_LOSS_TRANSIENT:
                            // Pause ONLY for true transient focus loss (e.g. phone call) and auto-resume when focus returns
                            if (isPlaying()) {
                                pausedByFocusLoss = true;
                                pause();
                            }
                            break;
                        case AudioManager.AUDIOFOCUS_LOSS_TRANSIENT_CAN_DUCK:
                            // Incoming notification: smoothly duck volume briefly, NEVER pause/stop/kill service
                            if (mediaPlayer != null && isPrepared && isPlaying()) {
                                isDucked = true;
                                animateDuckVolume(0.22f, 140L);
                            }
                            break;
                        case AudioManager.AUDIOFOCUS_GAIN:
                            if (isDucked || currentDuckVolume < 0.99f) {
                                isDucked = false;
                                animateDuckVolume(1.0f, 220L);
                            }
                            if (pausedByFocusLoss) {
                                pausedByFocusLoss = false;
                                if (!isPlaying()) resume();
                            }
                            break;
                        default:
                            break;
                    }
                } catch (Throwable ignored) {}
            });

    @Override
    public void onCreate() {
        super.onCreate();
        audioManager = (AudioManager) getSystemService(Context.AUDIO_SERVICE);
        loadAudioPrefs();
        createNotificationChannel();
        try {
            mediaSession = new MediaSessionCompat(this, "JaidiMusicSession");
            mediaSession.setCallback(new MediaSessionCompat.Callback() {
                @Override
                public void onPlay() {
                    mainHandler.post(() -> {
                        try { if (!isServiceDestroyed) resume(); } catch (Throwable ignored) {}
                    });
                }
                @Override
                public void onPause() {
                    mainHandler.post(() -> {
                        try { if (!isServiceDestroyed) pause(); } catch (Throwable ignored) {}
                    });
                }
                @Override
                public void onSkipToNext() {
                    mainHandler.post(() -> {
                        try { if (!isServiceDestroyed) playNext(); } catch (Throwable ignored) {}
                    });
                }
                @Override
                public void onSkipToPrevious() {
                    mainHandler.post(() -> {
                        try { if (!isServiceDestroyed) playPrevious(); } catch (Throwable ignored) {}
                    });
                }
                @Override
                public void onSeekTo(long pos) {
                    mainHandler.post(() -> {
                        try { if (!isServiceDestroyed) seekTo(pos); } catch (Throwable ignored) {}
                    });
                }
                @Override
                public void onStop() {
                    mainHandler.post(() -> {
                        try { if (!isServiceDestroyed) pause(); } catch (Throwable ignored) {}
                    });
                }
            });
            mediaSession.setActive(true);
        } catch (Throwable ignored) {
            mediaSession = null;
        }

        try {
            IntentFilter filter = new IntentFilter();
            filter.addAction(AudioManager.ACTION_AUDIO_BECOMING_NOISY);
            filter.addAction(Intent.ACTION_HEADSET_PLUG);
            filter.addAction(BluetoothDevice.ACTION_ACL_CONNECTED);
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.TIRAMISU) {
                registerReceiver(headsetReceiver, filter, Context.RECEIVER_NOT_EXPORTED);
            } else {
                registerReceiver(headsetReceiver, filter);
            }
            receiverRegistered = true;
        } catch (Exception ignored) {}
    }

    private void loadAudioPrefs() {
        SharedPreferences sp = getSharedPreferences(MediaScannerHelper.PREFS_NAME, MODE_PRIVATE);
        playbackSpeed = clamp(sp.getFloat(KEY_SPEED, 1.0f), 0.5f, 2.0f);
        playbackPitch = clamp(sp.getFloat(KEY_PITCH, 1.0f), 0.5f, 2.0f);
        crossfadeSeconds = Math.max(0, Math.min(6, sp.getInt(KEY_CROSSFADE_SEC, 0)));
        gaplessEnabled = sp.getBoolean(KEY_GAPLESS, true);
        headsetAutoPause = sp.getBoolean(KEY_HEADSET_AUTO_PAUSE, true);
        headsetAutoResume = sp.getBoolean(KEY_HEADSET_AUTO_RESUME, false);
    }

    private float clamp(float val, float min, float max) {
        return Math.max(min, Math.min(max, val));
    }

    public void updateAudioParams(float speed, float pitch, int crossfadeSec, boolean gapless) {
        playbackSpeed = clamp(speed, 0.5f, 2.0f);
        playbackPitch = clamp(pitch, 0.5f, 2.0f);
        crossfadeSeconds = Math.max(0, Math.min(6, crossfadeSec));
        gaplessEnabled = gapless;
        // CRITICAL: Never call setPlaybackParams while paused — Android auto-starts playback!
        if (isPlaying()) {
            applyPlaybackParams();
        }
        mainHandler.removeCallbacks(crossfadeWatchdog);
        if (isPlaying() && crossfadeSeconds > 0) {
            releaseNextPlayer();
            mainHandler.postDelayed(crossfadeWatchdog, 250L);
        } else if (isPlaying() && gaplessEnabled && crossfadeSeconds == 0) {
            prepareNextPlayerForGapless();
        } else {
            releaseNextPlayer();
        }
    }

    public void updateHeadsetOptions(boolean autoPause, boolean autoResume) {
        headsetAutoPause = autoPause;
        headsetAutoResume = autoResume;
    }

    private void applyPlaybackParams() {
        if (mediaPlayer == null || !isPrepared) return;
        try {
            if (!mediaPlayer.isPlaying()) return;
        } catch (Exception ignored) {
            return;
        }
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.M) {
            try {
                PlaybackParams params = mediaPlayer.getPlaybackParams();
                if (params == null) params = new PlaybackParams();
                params.setSpeed(playbackSpeed);
                params.setPitch(playbackPitch);
                mediaPlayer.setPlaybackParams(params);
            } catch (Exception ignored) {}
        }
    }

    @Override
    public int onStartCommand(Intent intent, int flags, int startId) {
        if (!isServiceDestroyed && intent != null && intent.getAction() != null) {
            try {
                switch (intent.getAction()) {
                    case ACTION_PLAY_PAUSE:
                        togglePlayPause();
                        break;
                    case ACTION_NEXT:
                        playNext();
                        break;
                    case ACTION_PREV:
                        playPrevious();
                        break;
                    case ACTION_STOP:
                        stopAndClearPlayback(false);
                        stopSelf();
                        break;
                    case ACTION_TOGGLE_SHUFFLE:
                        shuffle = !shuffle;
                        updateNotificationAndSession();
                        notifyListener();
                        break;
                    case ACTION_CYCLE_REPEAT:
                        if ("off".equals(repeatMode)) {
                            repeatMode = "all";
                        } else if ("all".equals(repeatMode)) {
                            repeatMode = "one";
                        } else {
                            repeatMode = "off";
                        }
                        updateNotificationAndSession();
                        notifyListener();
                        break;
                    default:
                        break;
                }
            } catch (Throwable ignored) {}
        }
        return START_STICKY;
    }

    @Nullable
    @Override
    public IBinder onBind(Intent intent) {
        return binder;
    }

    public void setListener(PlaybackListener listener) {
        this.listener = listener;
    }

    public void setVisualizerListener(VisualizerListener l) {
        this.visualizerListener = l;
        if (l == null) {
            releaseVisualizer();
        } else if (isPlaying()) {
            attachVisualizer();
        }
    }

    public void startVisualizerIfPermitted() {
        if (isPlaying() && visualizer == null) {
            attachVisualizer();
        }
    }

    private void attachVisualizer() {
        releaseVisualizer();
        if (mediaPlayer == null || !isPrepared || visualizerListener == null) return;
        if (ContextCompat.checkSelfPermission(this, Manifest.permission.RECORD_AUDIO)
                != PackageManager.PERMISSION_GRANTED) {
            return;
        }
        try {
            int sessionId = mediaPlayer.getAudioSessionId();
            if (sessionId <= 0) return;
            visualizer = new Visualizer(sessionId);
            int[] range = Visualizer.getCaptureSizeRange();
            int captureSize = Math.max(range[0], Math.min(128, range[1]));
            visualizer.setCaptureSize(captureSize);
            int rate = Math.min(Visualizer.getMaxCaptureRate(), 25000);
            visualizer.setDataCaptureListener(new Visualizer.OnDataCaptureListener() {
                @Override
                public void onWaveFormDataCapture(Visualizer v, byte[] waveform, int samplingRate) {}

                @Override
                public void onFftDataCapture(Visualizer v, byte[] fft, int samplingRate) {
                    VisualizerListener vl = visualizerListener;
                    if (vl == null || fft == null || fft.length < 4) return;
                    long now = System.currentTimeMillis();
                    if (now - lastVisualizerPushMs < 35L) return;
                    lastVisualizerPushMs = now;
                    int binCount = Math.max(1, (fft.length / 2) - 1);
                    float[] bands = new float[44];
                    for (int i = 0; i < 44; i++) {
                        int k = 1 + Math.min(binCount - 1, (int) ((i / 44.0) * binCount * 0.85));
                        int re = fft[2 * k];
                        int im = fft[2 * k + 1];
                        double mag = Math.hypot(re, im);
                        double norm = Math.min(1.0, mag / 64.0);
                        bands[i] = (float) Math.pow(norm, 0.72);
                    }
                    vl.onBands(bands);
                }
            }, rate, false, true);
            visualizer.setEnabled(mediaPlayer.isPlaying());
        } catch (Throwable ignored) {
            releaseVisualizer();
        }
    }

    private void setVisualizerEnabled(boolean enabled) {
        if (visualizer != null) {
            try {
                visualizer.setEnabled(enabled);
            } catch (Throwable ignored) {}
        } else if (enabled) {
            attachVisualizer();
        }
    }

    private void releaseVisualizer() {
        if (visualizer != null) {
            try {
                visualizer.setEnabled(false);
            } catch (Throwable ignored) {}
            try {
                visualizer.release();
            } catch (Throwable ignored) {}
            visualizer = null;
        }
    }

    private void notifyListener() {
        if (isServiceDestroyed) return;
        mainHandler.post(() -> {
            if (isServiceDestroyed) return;
            try {
                if (listener != null) listener.onStateChanged();
            } catch (Throwable ignored) {}
        });
    }

    private void rebuildShuffledOrder(int keepIndex) {
        shuffledOrder.clear();
        shuffledPos = -1;
        int n = queue.size();
        if (n == 0) return;
        int safeKeep = (keepIndex >= 0 && keepIndex < n) ? keepIndex : 0;
        List<Integer> rest = new ArrayList<>(Math.max(0, n - 1));
        for (int i = 0; i < n; i++) {
            if (i != safeKeep) rest.add(i);
        }
        Collections.shuffle(rest, random);
        shuffledOrder.add(safeKeep);
        shuffledOrder.addAll(rest);
        shuffledPos = 0;
    }

    public void setQueueAndPlay(List<SongItem> newQueue, int startIndex) {
        if (newQueue == null || newQueue.isEmpty()) return;
        try {
            Intent selfIntent = new Intent(this, MusicPlaybackService.class);
            ContextCompat.startForegroundService(this, selfIntent);
        } catch (Throwable ignored) {}
        queue.clear();
        queue.addAll(newQueue);
        currentIndex = Math.max(0, Math.min(startIndex, queue.size() - 1));
        if (shuffle) {
            rebuildShuffledOrder(currentIndex);
        } else {
            shuffledOrder.clear();
            shuffledPos = -1;
        }
        playCurrent();
    }

    public SongItem getCurrentSong() {
        if (currentIndex >= 0 && currentIndex < queue.size()) {
            return queue.get(currentIndex);
        }
        return null;
    }

    public void updateSongMetadata(String filePath, String title, String artist, String album, long lastModified) {
        for (SongItem item : queue) {
            if (filePath != null && filePath.equals(item.filePath)) {
                item.title = title;
                item.artist = artist;
                item.album = album;
                item.lastModified = lastModified;
            }
        }
        if (filePath != null) {
            for (String k : new ArrayList<>(artLruCache.snapshot().keySet())) {
                if (k.startsWith(filePath + "|")) artLruCache.remove(k);
            }
        }
        SongItem cur = getCurrentSong();
        if (cur != null && filePath != null && filePath.equals(cur.filePath)) {
            artLoadToken.incrementAndGet();
            currentArtBitmap = null;
            currentArtPath = null;
            updateNotificationAndSession();
            loadArtworkForNotificationAsync(cur);
        }
        notifyListener();
    }

    public void stopAndClearPlayback(boolean clearQueue) {
        fadeGeneration++;
        crossfadeOutStarted = false;
        mainHandler.removeCallbacks(crossfadeWatchdog);
        isPreparingTrack = false;
        releaseNextPlayer();
        releasePlayer();
        currentArtBitmap = null;
        currentArtPath = null;
        artLoadToken.incrementAndGet();
        if (clearQueue) {
            queue.clear();
            shuffledOrder.clear();
            shuffledPos = -1;
            currentIndex = -1;
            try {
                JaidiCompactWidgetProvider.updateAllWidgets(this, "Talfy", "No song selected", null, false);
                JaidiWideWidgetProvider.updateAllWidgets(this, "Talfy", "No song selected", null, false);
            } catch (Exception ignored) {}
        }
        clearNotificationAndSession();
        notifyListener();
    }

    public void removeDeletedPaths(List<String> paths) {
        if (paths == null || paths.isEmpty() || queue.isEmpty()) return;
        Set<String> removed = new HashSet<>(paths);
        SongItem activeSong = getCurrentSong();
        String activePath = activeSong != null ? activeSong.filePath : null;
        boolean activeDeleted = activePath != null && removed.contains(activePath);
        boolean wasPlaying = isPlaying();

        int newCurrentIndex = currentIndex;
        for (int i = queue.size() - 1; i >= 0; i--) {
            SongItem item = queue.get(i);
            if (item != null && removed.contains(item.filePath)) {
                queue.remove(i);
                if (i < newCurrentIndex) {
                    newCurrentIndex--;
                }
            }
        }

        if (nextPreparedPath != null && removed.contains(nextPreparedPath)) {
            releaseNextPlayer();
        }

        if (queue.isEmpty()) {
            stopAndClearPlayback(true);
            return;
        }

        currentIndex = Math.max(0, Math.min(newCurrentIndex, queue.size() - 1));
        if (shuffle) {
            rebuildShuffledOrder(currentIndex);
        }
        if (activeDeleted) {
            artLoadToken.incrementAndGet();
            currentArtBitmap = null;
            currentArtPath = null;
            if (wasPlaying) {
                playCurrent();
            } else {
                releaseNextPlayer();
                releasePlayer();
                updateNotificationAndSession();
                notifyListener();
            }
        } else {
            if (gaplessEnabled && crossfadeSeconds == 0 && isPlaying()) {
                prepareNextPlayerForGapless();
            }
            notifyListener();
        }
    }


    public void syncQueueWithScannedPaths(Set<String> validPaths) {
        if (queue.isEmpty()) return;
        if (validPaths == null || validPaths.isEmpty()) {
            stopAndClearPlayback(true);
            return;
        }
        List<String> stale = new ArrayList<>();
        for (SongItem item : queue) {
            if (item != null && item.filePath != null && !validPaths.contains(item.filePath)) {
                stale.add(item.filePath);
            }
        }
        if (!stale.isEmpty()) {
            removeDeletedPaths(stale);
        }
    }

    private void playCurrent() {
        SongItem song = getCurrentSong();
        if (song == null) return;
        fadeGeneration++;
        crossfadeOutStarted = false;
        mainHandler.removeCallbacks(crossfadeWatchdog);
        releaseNextPlayer();
        pausedByDisconnect = false;
        pausedByFocusLoss = false;
        isDucked = false;
        releasePlayer();
        isPrepared = false;
        isPreparingTrack = true;
        // Clear previous track artwork immediately so notification never flashes stale cover art
        artLoadToken.incrementAndGet();
        currentArtBitmap = null;
        currentArtPath = null;
        requestAudioFocus();
        song.playCount += 1;
        final String playCountPath = song.filePath;
        artExecutor.execute(() -> {
            try { MediaScannerHelper.incrementPlayCount(MusicPlaybackService.this, playCountPath); } catch (Throwable ignored) {}
        });

        mediaPlayer = new MediaPlayer();
        mediaPlayer.setWakeMode(getApplicationContext(), PowerManager.PARTIAL_WAKE_LOCK);
        mediaPlayer.setAudioAttributes(new AudioAttributes.Builder()
                .setUsage(AudioAttributes.USAGE_MEDIA)
                .setContentType(AudioAttributes.CONTENT_TYPE_MUSIC)
                .build());
        try {
            if (song.filePath.startsWith("content://")) {
                mediaPlayer.setDataSource(this, Uri.parse(song.filePath));
            } else {
                File f = new File(song.filePath);
                if (f.exists() && f.canRead()) {
                    mediaPlayer.setDataSource(song.filePath);
                } else {
                    String uriStr = (song.contentUri != null && !song.contentUri.isEmpty())
                            ? song.contentUri
                            : MediaScannerHelper.lookupContentUri(song.filePath);
                    if (uriStr != null) {
                        mediaPlayer.setDataSource(this, Uri.parse(uriStr));
                    } else {
                        mediaPlayer.setDataSource(song.filePath);
                    }
                }
            }

            mediaPlayer.setOnPreparedListener(mp -> {
                if (mp != mediaPlayer) {
                    try { mp.release(); } catch (Exception ignored) {}
                    return;
                }
                isPrepared = true;
                isPreparingTrack = false;
                if (crossfadeSeconds > 0) {
                    mp.setVolume(0.05f, 0.05f);
                    mp.start();
                    fadeInPlayer(mp, Math.min(2200L, crossfadeSeconds * 400L));
                    mainHandler.postDelayed(crossfadeWatchdog, 250L);
                } else {
                    float targetVol = isDucked ? 0.22f : 1f;
                    currentDuckVolume = targetVol;
                    mp.setVolume(targetVol, targetVol);
                    mp.start();
                    if (gaplessEnabled) {
                        prepareNextPlayerForGapless();
                    }
                }
                applyPlaybackParams();
                attachVisualizer();
                updateNotificationAndSession();
                notifyListener();
            });
            mediaPlayer.setOnCompletionListener(mp -> handleTrackCompleted());
            mediaPlayer.setOnErrorListener((mp, what, extra) -> {
                isPrepared = false;
                isPreparingTrack = false;
                updateNotificationAndSession();
                notifyListener();
                return true;
            });
            mediaPlayer.prepareAsync();
            updateNotificationAndSession();
            loadArtworkForNotificationAsync(song);
            notifyListener();
        } catch (Exception ignored) {
            isPreparingTrack = false;
            releasePlayer();
            updateNotificationAndSession();
            notifyListener();
        }
    }

    private void fadeInPlayer(MediaPlayer mp, long totalMs) {
        final int gen = fadeGeneration;
        final int steps = 12;
        final long stepDelay = Math.max(35L, totalMs / steps);
        for (int i = 1; i <= steps; i++) {
            final float vol = (float) i / steps;
            mainHandler.postDelayed(() -> {
                try {
                    if (gen == fadeGeneration && mp == mediaPlayer && isPrepared) {
                        mp.setVolume(vol, vol);
                    }
                } catch (Exception ignored) {}
            }, i * stepDelay);
        }
    }

    private void startCrossfadeOutAndAdvance(long totalMs) {
        final int gen = fadeGeneration;
        final MediaPlayer fading = mediaPlayer;
        if (fading == null) return;
        final int steps = 10;
        final long stepDelay = Math.max(35L, totalMs / steps);
        for (int i = 1; i <= steps; i++) {
            final float vol = Math.max(0.04f, 1f - ((float) i / steps));
            final boolean isLast = (i == steps);
            mainHandler.postDelayed(() -> {
                if (gen != fadeGeneration || fading != mediaPlayer) return;
                try {
                    if (isPrepared) fading.setVolume(vol, vol);
                } catch (Exception ignored) {}
                if (isLast) {
                    playNext();
                }
            }, i * stepDelay);
        }
    }

    private int peekPrevIndex() {
        if (queue.isEmpty() || queue.size() <= 1) return -1;
        if (shuffle) {
            if (shuffledOrder.size() != queue.size() || shuffledPos < 0 || shuffledPos >= shuffledOrder.size()) return -1;
            int prevPos = shuffledPos <= 0 ? shuffledOrder.size() - 1 : shuffledPos - 1;
            return shuffledOrder.get(prevPos);
        }
        return currentIndex <= 0 ? queue.size() - 1 : currentIndex - 1;
    }

    private int peekNextIndex() {
        if (queue.isEmpty()) return -1;
        if (shuffle && queue.size() > 1) {
            if (shuffledOrder.size() != queue.size() || shuffledPos < 0 || shuffledPos >= shuffledOrder.size()) return -1;
            int nextPos = shuffledPos + 1;
            if (nextPos >= shuffledOrder.size()) {
                if ("off".equals(repeatMode)) return -1;
                nextPos = 0;
            }
            return shuffledOrder.get(nextPos);
        }
        if ("off".equals(repeatMode) && currentIndex >= queue.size() - 1) return -1;
        return (currentIndex + 1) % queue.size();
    }

    private void prepareNextPlayerForGapless() {
        releaseNextPlayer();
        if (!gaplessEnabled || crossfadeSeconds > 0 || mediaPlayer == null || !isPrepared) return;
        if ("one".equals(repeatMode)) return;
        int nextIdx = peekNextIndex();
        if (nextIdx < 0 || nextIdx >= queue.size()) return;
        SongItem nextSong = queue.get(nextIdx);
        if (nextSong == null || nextSong.filePath == null) return;
        try {
            MediaPlayer np = new MediaPlayer();
            np.setWakeMode(getApplicationContext(), PowerManager.PARTIAL_WAKE_LOCK);
            np.setAudioAttributes(new AudioAttributes.Builder()
                    .setUsage(AudioAttributes.USAGE_MEDIA)
                    .setContentType(AudioAttributes.CONTENT_TYPE_MUSIC)
                    .build());
            if (nextSong.filePath.startsWith("content://")) {
                np.setDataSource(this, Uri.parse(nextSong.filePath));
            } else {
                File f = new File(nextSong.filePath);
                if (f.exists() && f.canRead()) {
                    np.setDataSource(nextSong.filePath);
                } else {
                    String uriStr = (nextSong.contentUri != null && !nextSong.contentUri.isEmpty())
                            ? nextSong.contentUri
                            : MediaScannerHelper.lookupContentUri(nextSong.filePath);
                    if (uriStr != null) np.setDataSource(this, Uri.parse(uriStr));
                    else np.setDataSource(nextSong.filePath);
                }
            }
            nextMediaPlayer = np;
            nextPreparedPath = nextSong.filePath;
            isNextPrepared = false;
            np.setOnPreparedListener(mp -> {
                if (mp != nextMediaPlayer || mediaPlayer == null || !isPrepared || crossfadeSeconds > 0 || !gaplessEnabled) {
                    try { mp.release(); } catch (Exception ignored) {}
                    if (mp == nextMediaPlayer) {
                        nextMediaPlayer = null;
                        isNextPrepared = false;
                        nextPreparedPath = null;
                    }
                    return;
                }
                isNextPrepared = true;
                try {
                    mediaPlayer.setNextMediaPlayer(mp);
                } catch (Exception ignored) {}
            });
            np.setOnCompletionListener(mp -> handleTrackCompleted());
            np.setOnErrorListener((mp, what, extra) -> {
                releaseNextPlayer();
                return true;
            });
            np.prepareAsync();
        } catch (Exception ignored) {
            releaseNextPlayer();
        }
    }

    private void releaseNextPlayer() {
        if (mediaPlayer != null && isPrepared) {
            try {
                mediaPlayer.setNextMediaPlayer(null);
            } catch (Exception ignored) {}
        }
        if (nextMediaPlayer != null) {
            try { nextMediaPlayer.release(); } catch (Exception ignored) {}
            nextMediaPlayer = null;
        }
        isNextPrepared = false;
        nextPreparedPath = null;
    }

    private void handleTrackCompleted() {
        if (queue.isEmpty()) {
            stopAndClearPlayback(true);
            return;
        }
        if ("one".equals(repeatMode)) {
            seekTo(0);
            resume();
            return;
        }
        if ("off".equals(repeatMode)) {
            if (shuffle && queue.size() > 1) {
                if (shuffledOrder.size() == queue.size() && shuffledPos >= shuffledOrder.size() - 1) {
                    pause();
                    return;
                }
            } else if (currentIndex >= queue.size() - 1) {
                pause();
                return;
            }
        }
        if (gaplessEnabled && crossfadeSeconds == 0 && nextMediaPlayer != null && isNextPrepared) {
            int nextIdx = peekNextIndex();
            if (nextIdx >= 0 && nextIdx < queue.size()
                    && nextPreparedPath != null
                    && nextPreparedPath.equals(queue.get(nextIdx).filePath)) {
                MediaPlayer old = mediaPlayer;
                mediaPlayer = nextMediaPlayer;
                nextMediaPlayer = null;
                isNextPrepared = false;
                nextPreparedPath = null;
                isPrepared = true;
                currentIndex = nextIdx;
                if (shuffle && shuffledOrder.size() == queue.size()) {
                    int pos = shuffledOrder.indexOf(nextIdx);
                    if (pos >= 0) shuffledPos = pos;
                }
                isPreparingTrack = false;
                crossfadeOutStarted = false;
                fadeGeneration++;
                // Immediately clear stale artwork before rebuilding notification for the new track
                artLoadToken.incrementAndGet();
                currentArtBitmap = null;
                currentArtPath = null;
                releaseVisualizer();
                if (old != null) {
                    try { old.release(); } catch (Exception ignored) {}
                }
                final SongItem song = getCurrentSong();
                if (song != null) {
                    song.playCount += 1;
                    final String countPath = song.filePath;
                    artExecutor.execute(() -> {
                        try { MediaScannerHelper.incrementPlayCount(MusicPlaybackService.this, countPath); } catch (Throwable ignored) {}
                    });
                }
                if (isPlaying()) {
                    applyPlaybackParams();
                }
                attachVisualizer();
                prepareNextPlayerForGapless();
                mainHandler.post(() -> {
                    updateNotificationAndSession();
                    if (song != null) {
                        loadArtworkForNotificationAsync(song);
                    }
                    notifyListener();
                });
                return;
            }
        }
        playNext();
    }

    public void togglePlayPause() {
        if (mediaPlayer == null) {
            if (!queue.isEmpty()) {
                if (currentIndex < 0) currentIndex = 0;
                playCurrent();
            }
            return;
        }
        pausedByFocusLoss = false;
        if (isPlaying()) pause();
        else resume();
    }

    public void pause() {
        isPreparingTrack = false;
        fadeGeneration++;
        mainHandler.removeCallbacks(crossfadeWatchdog);
        try {
            if (mediaPlayer != null && isPrepared && mediaPlayer.isPlaying()) {
                mediaPlayer.pause();
            }
        } catch (Exception ignored) {}
        try {
            if (mediaPlayer != null && isPrepared) mediaPlayer.setVolume(1f, 1f);
        } catch (Exception ignored) {}
        setVisualizerEnabled(false);
        updateNotificationAndSession();
        notifyListener();
    }

    public void resume() {
        if (mediaPlayer != null && isPrepared) {
            requestAudioFocus();
            try {
                mediaPlayer.setVolume(1f, 1f);
            } catch (Exception ignored) {}
            pausedByFocusLoss = false;
            isDucked = false;
            try {
                mediaPlayer.start();
            } catch (Exception ignored) {
                return;
            }
            applyPlaybackParams();
            if (crossfadeSeconds > 0) {
                mainHandler.removeCallbacks(crossfadeWatchdog);
                mainHandler.postDelayed(crossfadeWatchdog, 250L);
            } else if (gaplessEnabled && nextMediaPlayer == null) {
                prepareNextPlayerForGapless();
            }
            setVisualizerEnabled(true);
            updateNotificationAndSession();
            notifyListener();
        } else if (!queue.isEmpty()) {
            if (currentIndex < 0) currentIndex = 0;
            playCurrent();
        }
    }

    public void playNext() {
        if (queue.isEmpty()) return;
        if (shuffle && queue.size() > 1) {
            if (shuffledOrder.size() != queue.size() || shuffledPos < 0 || shuffledPos >= shuffledOrder.size()) {
                rebuildShuffledOrder(currentIndex);
            }
            int nextPos = shuffledPos + 1;
            if (nextPos >= shuffledOrder.size()) {
                if ("off".equals(repeatMode)) {
                    return;
                }
                nextPos = 0;
            }
            shuffledPos = nextPos;
            currentIndex = shuffledOrder.get(shuffledPos);
        } else {
            if ("off".equals(repeatMode) && currentIndex >= queue.size() - 1) return;
            currentIndex = (currentIndex + 1) % queue.size();
        }
        playCurrent();
    }

    public void playPrevious() {
        if (queue.isEmpty()) return;
        if (getCurrentPositionMs() > 4000L) {
            seekTo(0);
            return;
        }
        if (shuffle && queue.size() > 1) {
            if (shuffledOrder.size() != queue.size() || shuffledPos < 0 || shuffledPos >= shuffledOrder.size()) {
                rebuildShuffledOrder(currentIndex);
            }
            shuffledPos = shuffledPos <= 0 ? shuffledOrder.size() - 1 : shuffledPos - 1;
            currentIndex = shuffledOrder.get(shuffledPos);
        } else {
            currentIndex = currentIndex <= 0 ? queue.size() - 1 : currentIndex - 1;
        }
        playCurrent();
    }

    public void seekTo(long posMs) {
        if (mediaPlayer != null && isPrepared) {
            try {
                fadeGeneration++;
                crossfadeOutStarted = false;
                mediaPlayer.setVolume(1f, 1f);
                mediaPlayer.seekTo((int) Math.max(0L, posMs));
                mainHandler.removeCallbacks(crossfadeWatchdog);
                if (isPlaying() && crossfadeSeconds > 0) {
                    mainHandler.postDelayed(crossfadeWatchdog, 250L);
                }
                updateNotificationAndSession();
                notifyListener();
            } catch (Exception ignored) {}
        }
    }

    public void setShuffle(boolean enabled) {
        if (this.shuffle == enabled
                && (!enabled || queue.isEmpty()
                || (shuffledOrder.size() == queue.size() && shuffledPos >= 0 && shuffledPos < shuffledOrder.size()))) {
            return;
        }
        this.shuffle = enabled;
        if (enabled && !queue.isEmpty()) {
            rebuildShuffledOrder(currentIndex);
        } else {
            shuffledOrder.clear();
            shuffledPos = -1;
        }
        if (gaplessEnabled && crossfadeSeconds == 0 && isPlaying()) {
            prepareNextPlayerForGapless();
        }
        updateNotificationAndSession();
        notifyListener();
    }

    public void setRepeatMode(String mode) {
        if ("off".equals(mode) || "all".equals(mode) || "one".equals(mode)) {
            this.repeatMode = mode;
        }
        updateNotificationAndSession();
        notifyListener();
    }

    public boolean isPlaying() {
        try {
            return mediaPlayer != null && isPrepared && mediaPlayer.isPlaying();
        } catch (Exception ignored) {
            return false;
        }
    }

    public long getCurrentPositionMs() {
        try {
            if (mediaPlayer != null && isPrepared) return Math.max(0L, mediaPlayer.getCurrentPosition());
        } catch (Exception ignored) {}
        return 0L;
    }

    public long getDurationMs() {
        try {
            if (mediaPlayer != null && isPrepared) {
                int d = mediaPlayer.getDuration();
                if (d > 0) return d;
            }
        } catch (Exception ignored) {}
        SongItem cur = getCurrentSong();
        return cur != null ? Math.max(1000L, cur.durationMs) : 0L;
    }

    public JSONObject buildStateJson() {
        JSONObject obj = new JSONObject();
        try {
            SongItem cur = getCurrentSong();
            if (cur != null) {
                obj.put("filePath", cur.filePath);
                obj.put("title", cur.title != null ? cur.title : "");
                obj.put("artist", cur.artist != null ? cur.artist : "");
                obj.put("album", cur.album != null ? cur.album : "");
            } else {
                obj.put("filePath", JSONObject.NULL);
            }
            obj.put("isPlaying", isPlaying());
            obj.put("positionMs", getCurrentPositionMs());
            obj.put("durationMs", getDurationMs());
            obj.put("shuffle", shuffle);
            obj.put("repeatMode", repeatMode);
            int prevIdx = peekPrevIndex();
            int nextIdx = peekNextIndex();
            SongItem prevSong = (prevIdx >= 0 && prevIdx < queue.size()) ? queue.get(prevIdx) : null;
            SongItem nextSong = (nextIdx >= 0 && nextIdx < queue.size()) ? queue.get(nextIdx) : null;
            obj.put("prevFilePath", (prevSong != null && prevSong.filePath != null) ? prevSong.filePath : JSONObject.NULL);
            obj.put("nextFilePath", (nextSong != null && nextSong.filePath != null) ? nextSong.filePath : JSONObject.NULL);
        } catch (Exception ignored) {}
        return obj;
    }

    private void loadArtworkForNotificationAsync(SongItem song) {
        if (song == null || song.filePath == null) return;
        final String path = song.filePath;
        final String cacheKey = path + "|" + song.lastModified;
        if (path.equals(currentArtPath) && currentArtBitmap != null && !currentArtBitmap.isRecycled()) {
            return;
        }
        final int token = artLoadToken.incrementAndGet();
        currentArtBitmap = null;
        currentArtPath = path;

        Bitmap cached = artLruCache.get(cacheKey);
        if (cached != null && !cached.isRecycled()) {
            currentArtBitmap = cached;
            mainHandler.post(() -> {
                if (!isServiceDestroyed && token == artLoadToken.get() && path.equals(currentArtPath)) {
                    updateNotificationAndSession();
                }
            });
            return;
        }

        artExecutor.execute(() -> {
            byte[] bytes = MediaScannerHelper.extractEmbeddedArtwork(this, path);
            Bitmap bmp = null;
            if (bytes != null && bytes.length > 0) {
                BitmapFactory.Options bounds = new BitmapFactory.Options();
                bounds.inJustDecodeBounds = true;
                BitmapFactory.decodeByteArray(bytes, 0, bytes.length, bounds);
                int sample = 1;
                while (bounds.outWidth / sample > 512 || bounds.outHeight / sample > 512) {
                    sample *= 2;
                }
                BitmapFactory.Options opts = new BitmapFactory.Options();
                opts.inSampleSize = sample;
                opts.inPreferredConfig = Bitmap.Config.RGB_565;
                bmp = BitmapFactory.decodeByteArray(bytes, 0, bytes.length, opts);
                if (bmp != null && !bmp.isRecycled()) {
                    artLruCache.put(cacheKey, bmp);
                }
            }
            if (!isServiceDestroyed && token == artLoadToken.get() && path.equals(currentArtPath)) {
                currentArtBitmap = bmp;
                mainHandler.post(() -> {
                    try {
                        if (!isServiceDestroyed && token == artLoadToken.get() && path.equals(currentArtPath)) {
                            updateNotificationAndSession();
                        }
                    } catch (Throwable ignored) {}
                });
            }
        });
    }

    private Bitmap getFallbackArtworkBitmap() {
        if (fallbackArtBitmap != null && !fallbackArtBitmap.isRecycled()) {
            return fallbackArtBitmap;
        }
        try {
            Bitmap bmp = Bitmap.createBitmap(128, 128, Bitmap.Config.ARGB_8888);
            bmp.eraseColor(0xFF121A35);
            fallbackArtBitmap = bmp;
            return bmp;
        } catch (Throwable ignored) {
            return null;
        }
    }

    private void updateNotificationAndSession() {
        if (isServiceDestroyed) return;
        try {
            SongItem song = getCurrentSong();
            if (song == null) return;
            boolean playing = isPlaying();
            boolean activeOrPreparing = playing || isPreparingTrack;
            long pos = getCurrentPositionMs();
            long dur = getDurationMs();
            boolean artMatchesTrack = song.filePath != null && song.filePath.equals(currentArtPath);
            Bitmap safeArt = (artMatchesTrack && currentArtBitmap != null && !currentArtBitmap.isRecycled())
                    ? currentArtBitmap : null;
            Bitmap metaArt = safeArt != null ? safeArt : getFallbackArtworkBitmap();
            String safeTitle = song.title != null ? song.title : "Unknown Title";
            String safeArtist = song.artist != null ? song.artist : "Unknown Artist";
            String safeAlbum = song.album != null ? song.album : "Unknown Album";
            String mediaId = (song.filePath != null ? song.filePath : safeTitle) + "|" + song.lastModified;

            // Update MediaMetadataCompat BEFORE PlaybackStateCompat so SystemUI reads the NEW song immediately
            if (mediaSession != null) {
                try {
                    if (!mediaId.equals(lastMetadataMediaId)) {
                        mediaSession.setMetadata(null);
                        lastMetadataMediaId = mediaId;
                    }
                    MediaMetadataCompat.Builder metaBuilder = new MediaMetadataCompat.Builder()
                            .putString(MediaMetadataCompat.METADATA_KEY_MEDIA_ID, mediaId)
                            .putString(MediaMetadataCompat.METADATA_KEY_TITLE, safeTitle)
                            .putString(MediaMetadataCompat.METADATA_KEY_DISPLAY_TITLE, safeTitle)
                            .putString(MediaMetadataCompat.METADATA_KEY_ARTIST, safeArtist)
                            .putString(MediaMetadataCompat.METADATA_KEY_DISPLAY_SUBTITLE, safeArtist)
                            .putString(MediaMetadataCompat.METADATA_KEY_ALBUM_ARTIST, safeArtist)
                            .putString(MediaMetadataCompat.METADATA_KEY_ALBUM, safeAlbum)
                            .putLong(MediaMetadataCompat.METADATA_KEY_DURATION, dur);
                    if (metaArt != null) {
                        metaBuilder.putBitmap(MediaMetadataCompat.METADATA_KEY_ALBUM_ART, metaArt);
                        metaBuilder.putBitmap(MediaMetadataCompat.METADATA_KEY_ART, metaArt);
                    }
                    mediaSession.setMetadata(metaBuilder.build());

                    PlaybackStateCompat state = new PlaybackStateCompat.Builder()
                            .setActions(
                                    PlaybackStateCompat.ACTION_PLAY
                                            | PlaybackStateCompat.ACTION_PAUSE
                                            | PlaybackStateCompat.ACTION_PLAY_PAUSE
                                            | PlaybackStateCompat.ACTION_SKIP_TO_NEXT
                                            | PlaybackStateCompat.ACTION_SKIP_TO_PREVIOUS
                                            | PlaybackStateCompat.ACTION_SEEK_TO
                            )
                            .setState(
                                    playing ? PlaybackStateCompat.STATE_PLAYING
                                            : isPreparingTrack ? PlaybackStateCompat.STATE_BUFFERING
                                            : PlaybackStateCompat.STATE_PAUSED,
                                    pos,
                                    playing ? playbackSpeed : 0f
                            )
                            .build();
                    mediaSession.setPlaybackState(state);
                    mediaSession.setActive(true);
                } catch (Throwable ignored) {}
            }

            // Sync Home Screen AppWidgets safely
            try {
                JaidiCompactWidgetProvider.updateAllWidgets(this, safeTitle, safeArtist, safeArt, playing);
            } catch (Throwable ignored) {}
            try {
                JaidiWideWidgetProvider.updateAllWidgets(this, safeTitle, safeArtist, safeArt, playing);
            } catch (Throwable ignored) {}

            Intent openIntent = new Intent(this, MainActivity.class);
            openIntent.setAction(Intent.ACTION_MAIN);
            openIntent.addCategory(Intent.CATEGORY_LAUNCHER);
            openIntent.setFlags(Intent.FLAG_ACTIVITY_NEW_TASK | Intent.FLAG_ACTIVITY_SINGLE_TOP | Intent.FLAG_ACTIVITY_CLEAR_TOP);
            PendingIntent contentPi = PendingIntent.getActivity(
                    this, 0, openIntent, PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_IMMUTABLE
            );

            NotificationCompat.Builder nb = new NotificationCompat.Builder(this, CHANNEL_ID)
                    .setSmallIcon(R.drawable.ic_jaidi_blue_notif)
                    .setColor(0xFF1A6BFF)
                    .setContentTitle(safeTitle)
                    .setContentText(safeArtist)
                    .setSubText("Talfy")
                    .setContentIntent(contentPi)
                    .setDeleteIntent(serviceActionIntent(ACTION_STOP, 4))
                    .setVisibility(NotificationCompat.VISIBILITY_PUBLIC)
                    .setWhen(0L)
                    .setShowWhen(false)
                    .setOngoing(activeOrPreparing)
                    .setOnlyAlertOnce(true)
                    .setLargeIcon(safeArt)
                    .addAction(shuffle ? R.drawable.ic_shuffle_on : R.drawable.ic_shuffle,
                            shuffle ? "Shuffle On" : "Shuffle Off", serviceActionIntent(ACTION_TOGGLE_SHUFFLE, 5))
                    .addAction(R.drawable.ic_prev_white, "Previous", serviceActionIntent(ACTION_PREV, 1))
                    .addAction(playing ? R.drawable.ic_pause : R.drawable.ic_play,
                            playing ? "Pause" : "Play", serviceActionIntent(ACTION_PLAY_PAUSE, 2))
                    .addAction(R.drawable.ic_next_white, "Next", serviceActionIntent(ACTION_NEXT, 3))
                    .addAction("one".equals(repeatMode) ? R.drawable.ic_repeat_one
                                    : "all".equals(repeatMode) ? R.drawable.ic_repeat_on : R.drawable.ic_repeat,
                            "Repeat", serviceActionIntent(ACTION_CYCLE_REPEAT, 6));

            if (mediaSession != null) {
                try {
                    nb.setStyle(new androidx.media.app.NotificationCompat.MediaStyle()
                            .setMediaSession(mediaSession.getSessionToken())
                            .setShowActionsInCompactView(1, 2, 3));
                } catch (Throwable ignored) {}
            }

            Notification notification = nb.build();
            NotificationManager nm = (NotificationManager) getSystemService(Context.NOTIFICATION_SERVICE);
            if (activeOrPreparing) {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                    startForeground(NOTIFICATION_ID, notification, ServiceInfo.FOREGROUND_SERVICE_TYPE_MEDIA_PLAYBACK);
                } else {
                    startForeground(NOTIFICATION_ID, notification);
                }
                if (nm != null) nm.notify(NOTIFICATION_ID, notification);
            } else {
                if (nm != null) nm.notify(NOTIFICATION_ID, notification);
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
                    stopForeground(STOP_FOREGROUND_DETACH);
                } else {
                    stopForeground(false);
                }
            }
        } catch (Throwable ignored) {}
    }

    private PendingIntent serviceActionIntent(String action, int reqCode) {
        Intent i = new Intent(this, MusicPlaybackService.class);
        i.setAction(action);
        return PendingIntent.getService(
                this, reqCode, i, PendingIntent.FLAG_UPDATE_CURRENT | PendingIntent.FLAG_IMMUTABLE
        );
    }

    private void createNotificationChannel() {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
            NotificationChannel ch = new NotificationChannel(
                    CHANNEL_ID,
                    "Talfy Playback",
                    NotificationManager.IMPORTANCE_LOW
            );
            ch.setShowBadge(false);
            NotificationManager nm = getSystemService(NotificationManager.class);
            if (nm != null) nm.createNotificationChannel(ch);
        }
    }

    private void requestAudioFocus() {
        if (audioManager == null || isServiceDestroyed) return;
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                focusRequest = new AudioFocusRequest.Builder(AudioManager.AUDIOFOCUS_GAIN)
                        .setAudioAttributes(new AudioAttributes.Builder()
                                .setUsage(AudioAttributes.USAGE_MEDIA)
                                .setContentType(AudioAttributes.CONTENT_TYPE_MUSIC)
                                .build())
                        .setAcceptsDelayedFocusGain(true)
                        .setWillPauseWhenDucked(false)
                        .setOnAudioFocusChangeListener(focusListener, mainHandler)
                        .build();
                audioManager.requestAudioFocus(focusRequest);
            } else {
                audioManager.requestAudioFocus(focusListener, AudioManager.STREAM_MUSIC, AudioManager.AUDIOFOCUS_GAIN);
            }
        } catch (Throwable ignored) {}
    }

    private void abandonAudioFocus() {
        if (audioManager == null) return;
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O && focusRequest != null) {
                audioManager.abandonAudioFocusRequest(focusRequest);
                focusRequest = null;
            } else {
                audioManager.abandonAudioFocus(focusListener);
            }
        } catch (Exception ignored) {}
    }

    private void releasePlayer() {
        mainHandler.removeCallbacks(crossfadeWatchdog);
        releaseNextPlayer();
        releaseVisualizer();
        if (mediaPlayer != null) {
            try {
                if (mediaPlayer.isPlaying()) mediaPlayer.stop();
            } catch (Exception ignored) {}
            try {
                mediaPlayer.release();
            } catch (Exception ignored) {}
            mediaPlayer = null;
        }
        isPrepared = false;
        duckGeneration++;
        isDucked = false;
        currentDuckVolume = 1.0f;
        abandonAudioFocus();
    }


    private void clearNotificationAndSession() {
        lastMetadataMediaId = "";
        try {
            if (mediaSession != null) {
                PlaybackStateCompat noneState = new PlaybackStateCompat.Builder()
                        .setState(PlaybackStateCompat.STATE_NONE, 0L, 0f)
                        .build();
                mediaSession.setPlaybackState(noneState);
                mediaSession.setActive(false);
            }
        } catch (Exception ignored) {}
        try {
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
                stopForeground(STOP_FOREGROUND_REMOVE);
            } else {
                stopForeground(true);
            }
        } catch (Exception ignored) {}
        try {
            NotificationManager nm = (NotificationManager) getSystemService(Context.NOTIFICATION_SERVICE);
            if (nm != null) nm.cancel(NOTIFICATION_ID);
        } catch (Exception ignored) {}
    }

    @Override
    public void onTaskRemoved(Intent rootIntent) {
        if (isPlaying() || isPreparingTrack) {
            // Keep foreground playback and media notification alive when swiped away from Recents
            updateNotificationAndSession();
            return;
        }
        clearNotificationAndSession();
        stopSelf();
        super.onTaskRemoved(rootIntent);
    }

    @Override
    public void onDestroy() {
        isServiceDestroyed = true;
        super.onDestroy();
        if (receiverRegistered) {
            try {
                unregisterReceiver(headsetReceiver);
            } catch (Throwable ignored) {}
            receiverRegistered = false;
        }
        try { mainHandler.removeCallbacksAndMessages(null); } catch (Throwable ignored) {}
        try { releasePlayer(); } catch (Throwable ignored) {}
        currentArtBitmap = null;
        currentArtPath = null;
        try { clearNotificationAndSession(); } catch (Throwable ignored) {}
        if (mediaSession != null) {
            try { mediaSession.release(); } catch (Throwable ignored) {}
            mediaSession = null;
        }
        artLruCache.evictAll();
        fallbackArtBitmap = null;
        lastMetadataMediaId = "";
        try { artExecutor.shutdownNow(); } catch (Throwable ignored) {}
    }
}
