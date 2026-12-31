[app]
title = Pocket Auto-DJ
package.name = pocketdj
package.domain = org.duhomor
source.dir = .
source.include_exts = py,html,css,js,svg,bin
source.exclude_dirs = cache, bin, .git, .github, __pycache__
version = 1.0
requirements = python3, yt-dlp, certifi, pyjnius
orientation = portrait
fullscreen = 0
p4a.port = 8000

android.api = 34
android.minapi = 21
android.ndk = 25b
android.ndk_api = 21
android.build_tools_version = 34.0.0
android.archs = arm64-v8a
android.accept_sdk_license = True
android.permissions = INTERNET, ACCESS_NETWORK_STATE, WAKE_LOCK, FOREGROUND_SERVICE, FOREGROUND_SERVICE_MEDIA_PLAYBACK, POST_NOTIFICATIONS, BLUETOOTH, BLUETOOTH_CONNECT
android.allow_backup = True
android.url = http://127.0.0.1:8000
android.skip_update = True

p4a.bootstrap = webview

[buildozer]
log_level = 2
warn_on_root = 0
