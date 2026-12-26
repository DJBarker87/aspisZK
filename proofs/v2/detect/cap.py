"""Local limit for the small single-process Python probes, including macOS."""
import os
import resource
import runpy
import sys
import threading
import time

if not __debug__:
    raise SystemExit("Run with assertions enabled")
resource.setrlimit(resource.RLIMIT_CPU, (20, 21))
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
max_rss = 256 * (2**20 if sys.platform == "darwin" else 1024)


def monitor():
    start = time.monotonic()
    while True:
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > max_rss:
            os._exit(125)
        if time.monotonic() - start > 30:
            os._exit(124)
        time.sleep(0.01)


threading.Thread(target=monitor, daemon=True).start()
sys.argv.pop(0)
runpy.run_path(sys.argv[0], run_name="__main__")
