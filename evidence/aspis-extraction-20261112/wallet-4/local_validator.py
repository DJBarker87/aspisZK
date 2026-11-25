#!/usr/bin/env python3
"""Status: target not yet established. Own-child validator runner with URL scrubbing."""
import os,re,signal,subprocess,sys
p=subprocess.Popen(sys.argv[2:],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
def stop(*_):
    if p.poll() is None:p.terminate()
    p.wait(timeout=20)
    raise SystemExit(0)
signal.signal(signal.SIGTERM,stop);signal.signal(signal.SIGINT,stop)
with open(sys.argv[1],'x') as log:
    for line in p.stdout:
        log.write(re.sub(r'https?://[^\s\]"\')]+','[endpoint redacted]',line));log.flush()
raise SystemExit(p.wait())
