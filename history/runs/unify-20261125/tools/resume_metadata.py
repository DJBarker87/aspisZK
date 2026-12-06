#!/usr/bin/env python3
"""Read immutable controller timing and disk metadata after a continuation."""
import hashlib,json,os,pathlib,resource,shutil,time
w=pathlib.Path(os.environ['W']);label=os.environ['RESUME_LABEL'];start=time.monotonic()
assert (w/('DONE-'+label)).exists()
values={}
for line in (w/(label+'-time')).read_text().splitlines():
 if ': ' in line:
  k,v=line.strip().split(': ',1);values[k]=v
elapsed=values['Elapsed (wall clock) time (h:mm:ss or m:ss)'];seconds=sum(float(x)*60**i for i,x in enumerate(reversed(elapsed.split(':'))))
revision=(w/'SOURCE_REVISION').read_text().strip()
controller=dict(run=label+'-controller',target='BUILD_CONTROLLER',exit=int(values['Exit status']),wall_seconds=round(seconds,3),peak_rss_kib=int(values['Maximum resident set size (kbytes)']),swap=int(values['Swaps']),source_revision=revision,source_sha256=hashlib.sha256((w/'tools/resume.py').read_bytes()).hexdigest(),command='turn.sh; systemd-run --user --scope MemoryHigh=1G MemoryMax=2G MemorySwapMax=0 python3 $W/tools/resume.py; RESUME_LABEL='+label)
usage=resource.getrusage(resource.RUSAGE_SELF)
receipt=dict(run=label+'-metadata',target='FINAL_STATUS',exit=0,wall_seconds=round(time.monotonic()-start,3),peak_rss_kib=usage.ru_maxrss,swap=usage.ru_nswap,source_revision=os.environ['METADATA_REVISION'],source_sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),command='turn.sh; systemd-run --user --scope MemoryHigh=1G MemoryMax=2G MemorySwapMax=0 python3 $W/tools/resume_metadata.py; RESUME_LABEL='+label)
print(json.dumps(dict(summary=json.loads((w/('SUMMARY-'+label+'.json')).read_text()),controller=controller,receipt=receipt,free_bytes=shutil.disk_usage(w).free,objects=sum(1 for p in (w/'objects').rglob('*.olean')))))
