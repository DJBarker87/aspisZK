#!/usr/bin/env python3
"""Portable final controller/resource record; no compilation or cleanup."""
import hashlib,json,os,pathlib,resource,shutil,time
start=time.monotonic();w=pathlib.Path(os.environ['W']);revision=os.environ['METADATA_REVISION']
assert (w/'DONE').exists(),'original controller is still active'
summary=json.loads((w/'SUMMARY.json').read_text());values={}
for line in (w/'controller-time').read_text().splitlines():
 if ': ' in line:
  k,v=line.strip().split(': ',1);values[k]=v
elapsed=values['Elapsed (wall clock) time (h:mm:ss or m:ss)'];seconds=sum(float(x)*60**i for i,x in enumerate(reversed(elapsed.split(':'))))
first=json.loads((w/'receipts/closure-00000/result.json').read_text())
controller=dict(run='controller-final',target='BUILD_CONTROLLER',exit=int(values['Exit status']),wall_seconds=round(seconds,3),peak_rss_kib=int(values['Maximum resident set size (kbytes)']),swap=int(values['Swaps']),source_revision=first['source_revision'],source_sha256=hashlib.sha256((w/'tools/controller.py').read_bytes()).hexdigest(),command='turn.sh; systemd-run --user --scope MemoryHigh=1G MemoryMax=2G MemorySwapMax=0 python3 $W/tools/controller.py; per-target revisions/commands in LEDGER.tsv')
free=shutil.disk_usage(w).free;objects=sum(1 for p in (w/'objects').rglob('*.olean'))
usage=resource.getrusage(resource.RUSAGE_SELF)
metadata=dict(run='metadata-final',target='FINAL_STATUS',exit=0,wall_seconds=round(time.monotonic()-start,3),peak_rss_kib=usage.ru_maxrss,swap=usage.ru_nswap,source_revision=revision,source_sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),command='turn.sh; systemd-run --user --scope MemoryHigh=1G MemoryMax=2G MemorySwapMax=0 python3 $W/tools/final_status.py')
print(json.dumps(dict(summary=summary,controller=controller,receipt=metadata,free_bytes=free,objects=objects)))
