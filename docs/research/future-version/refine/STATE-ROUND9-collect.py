#!/usr/bin/env python3
"""Status: target not yet established. RuntimeAtomic6: named UNADOPTED hypothesis. Collect only."""
from pathlib import Path
import json,re
W=Path('/home/dombarker/project-offloads/future-version-20261111')
attempts=[]
for rp in sorted((W/'receipts').glob('STATE1-r9-*')):
    files={p.name:p.read_text() for p in rp.iterdir() if p.is_file() and p.name in
      ['admission.log','argv.txt','cgroup_memory_peak','exit','limits.txt','memory_events',
       'scope_wall','slot.txt','stderr.log','stdout.log','time.log']}
    def val(pattern):
        m=re.search(pattern,files.get('time.log','')); return m[1] if m else None
    path=(W/'state-1'/(rp.name+'-lean-path.txt')).read_text().strip()
    assert path.startswith('/home/') and 'recorded ' not in path
    attempts.append(dict(attempt=rp.name,module=Path(files['argv.txt'].strip().splitlines()[-1]).stem,
      source_sha256=(W/'state-1'/(rp.name+'-input.sha256')).read_text().split()[0],
      source_revision='66dc9d04e6b (round-9 new source snapshot identified by SHA256)',
      lean_path=path,LEAN_PATH=path,
      command='env LEAN_PATH='+path+' '+ ' '.join(files['argv.txt'].strip().splitlines()),
      exit=int(files['exit']),wall_time=val(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)'),
      peak_rss_kb=val(r'Maximum resident set size \(kbytes\): (\d+)'),swaps=val(r'Swaps: (\d+)'),
      receipt_files=files))
print(json.dumps(dict(status='target not yet established',round=9,merged_target='66dc9d04e6b',
  environment='X20; Lean 4.36.0-rc2; literal expanded LEAN_PATH in every attempt',
  compile_script='STATE-ROUND7-compile.sh (reused unchanged)',
  RuntimeAtomic6_status='named unadopted hypothesis with the owner; unused',
  attempts=attempts),indent=2))
