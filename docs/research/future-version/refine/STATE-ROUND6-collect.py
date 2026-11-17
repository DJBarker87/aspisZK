#!/usr/bin/env python3
"""Status: target not yet established. Collect receipts only; never invoke Lean."""
from pathlib import Path
import json,re
W=Path('/home/dombarker/project-offloads/future-version-20261111')
attempts=[]
for rp in sorted((W/'receipts').glob('STATE1-r6-*')):
    files={p.name:p.read_text() for p in rp.iterdir() if p.is_file() and p.name in
      ['admission.log','argv.txt','cgroup_memory_peak','exit','limits.txt','memory_events',
       'scope_wall','slot.txt','stderr.log','stdout.log','time.log']}
    def val(pattern):
        m=re.search(pattern,files.get('time.log','')); return m[1] if m else None
    path=(W/'state-1'/(rp.name+'-lean-path.txt')).read_text().strip()
    assert path.startswith('/home/') and 'recorded ' not in path
    attempts.append(dict(attempt=rp.name,module=Path(files['argv.txt'].strip().splitlines()[-1]).stem,
      source_sha256=(W/'state-1'/(rp.name+'-input.sha256')).read_text().split()[0],
      source_revision='257e263edca (round-6 new source snapshot identified by SHA256)',
      lean_path=path,LEAN_PATH=path,
      command='env LEAN_PATH='+path+' '+ ' '.join(files['argv.txt'].strip().splitlines()),
      exit=int(files['exit']),wall_time=val(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)'),
      peak_rss_kb=val(r'Maximum resident set size \(kbytes\): (\d+)'),swaps=val(r'Swaps: (\d+)'),
      receipt_files=files))
print(json.dumps(dict(status='target not yet established',round=6,merged_target='257e263edca',
  environment='X20; Lean 4.36.0-rc2; literal expanded LEAN_PATH in every attempt',
  compile_script='STATE-ROUND6-compile.sh',
  ingress_note='First runtime source scp was reset; a pre-slot script invocation then failed on the missing source. No Lean job or receipt existed. Source transfer succeeded before STATE1-r6-runtime-01 was admitted.',
  attempts=attempts),indent=2))
