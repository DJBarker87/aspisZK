#!/usr/bin/env python3
"""Status: target not yet established. Collect existing receipts, never invoke Lean."""
import pathlib, json, re
W=pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
records=[]
for rp in sorted((W/'receipts').glob('STATE1-r5-*')):
    files={p.name:p.read_text() for p in rp.iterdir() if p.is_file() and p.name in ['admission.log','argv.txt','cgroup_memory_peak','exit','limits.txt','memory_events','scope_wall','slot.txt','stderr.log','stdout.log','time.log']}
    digest=(W/'state-1'/(rp.name+'-input.sha256')).read_text().split()[0]
    def f(pattern):
        m=re.search(pattern,files.get('time.log',''));return m[1] if m else None
    module=pathlib.Path(files['argv.txt'].strip().splitlines()[-1]).stem
    records.append(dict(attempt=rp.name,module=module,source_sha256=digest,
      source_revision='ed2ec052a97 (round-5 new sources identified by SHA256)',
      exit=int(files['exit']),wall_time=f(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)'),
      peak_rss_kb=f(r'Maximum resident set size \(kbytes\): (\d+)'),swaps=f(r'Swaps: (\d+)'),receipt_files=files))
print(json.dumps(dict(status='target not yet established',round=5,merged_target='ed2ec052a97',
  environment='X20 pool binding; LEAN_PATH=state-1/out:p0/acc/objs-x20:recorded lean_path_pool_bind.txt; Lean 4.36.0-rc2',
  compile_script='STATE-ROUND5-compile.sh',attempts=records),indent=2))
