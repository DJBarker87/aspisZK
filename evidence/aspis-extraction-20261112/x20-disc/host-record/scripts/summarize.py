#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import hashlib,json,re,csv
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'x20'
with (D/'receipts-summary.tsv').open('w') as f:
 f.write('attempt\texit\twall\trss_kib\tcgroup_peak_bytes\tswaps\tcommand\tinputs_sha256\n')
 for r in sorted((W/'receipts').glob('X20-*')):
  if not (r/'exit').exists():continue
  t=(r/'time.log').read_text()
  def v(key):
   line=next((x for x in t.splitlines() if key in x),'');return line.rsplit(': ',1)[-1].strip()
  f.write('\t'.join([r.name,(r/'exit').read_text().strip(),v('Elapsed (wall'),v('Maximum resident'),(r/'cgroup_memory_peak').read_text().strip(),v('Swaps'),' '.join((r/'argv.txt').read_text().splitlines()),hashlib.sha256((D/'inputs.sha256').read_bytes()).hexdigest()])+'\n')
with (D/'module-summary.tsv').open('w') as f:
 f.write('module_run\texit\terrors\twall\tpeak_rss_kib\n')
 for line in (D/'exits.jsonl').read_text().splitlines():
  r=json.loads(line);t=(D/'logs'/ (r['label']+'.time')).read_text()
  def v(key):return next((x.rsplit(': ',1)[-1] for x in t.splitlines() if key in x),'')
  f.write('\t'.join(map(str,[r['label'],r['exit'],r['errors'],v('Elapsed (wall'),v('Maximum resident')]))+'\n')
(D/'outputs.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p)+'\n' for p in sorted(D.rglob('*')) if p.is_file() and p.suffix in ['.olean','.lean'] and 'aeneas-objs' not in str(p)))
