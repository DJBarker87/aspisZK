#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import csv,json,hashlib
E=Path(__file__).resolve().parent.parent/'host-record';S=E/'scripts'
mapping={'library':'run.py','native':'run.py','joint':'run.py','audit-01':'run.py','audit-02':'audit2.py','audit-03':'audit3.py','audit-04':'audit4.py','axioms':'extra.sh','control':'control.py','diagnose':'diagnose.py','full-pp-probe':'full_pp_probe.py','gate-inventory-01':'gates-inventory01.py','gate-inventory-02':'gates-inventory02.py','gate-inventory-03':'gates.py','inventory-probe':'inventory_probe.py','pp-probe':'inventory_pp_probe.py','mixed':'mixed_probe.py','record':'record.sh','collect':'final_collect.sh'}
manifest=hashlib.sha256((E/'inputs.sha256').read_bytes()).hexdigest();sources={}
with (E/'receipts-summary.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t');w.writerow(['attempt','exit','wall','rss_kib','cgroup_peak_bytes','swaps','command','input_manifest_sha256','driver_source','driver_source_sha256'])
 for r in sorted((E/'receipts').glob('X20-*')):
  key=r.name.removeprefix('X20-');script=next(v for k,v in mapping.items() if key==k or key==k+'-01')
  sha=hashlib.sha256((S/script).read_bytes()).hexdigest();sources[r.name]={'driver':script,'sha256':sha}
  assert (r/'exit').exists(),r
  t=(r/'time.log').read_text()
  def v(k):return next((x.rsplit(': ',1)[-1].strip() for x in t.splitlines() if k in x),'')
  w.writerow([r.name,(r/'exit').read_text().strip(),v('Elapsed (wall'),v('Maximum resident'),(r/'cgroup_memory_peak').read_text().strip(),v('Swaps'),' '.join((r/'argv.txt').read_text().splitlines()),manifest,script,sha])
assert len(sources)==19
(E/'receipt-driver-sources.json').write_text(json.dumps(sources,indent=2)+'\n')
print('All 19 completed receipts recorded')
