"""Status: target not yet established. Summarize copied fv_slot receipts."""
import csv,re
from pathlib import Path
r=Path(__file__).resolve().parent.parent/'results'
rows=[]
for p in sorted((r/'receipts').glob('R2IB-*')):
 def read(n):return (p/n).read_text().strip() if (p/n).exists() else ''
 t=read('time.log')
 def field(pattern):
  m=re.search(pattern,t,re.M);return m.group(1).strip() if m else ''
 rows.append(['Status: target not yet established',p.name,read('exit'),field(r'Elapsed \(wall clock\) time .*?: (.+)$'),field(r'Maximum resident set size \(kbytes\): (.+)$'),field(r'Swaps: (.+)$'),read('cgroup_memory_peak'),read('scope_wall'),read('argv.txt').replace('\n',' '),read('limits.txt').replace('\n',' ')])
with (r/'host-attempts.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','attempt','exit','wall','peak_rss_kib','swaps','cgroup_peak_bytes','scope_wall_start_end','argv','limits']);w.writerows(rows)
print('Status: target not yet established',len(rows),'attempts')
