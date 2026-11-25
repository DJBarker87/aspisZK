#!/usr/bin/env python3
"""Summarize a retained WORK after the driver has exited; never starts a build."""
import argparse,json,pathlib,re
p=argparse.ArgumentParser(); p.add_argument('--work',required=True); p.add_argument('--output',required=True); a=p.parse_args()
w=pathlib.Path(a.work); dest=pathlib.Path(a.output); dest.mkdir(parents=True,exist_ok=True)
rows=[json.loads(x) for x in (w/'receipts.jsonl').read_text().splitlines()] if (w/'receipts.jsonl').exists() else []
short=[{k:r.get(k) for k in ('module','sha256','exit','wall_seconds','peak_rss_kib','swap')} for r in rows]
result={'driver_exit':(w/'driver.exit').read_text().strip() if (w/'driver.exit').exists() else None,'compiled':sum(r['exit']==0 for r in rows),'failed':sum(r['exit']!=0 for r in rows),'total_compile_wall_seconds':round(sum(r['wall_seconds'] for r in rows),3),'max_peak_rss_kib':max((r['peak_rss_kib'] or 0 for r in rows),default=0),'receipts':short}
(dest/'RECEIPTS.json').write_text(json.dumps(result,indent=2)+'\n')
for name in ('audit-output.txt','audit-receipt.json','failure.txt','disk.jsonl'):
 f=w/name
 if f.exists():
  text=f.read_text(errors='replace'); text=text.replace(str(w),'WORK'); text=re.sub(r'/home/[^\s:]+','[host-path]',text); (dest/name).write_text(text)
print(json.dumps({k:v for k,v in result.items() if k!='receipts'},indent=2))
