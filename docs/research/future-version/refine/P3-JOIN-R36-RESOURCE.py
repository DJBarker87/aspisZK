from pathlib import Path
import json,datetime
w=Path('/home/dombarker/project-offloads/future-version-20261111');lane=w/'p0/parse'
rows=json.loads((lane/'r36-x20-compiles.json').read_text()); intervals=[]
for r in rows:
 p=w/'receipts'/r['attempt']
 start=(p/'limits.txt').stat().st_mtime_ns;end=(p/'exit').stat().st_mtime_ns
 intervals.append(dict(attempt=r['attempt'],start_ns=start,end_ns=end,start_UTC=datetime.datetime.fromtimestamp(start/1e9,datetime.timezone.utc).isoformat(),end_UTC=datetime.datetime.fromtimestamp(end/1e9,datetime.timezone.utc).isoformat(),limits=r['receipt_files'].get('limits.txt'),memory_events=r['receipt_files'].get('memory_events'),reservation=r['receipt_files'].get('admission.log')))
intervals.sort(key=lambda r:r['start_ns']);overlaps=[]
for i,a in enumerate(intervals):
 for b in intervals[i+1:]:
  if b['start_ns']>=a['end_ns']:break
  overlaps.append(dict(first=a['attempt'],second=b['attempt'],overlap_ns=min(a['end_ns'],b['end_ns'])-b['start_ns']))
result=dict(interval_basis='limits.txt and exit receipt mtimes, before launch and after the timed command',overlaps=overlaps,intervals=intervals)
(lane/'r36-x20-resources.json.new').write_text(json.dumps(result,indent=2)+'\n');(lane/'r36-x20-resources.json.new').replace(lane/'r36-x20-resources.json');print(len(intervals),'completed scopes;',len(overlaps),'overlaps')
