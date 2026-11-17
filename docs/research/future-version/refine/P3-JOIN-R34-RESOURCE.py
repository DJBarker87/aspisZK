from pathlib import Path
import json,datetime
w=Path('/home/dombarker/project-offloads/future-version-20261111');lane=w/'p0/parse'
rows=json.loads((lane/'r34-compiles.json').read_text()); intervals=[]
for r in rows:
 p=w/'receipts'/r['attempt']
 start=(p/'limits.txt').stat().st_mtime_ns;end=(p/'exit').stat().st_mtime_ns
 intervals.append(dict(attempt=r['attempt'],start_ns=start,end_ns=end,start_UTC=datetime.datetime.fromtimestamp(start/1e9,datetime.timezone.utc).isoformat(),end_UTC=datetime.datetime.fromtimestamp(end/1e9,datetime.timezone.utc).isoformat(),limits=r['receipt_files'].get('limits.txt'),memory_events=r['receipt_files'].get('memory_events'),reservation=r['receipt_files'].get('admission.log')))
intervals.sort(key=lambda r:r['start_ns']);overlaps=[]
for a,b in zip(intervals,intervals[1:]):
 if b['start_ns']<a['end_ns']:overlaps.append([a['attempt'],b['attempt']])
result=dict(interval_basis='limits.txt and exit receipt mtimes, before launch and after the timed command',overlaps=overlaps,intervals=intervals)
(lane/'r34-resources.json').write_text(json.dumps(result,indent=2)+'\n');print(len(intervals),'completed scopes;',len(overlaps),'overlaps')
