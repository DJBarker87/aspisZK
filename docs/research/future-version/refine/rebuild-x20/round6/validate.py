import json,gzip,re,collections,hashlib
from pathlib import Path
D=Path('docs/research/future-version/refine/rebuild-x20/round6');plan=json.loads((D/'source-plan.json').read_text());replay=json.load(gzip.open(D/'replay-receipts.json.gz','rt'))['results'];audits=json.load(gzip.open(D/'audit-receipts.json.gz','rt'));attempts=[r for r in replay if r['status']=='pass']+audits;errors=[];intervals=[];maxrss=(0,None);resource=[]
for r in attempts:
 p=r['receipt'];name=r['attempt'];t=p.get('time.log','');rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',t);swap=re.search(r'Swaps: (\d+)',t);wall=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)',t)
 if not rss or not swap or not wall:errors.append([name,'missing resource metrics']);continue
 rss=int(rss[1]);swap=int(swap[1]);maxrss=max(maxrss,(rss,name));resource.append(dict(attempt=name,target=r.get('module'),exit=r['exit'],wall=wall[1],peak_rss_kib=rss,swaps=swap,source_revision=r['source_revision'],source_sha256=r['source_sha256']))
 if swap!=0:errors.append([name,'swap nonzero'])
 for limit in ['memory.high 6442450944','memory.max 8589934592','memory.swap.max 0']:
  if limit not in p.get('limits.txt',''):errors.append([name,'missing limit '+limit])
 if not r.get('hold_checked_absent_utc'):errors.append([name,'missing HOLD check'])
 if 'admit' not in p.get('admission.log',''):errors.append([name,'missing admission'])
 if r['source_revision'] not in [plan['revision'],'48c1800709be2e954b7135203bfd472dea8466e2']:errors.append([name,'wrong revision'])
 if int(p['exit'])!=r['exit']:errors.append([name,'exit mismatch'])
 ev=dict(line.split() for line in p.get('memory_events','').splitlines())
 if any(int(ev.get(k,0)) for k in ['oom','oom_kill','oom_group_kill']):errors.append([name,'OOM'])
 if 'scope_wall' in p:
  start,end=map(float,p['scope_wall'].split());intervals.append((start,end,name))
intervals.sort()
for prev,nxt in zip(intervals,intervals[1:]):
 if prev[1]>nxt[0]:errors.append([prev[2],nxt[2],'overlapping scopes'])
ids=[r['universe']+':'+r['module'] for r in replay]
if len(ids)!=len(set(ids)) or set(ids)!=set(plan['nodes']):errors.append(['incomplete or duplicate source contexts'])
for r in replay:
 uid=r['universe']+':'+r['module']
 if r['key']!=plan['nodes'][uid]['key']:errors.append([uid,'recursive key mismatch'])
 if r['status']=='reused' and (not r['references'] or any(not f['same_inode'] for f in r['references'])):errors.append([uid,'invalid inode reference'])
 if r['status']=='pass' and (any('/p0/' in x or '/x6/' in x for x in r['LEAN_PATH'].split(':')[1:])):errors.append([uid,'historical overlay on path'])
summary=dict(valid=not errors,errors=errors,source_revision=plan['revision'],attempts=len(attempts),counts=dict(collections.Counter(r['status'] for r in replay)),fresh_compiles=sum(r['status']=='pass' for r in replay),audit_compiles=len(audits),nonzero_compile_attempts=[r['attempt'] for r in attempts if r['exit']],scope_overlap=False if not any('overlapping scopes' in e for e in errors) else True,maximum_rss_kib=maxrss[0],maximum_rss_attempt=maxrss[1],all_swaps_zero=all(r['swaps']==0 for r in resource))
(D/'validation.json').write_text(json.dumps(summary,indent=2)+'\n');(D/'resource-metrics.json').write_text(json.dumps(resource,indent=2)+'\n');print(json.dumps(summary,indent=2))
