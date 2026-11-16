from pathlib import Path
import json,collections,re,hashlib
D=Path('/tmp/rebuild-x20');R=Path('docs/research/future-version/refine/rebuild-x20');d=json.loads((D/'results.json').read_text());plan=json.loads((D/'source-plan.json').read_text());g=json.loads((D/'build-graph.json').read_text());aff=set(json.loads((D/'affected.json').read_text()));rs={r['module']:r for r in d['results']};checks={}
checks['selected_all_accounted']=set(rs)=={r['module'] for r in plan['modules']}
checks['landed_count_1067']=sum(r['landed'] for r in rs.values())==1067
checks['no_rejected_axiom_names_on_successful_stdout']=all(not re.search(r'\b(?:sorryAx|ofReduceBool)\b',r.get('receipt',{}).get('stdout.log','')) for r in rs.values() if r['status']=='pass')
checks['all_attempts_unique']=len({r['attempt'] for r in rs.values() if 'attempt' in r})==sum('attempt' in r for r in rs.values())
checks['all_source_hashes_match']=all(hashlib.sha256((D/'src'/(m.replace('.','/')+'.lean')).read_bytes()).hexdigest()==r['source_sha256'] for m,r in rs.items())
intervals=[];limits_ok=True;zero_swap=True;oom=[];lp=(R/'lean_path_joint.txt').read_text().strip()
for m,r in rs.items():
 if 'attempt' not in r:continue
 rec=r['receipt'];lim=rec.get('limits.txt','');limits_ok &= 'memory.max 8589934592' in lim and 'memory.high 6442450944' in lim and 'memory.swap.max 0' in lim
 zero_swap &= bool(re.search(r'Swaps:\s+0\b',rec['time.log']))
 if re.search(r'oom(?:_kill)? [1-9]',rec.get('memory_events','')):oom.append(m)
 intervals.append((*map(float,rec['scope_wall'].split()),r['attempt']))
 assert int(rec['exit'])==r['exit']
 assert r['LEAN_PATH']==lp
intervals.sort();checks['scope_limits_correct']=bool(limits_ok);checks['zero_swaps']=bool(zero_swap);checks['no_oom_events']=not oom;checks['no_overlapping_scopes']=all(a[1]<=b[0] for a,b in zip(intervals,intervals[1:]));checks['all_receipts_complete']=all(r.get('receipt',{}).get('scope_wall') for r in rs.values() if 'attempt' in r)
violations=[]
for m,r in rs.items():
 if r['status']!='pass':continue
 seen=set();todo=[m]
 while todo:
  a=todo.pop()
  if a in seen:continue
  seen.add(a)
  if a in aff and not a.startswith(('Aeneas','AspisX1.','AspisX2.')):
   if a not in rs or rs[a]['status']!='pass':violations.append([m,a])
  todo+=g.get(a,[])
checks['no_affected_old_object_fallback_in_successful_closures']=not violations
out=dict(checks=checks,counts=dict(collections.Counter(r['status'] for r in rs.values())),successful_old_fallback_violations=violations,oom=oom,scope_intervals=intervals)
(R/'validation.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(checks,indent=2));assert all(checks.values())
