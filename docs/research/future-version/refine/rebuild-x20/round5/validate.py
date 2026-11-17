#!/usr/bin/env python3
"""Record checks; no compile/replay, and no proof/source adaptation."""
from pathlib import Path
import json,gzip,re,hashlib,collections
P=Path('/tmp/rebuild-x20-round5');R=Path('docs/research/future-version/refine/rebuild-x20/round5')
plan=json.loads((R/'source-plan.json').read_text());delta=json.loads((R/'delta/plan.json').read_text())
base=json.loads((P/'results.json').read_text())['results'];dr=json.loads((P/'delta-results.json').read_text())['results'];scratch=json.loads((P/'scratch-results.json').read_text());audits=json.loads((P/'axioms-results.json').read_text());failed_audits=json.load(gzip.open(R/'axiom-inspector-failures.json.gz','rt'));flat_types=json.loads((P/'flat-types-results.json').read_text());allrows=base+dr;attempts=[r for r in allrows if 'attempt' in r]+scratch+audits+failed_audits+flat_types
checks={};checks['base_inventory_complete']=len(base)==sum(map(len,plan['orders'].values())) and len({r['universe']+':'+r['module'] for r in base})==len(base)
checks['delta_inventory_complete']={r['universe']+':'+r['module'] for r in dr}==set(delta['delta_order'])
checks['delta_existing_keys_unchanged']=not delta['existing_keys_changed']
checks['exact_source_hashes']=all(r['source_sha256']==delta['nodes'][r['universe']+':'+r['module']]['source_sha256'] for r in allrows)
checks['unique_attempts']=len({r['attempt'] for r in attempts})==len(attempts)
checks['complete_receipts']=all(all(k in r['receipt'] for k in ['argv.txt','exit','time.log','scope_wall','limits.txt','admission.log','stdout.log','stderr.log','cgroup_memory_peak','memory_events']) for r in attempts)
checks['required_caps']=all('memory.max 8589934592' in r['receipt']['limits.txt'] and 'memory.high 6442450944' in r['receipt']['limits.txt'] and 'memory.swap.max 0' in r['receipt']['limits.txt'] for r in attempts)
checks['zero_swaps']=all(re.search(r'Swaps: 0\s',r['receipt']['time.log']) for r in attempts)
checks['zero_oom_events']=all(not re.search(r'^oom(?:_kill|_group_kill)? [1-9]',r['receipt']['memory_events'],re.M) for r in attempts)
intervals=sorted(tuple(map(float,r['receipt']['scope_wall'].split())) for r in attempts)
checks['scopes_do_not_overlap']=all(a[1]<=b[0] for a,b in zip(intervals,intervals[1:]))
checks['receipt_exits_match']=all(int(r['receipt']['exit'])==r['exit'] for r in attempts)
checks['successful_stdout_has_no_forbidden_axioms']=all(not re.search(r'\b(sorryAx|ofReduceBool)\b',r['receipt']['stdout.log']) for r in attempts if r['exit']==0)
W='/home/dombarker/project-offloads/future-version-20261111';own=W+'/p0/rebuild-x20/round5/'
checks['no_historical_lane_path']=all(all('/p0/' not in p or p.startswith(own) for p in r['LEAN_PATH'].split(':')) for r in attempts)
checks['no_x6_or_old_library_path']=all('/x6/objs' not in r['LEAN_PATH'] and '/x3/aeneas-src/backends/lean/.lake/build/lib/lean' not in r['LEAN_PATH'] for r in attempts)
checks['candidate_scratch_only']=all('/scratch/' in r['output'] and '/scratch/out:' in r['LEAN_PATH'] for r in scratch if r['module']=='CoreArraySliceOps_sliceArrayEq_x20')
checks['normal_paths_exclude_candidate']=all('/scratch/out' not in r['LEAN_PATH'] for r in allrows if 'LEAN_PATH' in r)
checks['report_writers_confined']=all(r.get('filesystem_write_confinement')==own.rstrip('/') for r in allrows if r['module'] in ['AspisR33ConstantWalk','AspisGeomRound8Audit','P0EnvAudit'] and 'attempt' in r)
# Every fresh/key-reused input must have a successful predecessor, no stale fallback.
done={};dependency_errors=[]
for r in allrows:
 uid=r['universe']+':'+r['module']
 if r['status'] in ['pass','reused']:
  for dep in r['imports']:
   key=r['universe']+':'+dep
   if key in delta['nodes'] and (key not in done or done[key]['status'] not in ['pass','reused']):dependency_errors.append([uid,key])
 done[uid]=r
checks['dependency_success_ledger']=not dependency_errors
pure=[r for r in allrows if r.get('reuse_kind')=='committed-x6-aeneas-free']
checks['x6_reuse_only_unchanged_aeneas_free']=all(r['reuse_x6_aeneas_free'] and r['path'].startswith('evidence/aspis-extraction-20261112/x6-ported-src/') for r in pure)
checks['x6_objects_match_committed_manifest']=json.loads((R/'x6-object-check.json').read_text())['all_match']
metrics={}
for r in attempts:
 tm=r['receipt']['time.log'];m=re.search(r'Maximum resident set size \(kbytes\): (\d+)',tm);metrics[r['attempt']]=dict(target=r['module'],exit=r['exit'],wall=re.search(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)',tm)[1],peak_rss_kib=int(m[1]),swaps=int(re.search(r'Swaps: (\d+)',tm)[1]),cgroup_peak_bytes=int(r['receipt']['cgroup_memory_peak']),source_revision=r['source_revision'],source_sha256=r['source_sha256'])
result=dict(record_checks=checks,all_record_checks_pass=all(checks.values()),attempts=len(attempts),status_counts=dict(collections.Counter(r['status'] for r in allrows)),max_rss_kib=max(r['peak_rss_kib'] for r in metrics.values()),dependency_errors=dependency_errors,metrics=metrics)
(R/'validation.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:v for k,v in result.items() if k!='metrics'},indent=2));assert all(checks.values()),[k for k,v in checks.items() if not v]
