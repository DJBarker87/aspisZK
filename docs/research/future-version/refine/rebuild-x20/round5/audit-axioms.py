#!/usr/bin/env python3
"""One machine-name axioms audit, in small classified import batches.
Lean.collectAxioms is the operation behind #print axioms; JSON retains complete
Name.toString values, avoiding source-local pretty-printer abbreviations.
"""
from pathlib import Path
import os,time,json,re,subprocess,hashlib,gzip
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rebuild-x20/round5';A=D/'axioms';A.mkdir(exist_ok=True)
while not (D/'scratch.log').exists() or not (D/'scratch.log').read_text().rstrip().endswith('DONE'):
 print('WAIT_SCRATCH',time.time(),flush=True);time.sleep(60)
plan=json.loads((D/'plan.json').read_text());rows=json.loads((D/'results.json').read_text())['results'];pat=re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
if (D/'delta/results.json').exists():
 delta=json.loads((D/'delta/plan.json').read_text());plan['nodes'].update(delta['nodes']);plan['revision']=delta['revision']
 rows+=json.loads((D/'delta/results.json').read_text())['results']
for path in sorted((D/'scratch').glob('results-zerocheck-*.json')):
 row=json.loads(path.read_text())
 if row['exit']==0:
  rows.append(dict(row,universe='bound',**{'class':'model'},status='pass',landed=False))
groups={};named={};tasks=[]
baselines=sorted(json.load(gzip.open(D/'landing-axioms-final.json.gz','rt'))['declarations'])
for r in rows:
 if r['status']!='pass' and not (r['landed'] and r['status']=='reused'):continue
 names=sorted(set(m[1] for m in pat.finditer(r.get('receipt',{}).get('stdout.log',''))))
 if not names and not r['landed']:continue
 named[r['universe']+':'+r['module']]=names
 groups.setdefault((r['universe'],r['class']),[]).append(r)
# A single smallest import tests the generic inspector before any aggregation.
first=next(r for rs in groups.values() for r in rs if r['module']=='contracts.TrustedStd_rangeClone')
tasks.append((first['universe'],first['class'],[first]))
for (u,cl),rs in groups.items():
 rs=[r for r in rs if r is not first]
 for i in range(0,len(rs),20):tasks.append((u,cl,rs[i:i+20]))
(A/'src').mkdir(exist_ok=True);(A/'out').mkdir(exist_ok=True);results=[]
T='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'
for idx,(u,cl,rs) in enumerate(tasks):
 imports=sorted({r['module'] for r in rs});targets=sorted({n for r in rs for n in named[u+':'+r['module']]});name='AxiomsBatch'+str(idx)
 code='\n'.join('import '+m for m in imports)+'''
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let targets : Std.HashSet String := (TARGETS : List String).foldl (fun s n => s.insert n) {}
  let baselines : Std.HashSet String := ((BASELINES : String).splitOn "|").foldl (fun s n => s.insert n) {}
  let modules : Std.HashSet String := (MODULES : List String).foldl (fun s n => s.insert n) {}
  let mut found : Nat := 0
  for (n, ci) in env.constants.toList do
    let owner := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!.toString
      | none => "CURRENT"
    let requested := targets.contains n.toString
    if requested then found := found + 1
    let own := modules.contains owner
    let isAxiom := match ci with
      | .axiomInfo _ => true
      | _ => false
    if requested || (own && (baselines.contains n.toString || isAxiom)) then
      let axes ← collectAxioms n
      let row := Json.mkObj [("name", toJson n.toString), ("owner", toJson owner), ("axioms", toJson (axes.toList.map Name.toString))]
      logInfo m!"ROUND5_AXIOMS {row.compress}"
  unless found == targets.size do
    throwError "missing requested declarations: found {found}, expected {targets.size}"
'''.replace('TARGETS',json.dumps(targets,ensure_ascii=False)).replace('BASELINES',json.dumps('|'.join(baselines),ensure_ascii=False)).replace('MODULES',json.dumps(imports,ensure_ascii=False))
 src=A/'src'/(name+'.lean');src.write_text(code);out=A/'out'/(name+'.olean');lp=str(A/'out')+':'+(D/u/('lean_path_'+cl+'.txt')).read_text().strip()
 while (W/'p0/HOLD').exists():print('HOLD',name,flush=True);time.sleep(180)
 attempt='REBUILD-X20-R5-axioms-'+str(idx)+'-'+str(time.time_ns());cmd=[T,'-j1','-M7000','-DElab.async=false','-R',str(A/'src'),'-o',str(out),str(src)]
 r=dict(module=name,source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),source_revision=plan['revision'],source=code,universe=u,classification=cl,requested_by=imports,targets=targets,LEAN_PATH=lp,attempt=attempt,command=cmd,hold_checked_absent_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()))
 print('START',name,u,cl,flush=True)
 rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp})
 receipt=W/'receipts'/attempt;r.update(exit=rc,receipt={p.name:p.read_text() for p in receipt.iterdir() if p.is_file()});results.append(r)
 q=A/'results.json.new';q.write_text(json.dumps(results,indent=2)+'\n');q.replace(A/'results.json')
 print('END',name,rc,flush=True)
 if rc:raise RuntimeError('axiom inspector failed; no proof/source adaptation')
print('DONE',len(results),flush=True)
