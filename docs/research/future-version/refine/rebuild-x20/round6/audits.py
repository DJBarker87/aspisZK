#!/usr/bin/env python3
from pathlib import Path
import os,time,json,re,subprocess,hashlib,fcntl
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rebuild-x20/round6';A=D/'audits';A.mkdir(exist_ok=True);(A/'src').mkdir(exist_ok=True);(A/'out').mkdir(exist_ok=True)
# Shared lane lock: this controller never overlaps the replay or another audit.
lock=(D/'controller.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX)
plan=json.loads((D/'plan.json').read_text());rows=json.loads((D/'results.json').read_text())['results'];assert len(rows)==sum(map(len,plan['orders'].values()))
T='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean';results=json.loads((A/'results.json').read_text()) if (A/'results.json').exists() else []
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def atomic(p,obj):q=p.with_name(p.name+'.new');q.write_text(json.dumps(obj,indent=2)+'\n');q.replace(p)
# Diagnostic copy of the pinned toolchain's collector, in a new namespace.
# It is inspector code only; the installed library and all proof sources stay byte-identical.
collector_source=(D/'CollectAxioms.lean.txt').read_text()
helper=collector_source.split('namespace CollectAxioms\n',1)[1].split('end CollectAxioms',1)[0]
helper='open Lean\nnamespace RebuildX20Audit\n'+helper+'\nend RebuildX20Audit\n'
def run(kind,mods,lp,extra='',provenance=None):
 prior=next((r for r in results if r['kind']==kind and r['imports']==mods and r['LEAN_PATH']==lp and r['exit']==0),None)
 if prior:return prior
 name='Inspect'+str(len(results));targets=sorted({n for r in rows if r['module'] in mods for n in re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",r.get('receipt',{}).get('stdout.log',''))}) if kind!='old-baseline' else [];code='\n'.join('import '+m for m in mods)+'''
import Lean
import Lean.Util.CollectAxioms
HELPER
open Lean Elab Command Meta
set_option pp.fullNames true
set_option pp.universes true
set_option format.width 100000
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let modules : List String := MODULES
  let requested : List String := REQUESTED
  for (n, ci) in env.constants.toList do
    let owner := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!.toString
      | none => "CURRENT"
    if modules.contains owner || requested.contains n.toString then
      let axes ← collectAxioms n
      let ty ← liftTermElabM <| Meta.ppExpr ci.type
      let kind := match ci with
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "def"
        | .thmInfo _ => "theorem"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | _ => "other"
      logInfo m!"R6_DECL {(Json.mkObj [("name",toJson n.toString),("owner",toJson owner),("kind",toJson kind),("type",toJson (ty.pretty 100000)),("axioms",toJson (axes.toList.map Name.toString))]).compress}"
'''.replace('HELPER',helper).replace('MODULES',json.dumps(mods)).replace('REQUESTED',json.dumps(targets))+extra+'\n'+'\n'.join('#print axioms '+n for n in targets if not n.startswith('_private.') and all(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*',c) for c in n.split('.')))
 src=A/'src'/(name+'.lean');q=src.with_suffix('.lean.new');q.write_text(code);q.replace(src);out=A/'out'/(name+'.olean')
 while (W/'p0/HOLD').exists():print('HOLD',name,flush=True);time.sleep(180)
 attempt='REBUILD-X20-R6-'+kind+'-'+str(time.time_ns());cmd=[T,'-j1','-M7000','-DElab.async=false','-R',str(A/'src'),'-o',str(out),str(src)]
 r=dict(kind=kind,module=name,imports=mods,source=code,source_sha256=sha(src),source_revision=plan['revision'],LEAN_PATH=lp,command=cmd,attempt=attempt,provenance=provenance,hold_checked_absent_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()))
 if (W/'p0/HOLD').exists():raise RuntimeError('HOLD appeared before admission')
 print('START',kind,mods,flush=True);rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp});receipt=W/'receipts'/attempt;r.update(exit=rc,receipt={p.name:p.read_text() for p in receipt.iterdir() if p.is_file()});results.append(r);atomic(A/'results.json',results);print('END',kind,rc,flush=True)
 if rc:print('NONZERO',json.dumps(r),flush=True)
 return r
accepted=':'.join(p for p in (W/'x20/joint-lean-path.txt').read_text().strip().split(':') if Path(p).exists());lp=str(D/'bound/out')+':'+accepted
# First focused diagnostic: imported cache versus fresh, uncached kernel walk.
extra='''
#print AspisX2.solana_system_interface.instruction.create_account_with_seed
#print AspisRefine.Pool.SeedCreationCalls
#print AspisRefine.Pool.SeedCreationCalls.create
#print axioms AspisRefine.Pool.SeedCreationCalls
#print axioms AspisRefine.Pool.SeedCreationCalls.create
run_cmd do
  for n in [`AspisRefine.Pool.SeedCreationCalls, `AspisRefine.Pool.SeedCreationCalls.create] do
    let env ← getEnv
    let fresh := RebuildX20Audit.runM (env.setExporting false) (RebuildX20Audit.collectAndGet (fun _ _ => none) n)
    logInfo m!"R6_FRESH {(Json.mkObj [("name",toJson n.toString),("axioms",toJson (fresh.toList.map Name.toString))]).compress}"
'''
extra+='''
run_cmd do
  let env ← getEnv
  let cached := RebuildX20Audit.runM (env.setExporting false) do
    let _ ← RebuildX20Audit.collectAndGet (fun _ _ => none) `AspisRefine.Pool.SeedCreationCalls.create
    RebuildX20Audit.collectAndGet (fun _ _ => none) `AspisRefine.Pool.SeedCreationCalls
  logInfo m!"R6_CYCLE_CACHE {(Json.mkObj [("name",toJson "AspisRefine.Pool.SeedCreationCalls"),("axioms",toJson (cached.toList.map Name.toString))]).compress}"
'''
diagnostic=run('seed-diagnostic',['AspisPoolSeedCreationTrace'],lp,extra)
if diagnostic['exit']:raise RuntimeError('focused inspector preflight failed; stop before batches')
# Missing historical baselines: exact recorded old paths, never a new X20 path.
candidates=json.loads((D/'old-environment-candidates.json').read_text());recovery=[]
for m,cs in sorted(candidates.items()):
 chosen=None;checks=[]
 for c in cs:
  roots=c['LEAN_PATH'].split(':');obj=next((Path(p)/(m.replace('.','/')+'.olean') for p in roots if (Path(p)/(m.replace('.','/')+'.olean')).is_file()),None)
  if not obj:continue
  root=next(p for p in roots if obj==Path(p)/(m.replace('.','/')+'.olean'))
  possible=[Path(p) for p in c.get('source_candidates',[])]+[Path(root.replace('/pool-objs','/pool-src').replace('/objs','/src'))/(m.replace('.','/')+'.lean')]
  checks.append(dict(object=str(obj),source_candidates=[str(p) for p in possible]))
  source=next((p for p in possible if p.is_file() and sha(p)==c['expected_source_sha256']),None)
  if source:
   chosen=dict(c,input_object=str(obj),input_object_sha256=sha(obj),retained_source=str(source),retained_source_sha256=sha(source));break
 if chosen:
  oldextra=''
  if m=='AspisPoolSeedCreationTrace':
   oldextra='''
run_cmd do
  let env ← getEnv
  let n := `AspisRefine.Pool.SeedCreationCalls
  let fresh := RebuildX20Audit.runM (env.setExporting false) (RebuildX20Audit.collectAndGet (fun _ _ => none) n)
  logInfo m!"R6_FRESH_OLD {(Json.mkObj [("name",toJson n.toString),("axioms",toJson (fresh.toList.map Name.toString))]).compress}"
'''
  r=run('old-baseline',[m],chosen['LEAN_PATH'],oldextra,provenance=chosen);recovery.append(dict(module=m,exit=r['exit'],attempt=r['attempt'],provenance=chosen))
 else:recovery.append(dict(module=m,status='UNRECOVERED',reason='No recorded old path with an available object and hash-matched retained source.',checks=checks,candidate_records=len(cs)))
 atomic(A/'old-recovery.json',recovery)
# Audit each recompiled context and the 39 missing-evidence contexts. Reuse other
# round-5 comparisons; no unchanged whole-manifest axiom replay.
missing=set(candidates);groups={}
for r in rows:
 if r['status'] not in ['pass','reused']:continue
 if r['status']=='pass' or r['module'] in missing:
  groups.setdefault(r['universe'],[]).append(r['module'])
for u,mods in groups.items():
 lp=str(D/u/'out')+':'+accepted
 for i in range(0,len(mods),12):run('current-axioms',mods[i:i+12],lp)
print('DONE',len(results),flush=True)
