#!/usr/bin/env python3
from pathlib import Path
import os,time,json,re,subprocess,hashlib,fcntl
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rebuild-x20/round7';A=D/'audits';A.mkdir(exist_ok=True);(A/'src').mkdir(exist_ok=True);(A/'out').mkdir(exist_ok=True)
# Shared lane lock: this controller never overlaps the replay or another audit.
lock=(D/'controller.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX)
plan=json.loads((D/'plan.json').read_text());rows=json.loads((D/'results.json').read_text())['results'];assert len(rows)==sum(map(len,plan['orders'].values()))
T='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean';results=json.loads((A/'results.json').read_text()) if (A/'results.json').exists() else []
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def atomic(p,obj):q=p.with_name(p.name+'.new');q.write_text(json.dumps(obj,indent=2)+'\n');q.replace(p)
# Diagnostic copy of the pinned toolchain's collector, in a new namespace.
# It is inspector code only; the installed library and all proof sources stay byte-identical.
helper=''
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
      logInfo m!"R7_DECL {(Json.mkObj [("name",toJson n.toString),("owner",toJson owner),("kind",toJson kind),("type",toJson (ty.pretty 100000)),("axioms",toJson (axes.toList.map Name.toString))]).compress}"
'''.replace('HELPER',helper).replace('MODULES',json.dumps(mods)).replace('REQUESTED',json.dumps(targets))+extra+'\n'+'\n'.join('#print axioms '+n for n in targets if not n.startswith('_private.') and all(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*',c) for c in n.split('.')))
 src=A/'src'/(name+'.lean');q=src.with_suffix('.lean.new');q.write_text(code);q.replace(src);out=A/'out'/(name+'.olean')
 while (W/'p0/HOLD').exists():print('HOLD',name,flush=True);time.sleep(180)
 attempt='REBUILD-X20-R7-'+kind+'-'+str(time.time_ns());cmd=[T,'-j1','-M7000','-DElab.async=false','-R',str(A/'src'),'-o',str(out),str(src)]
 r=dict(kind=kind,module=name,imports=mods,source=code,source_sha256=sha(src),source_revision=plan['revision'],LEAN_PATH=lp,command=cmd,attempt=attempt,provenance=provenance,hold_checked_absent_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()))
 if (W/'p0/HOLD').exists():raise RuntimeError('HOLD appeared before admission')
 print('START',kind,mods,flush=True);rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp});receipt=W/'receipts'/attempt;r.update(exit=rc,receipt={p.name:p.read_text() for p in receipt.iterdir() if p.is_file()});results.append(r);atomic(A/'results.json',results);print('END',kind,rc,flush=True)
 if rc:print('NONZERO',json.dumps(r),flush=True)
 return r

accepted=':'.join(p for p in (W/'x20/joint-lean-path.txt').read_text().strip().split(':') if Path(p).exists())
old=json.loads((D.parent/'round6/plan.json').read_text())
groups={}
for r in rows:
 if r['universe']+':'+r['module'] not in old['nodes'] and r['status']=='pass':groups.setdefault(r['universe'],[]).append(r['module'])
for u,mods in groups.items():
 lp=str(D/u/'out')+':'+str(D.parent/'round6'/u/'out')+':'+accepted
 for root in lp.split(':'):assert not subprocess.check_output(['find',root,'-type','l'],text=True)
 for i in range(0,len(mods),8):
  result=run('delta-axioms',mods[i:i+8],lp)
  if result['exit']:raise RuntimeError('audit failed; review before continuing')
lp=(D.parent/'lean_path_joint.txt').read_text().strip()
run('dispositions',['AspisRRObligationPublicHybridLaw','TrustedStd_rangeClone','contracts.TrustedStd_rangeClone'],lp,'\n#print axioms AspisRR.Obligations.PublicHybridLaw\n#print axioms AspisContracts.TrustedStd.rangeClone\n')
provenance=json.loads((D/'public-law-baseline-provenance.json').read_text())
rec=provenance['receipt'];m='AspisRRObligationPublicHybridLaw';src=W/'p0/rr/src'/(m+'.lean');obj=W/'p0/rr/objs'/(m+'.olean')
assert sha(src)==rec['source_sha256']==plan['nodes']['bound:'+m]['source_sha256']
provenance.update(retained_source=str(src),retained_source_sha256=sha(src),retained_object=str(obj),retained_object_sha256=sha(obj))
lp=rec['LEAN_PATH'].removeprefix('LEAN_PATH=')
run('round17-baseline',[m],lp,'\n#print axioms AspisRR.Obligations.PublicHybridLaw\n',provenance)
print('AUDITS_DONE',len(results),flush=True)
