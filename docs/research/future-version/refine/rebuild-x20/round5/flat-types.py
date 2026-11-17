#!/usr/bin/env python3
"""Recover exact raw/packaged type displays with Format.pretty width fixed.
No theorem/proof change. Runs only after the machine-name axiom audit ends.
Raw paths are accepted X20 native objects, never historical proof-lane roots.
"""
from pathlib import Path
import os,time,json,subprocess,hashlib,re
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rebuild-x20/round5';F=D/'flat-types';F.mkdir(exist_ok=True)
while not re.search(r'^DONE \d+\s*$',(D/'axioms-v11.log').read_text(),re.M):
 print('WAIT_AXIOMS',time.time(),flush=True);time.sleep(60)
rows=json.loads((D/'external-map-inputs.json').read_text());T='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean';pk=(W/'x20/packages-path.txt').read_text().strip();joint=(W/'x20/joint-lean-path.txt').read_text().strip();(F/'src').mkdir(exist_ok=True);(F/'out').mkdir(exist_ok=True);results=[]
for kind,imports,names,extra in [
 ('raw-verifier',['AspisX1.FunsExternal'],sorted({r['old_name'] for r in rows if r['program']=='verifier'}),str(W/'x20/native/verifier/out')+':'+str(W/'x20/aeneas-objs')+':'+pk),
 ('raw-pool',['AspisX2.FunsExternal'],sorted({r['old_name'] for r in rows if r['program']=='pool'}),str(W/'x20/native/pool/out')+':'+str(W/'x20/aeneas-objs')+':'+pk),
 ('packaged',['AspisX1.FunsExternal','AspisX2.FunsExternal'],sorted({r['new_name'] for r in rows}),joint)]:
 name='FlatTypes_'+kind.replace('-','_');code='module\n'+'\n'.join('import '+m for m in imports)+'''
open Lean Elab Command Meta
set_option pp.fullNames true
set_option format.width 100000
run_cmd do
  let env ← getEnv
  let names : List Name := [NAMES]
  for n in names do
    let some ci := env.find? n | throwError "missing {n}"
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    logInfo m!"ROUND5_FLAT_TYPE {Json.compress (Json.mkObj [("name", toJson n.toString), ("type", toJson (ty.pretty 100000))])}"
'''.replace('NAMES',', '.join('`'+n for n in names))
 src=F/'src'/(name+'.lean');src.write_text(code);out=F/'out'/(name+'.olean');lp=str(F/'out')+':'+extra
 assert '/p0/' not in extra and '/x6/' not in extra
 while (W/'p0/HOLD').exists():print('HOLD',name,flush=True);time.sleep(180)
 attempt='REBUILD-X20-R5-flat-types-'+kind+'-'+str(time.time_ns());cmd=[T,'-j1','-M7000','-DElab.async=false','-R',str(F/'src'),'-o',str(out),str(src)];r=dict(module=name,kind=kind,source=code,source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),source_revision='76a8dc55cac1cf2ff32f9ce2b85995c0428d4ed7',LEAN_PATH=lp,command=cmd,attempt=attempt,hold_checked_absent_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()));print('START',kind,flush=True)
 rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp});rd=W/'receipts'/attempt;r.update(exit=rc,receipt={p.name:p.read_text() for p in rd.iterdir() if p.is_file()});results.append(r);q=F/'results.json.new';q.write_text(json.dumps(results,indent=2)+'\n');q.replace(F/'results.json');print('END',kind,rc,flush=True)
 if rc:raise RuntimeError('fixed-width type inspector failed; no proof/source adaptation')
print('DONE',flush=True)
