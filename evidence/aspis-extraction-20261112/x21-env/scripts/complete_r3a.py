# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import hashlib, json, os, re, subprocess, sys
W=Path('/home/dombarker/project-offloads/future-version-20261111'); D=W/'x21env'; J=D/'joint'; S=J/'src'; O=J/'out'; L=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'
sys.dont_write_bytecode=True
sys.path.insert(0,str(W/'x7/bin'))
from fv_package_joint_r3a import manifest, equal, save
lp=str(O)+':'+str(W/'x20/aeneas-objs')+':'+(W/'x20/packages-path.txt').read_text().strip()
(J/'LEAN_PATH.txt').write_text(lp+'\n')
modules=['AspisShared/'+m for m in ['TypesExternal','FunsExternal']]+[ns+'/'+m for ns in ['AspisX1','AspisX2'] for m in ['TypesExternal','Types','FunsExternal','Funs']]
reuse=[]; changed=[]
for m in modules:
 src=S/(m+'.lean'); old=W/'x20/joint/src'/(m+'.lean')
 if src.read_bytes()!=old.read_bytes(): changed.append(m); continue
 refs=[]
 for original in sorted((W/'x20/joint/out'/m).parent.glob(Path(m).name+'.*')):
  target=O/original.relative_to(W/'x20/joint/out'); target.parent.mkdir(parents=True,exist_ok=True)
  os.link(original,target)
  assert os.path.samefile(original,target)
  refs.append({'source':str(original),'reference':str(target),'sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'device':target.stat().st_dev,'inode':target.stat().st_ino})
 assert any(r['source'].endswith('.olean') for r in refs)
 reuse.append({'module':m,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'method':'hard link; same device and inode; no copied object bytes','references':refs})
save(J/'reuse.json',reuse)
records=[]
def lean(label,src,root=S,path=lp,output=None,expected=0):
 attempt='X21ENV-r3a2-'+label
 command=['env','PATH=/usr/bin:/bin','LEAN_PATH='+path,str(L),'-j1','-M7000','-DElab.async=false','-DmaxErrors=100000','-R',str(root)]
 if output: command+=['-o',str(output)]
 command+=[str(src)]
 rc=subprocess.run(['bash',str(W/'fv_slot.sh'),attempt,'2400']+command,env=dict(os.environ,FV_CAP_G='8',PYTHONDONTWRITEBYTECODE='1')).returncode
 record={'attempt':attempt,'command':command,'exit':rc,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest()}
 records.append(record); save(J/'round2-compiles.json',records)
 assert rc==expected,(attempt,rc)
 return W/'receipts'/attempt
for m in changed:
 target=O/(m+'.olean');target.parent.mkdir(parents=True,exist_ok=True)
 lean(m.replace('/','-'),S/(m+'.lean'),output=target)
lean('JointSmoke',S/'JointSmoke.lean',output=O/'JointSmoke.olean')
G=D/'gates-r3a'; G.mkdir()
axioms=G/'ChangedAxioms.lean'
axioms.write_text('module\nimport AspisX2.Funs\n#print axioms AspisX2.pair_forest.decode_checkpoint_lanes_box_v1\n#print axioms AspisX2.vault.withdrawal_vault_authority_v1\n')
lean('changed-axioms',axioms,G)
# Compiled declaration names, kernel types, universe parameters and values.
code='''module
import AspisX1.Funs
import AspisX2.Funs
open Lean Elab Command Meta
set_option maxHeartbeats 0
run_cmd do
  let h ← IO.FS.Handle.mk "OUTPUT" .write
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    if n.toString.startsWith "AspisX1." || n.toString.startsWith "AspisX2." then
      let row := Json.mkObj [("name", toJson n.toString), ("type", toJson (reprStr ci.type)), ("levels", toJson (reprStr ci.levelParams)), ("value", toJson (reprStr ci.value?))]
      h.putStrLn row.compress
  h.flush
'''
for mode,path in [('x20',str(W/'x20/joint/out')+':'+str(W/'x20/aeneas-objs')+':'+(W/'x20/packages-path.txt').read_text().strip()),('x21',lp)]:
 src=G/(mode+'-inventory.lean');src.write_text(code.replace('OUTPUT',str(G/(mode+'-inventory.jsonl'))))
 lean(mode+'-inventory',src,G,path)
# Real guard against final objects; unchanged contaminated control retained from round 1.
receipt=lean('stale-excluded-real',D/'guard/Guard.lean',D/'guard',expected=1)
assert "unknown module prefix 'AspisPoolHandlerStep'" in (receipt/'stdout.log').read_text()
# Close unchanged-input and installed-file checks with the original orchestration snapshot.
from fv_package_joint_r3a import ORIGINAL
# raw-before contains the exact ten routed raw names.
equal(manifest(D/'runs/4d5140e0925',json.loads((J/'raw-before.json').read_text())),json.loads((J/'raw-before.json').read_text()),'raw unchanged')
equal(manifest(W/'x7/bin',json.loads((J/'driver-before.json').read_text())),json.loads((J/'driver-before.json').read_text()),'installed unchanged')
save(J/'objects.json',manifest(O))
save(J/'gates.json',{'status':'target not yet established','packaging':'PASS; retained X21ENV-r3a-package receipt','raw_unchanged':'PASS','installed_unchanged':'PASS','joint_exit':0,'compiled':changed,'reused':[r['module'] for r in reuse],'stale_guard_exit':1,'inventory_and_axioms':'await post-check'})
print('ROUND2 COMPILES COMPLETE',flush=True)
