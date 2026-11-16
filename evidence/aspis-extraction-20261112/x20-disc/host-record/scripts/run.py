#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import os,sys,subprocess,json,shutil,re,time,hashlib
W=Path('/home/dombarker/project-offloads/future-version-20261111'); D=W/'x20'; B=W/'x3/aeneas-src/backends/lean'; L=D/'aeneas-lib'; O=D/'aeneas-objs'; T=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'; PK=(D/'packages-path.txt').read_text().strip(); OLD=str(B/'.lake/build/lib/lean')+':'+PK
(D/'logs').mkdir(exist_ok=True)
def lean(label,src,root,lp,out=None,expect=0):
 cmd=[str(T),'-j1','-M7000','-DElab.async=false','-DmaxErrors=100000','-R',str(root)]
 if out:
  out.parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(out)]
 cmd+=[str(src)]; log=D/'logs'/f'{label}.log'; tm=D/'logs'/f'{label}.time'
 with log.open('w') as f: rc=subprocess.run(['/usr/bin/time','-v','-o',str(tm)]+cmd,cwd=root,env={**os.environ,'LEAN_PATH':lp,'PATH':'/usr/bin:/bin'},stdout=f,stderr=subprocess.STDOUT).returncode
 errors=len(re.findall(r': error',log.read_text())); print(label,rc,errors,flush=True)
 with (D/'exits.jsonl').open('a') as f:f.write(json.dumps(dict(label=label,exit=rc,errors=errors,command=cmd,lean_path=lp,expect=expect))+'\n')
 if rc!=expect or (expect==0 and errors):raise RuntimeError(label)
 return log
stage=sys.argv[1]
if stage=='library':
 O.mkdir(exist_ok=False)
 lean('missing-unchanged-object',L/'Aeneas/Data/Discriminant.lean',L,str(O)+':'+PK,O/'Aeneas/Data/Discriminant.olean',1)
 affected=json.loads((D/'library-order.json').read_text()); copied=[]
 for p in (B/'.lake/build/lib/lean').rglob('*'):
  if not p.is_file():continue
  rel=p.relative_to(B/'.lake/build/lib/lean'); m=str(rel).split('.')[0].replace('/','.')
  if m in affected:continue
  target=O/rel;target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,target);copied.append(str(rel))
 (D/'unchanged-objects-copied.json').write_text(json.dumps(copied,indent=2))
 for m in affected:lean('lib-'+m,L/(m.replace('.','/')+'.lean'),L,str(O)+':'+PK,O/(m.replace('.','/')+'.olean'))
elif stage=='native':
 for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
  dest=D/'native'/prog;src=dest/'src';out=dest/'out';(src/ns).mkdir(parents=True,exist_ok=False)
  raw=W/f'x7/runs/d634ff96a62/{prog}/aeneas/raw/{ns}'
  for m in ['TypesExternal','Types','FunsExternal','Funs']:
   p=raw/(m+('_Template' if m.endswith('External') else '')+'.lean');shutil.copy2(p,src/ns/(m+'.lean'))
   lean(prog+'-'+m,src/ns/(m+'.lean'),src,str(out)+':'+str(O)+':'+PK,out/ns/(m+'.olean'))
elif stage=='joint':
 dest=D/'joint';shutil.copytree(W/'x19/final03/src',dest/'src');src=dest/'src';out=dest/'out';lp=str(out)+':'+str(O)+':'+PK
 # Independent duplicate global name plant, before real joint.
 for name in ['DuplicateA','DuplicateB']:
  (src/(name+'.lean')).write_text('module\npublic def x20_duplicate_global : Nat := 0\n')
  lean(name,src/(name+'.lean'),src,lp,out/(name+'.olean'))
 (src/'DuplicatePlant.lean').write_text('module\nimport DuplicateA\nimport DuplicateB\n')
 lean('joint-plant',src/'DuplicatePlant.lean',src,lp,expect=1)
 for ns,m in [('AspisShared','TypesExternal'),('AspisShared','FunsExternal')]+[(ns,m) for ns in ['AspisX1','AspisX2'] for m in ['TypesExternal','Types','FunsExternal','Funs']]:
  lean('joint-'+ns+'-'+m,src/ns/(m+'.lean'),src,lp,out/ns/(m+'.olean'))
 lean('joint-real',src/'JointSmoke.lean',src,lp,out/'JointSmoke.olean')
 (D/'joint-lean-path.txt').write_text(lp+'\n')
elif stage=='audit':
 audit=D/'audit';audit.mkdir(exist_ok=False)
 for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
  code='''module
import NS.Funs
open Lean Elab Command Meta
set_option pp.fullNames true
set_option pp.universes true
set_option pp.width 100000
set_option format.width 100000
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    let row := Json.mkObj [("name", toJson n.toString), ("type", toJson ty.pretty)]
    logInfo m!"X20JSON {row.compress}"
'''.replace('NS',ns).replace('set_option pp.width 100000\n','')
  src=audit/(prog+'.lean');src.write_text(code)
  for mode,lp in [('old',str(W/f'x7/runs/d634ff96a62/{prog}/native/out')+':'+OLD),('new',str(D/f'native/{prog}/out')+':'+str(O)+':'+PK)]:
   lean('inventory-'+prog+'-'+mode,src,audit,lp)
