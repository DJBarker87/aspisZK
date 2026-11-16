#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
import runpy,sys,shutil,json,csv
from pathlib import Path
sys.argv=['run.py','helpers-only'];g=runpy.run_path(str(Path(__file__).with_name('run.py')))
W=g['W'];D=g['D'];C=D/'unpatched-control';C.mkdir(exist_ok=False);src=C/'src';out=C/'out'
shutil.copytree(D/'aeneas-lib',src);shutil.copy2(g['B']/'Aeneas/Data/Discriminant.lean',src/'Aeneas/Data/Discriminant.lean');shutil.copytree(D/'aeneas-objs',out)
for m in json.loads((D/'library-order.json').read_text()):g['lean']('control-lib-'+m,src/(m.replace('.','/')+'.lean'),src,str(out)+':'+g['PK'],out/(m.replace('.','/')+'.olean'))
probe=C/'ModuleInventory.lean';probe.write_text('''module
import Aeneas
open Lean Elab Command Meta
set_option pp.fullNames true
set_option pp.universes true
set_option format.width 100000
run_cmd liftTermElabM do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i]! == `Aeneas.Data.Discriminant then
        let ty ← Meta.ppExpr ci.type
        let row := Json.mkObj [("name", toJson n.toString), ("type", toJson ty.pretty)]
        logInfo m!"X20JSON {row.compress}"
''')
for mode,lp in [('cached-old',g['OLD']),('fresh-unpatched',str(out)+':'+g['PK']),('patched',str(D/'aeneas-objs')+':'+g['PK'])]:g['lean']('control-inventory-'+mode,probe,C,lp)
def read(mode):
 import re
 return {r['name']:r['type'] for r in (json.loads(x) for x in re.findall(r'X20JSON (.*)',(D/f'logs/control-inventory-{mode}.log').read_text()))}
a=read('cached-old');b=read('fresh-unpatched');c=read('patched')
for title,x,y in [('cached-old_to_fresh-unpatched',a,b),('fresh-unpatched_to_patched',b,c)]:
 with (D/(title+'.tsv')).open('w') as f:
  writer=csv.writer(f,delimiter='\t');writer.writerow(['kind','name','old_type','new_type'])
  for n in sorted(set(x)-set(y)):writer.writerow(['removed',n,x[n],''])
  for n in sorted(set(y)-set(x)):writer.writerow(['added',n,'',y[n]])
  for n in sorted(set(x)&set(y)):
   if x[n]!=y[n]:writer.writerow(['type_changed',n,x[n],y[n]])
 print(title,'removed',sorted(set(x)-set(y)),'added',sorted(set(y)-set(x)),'type_changes',sum(x[n]!=y[n] for n in set(x)&set(y)))
