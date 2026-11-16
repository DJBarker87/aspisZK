#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
import runpy,sys
from pathlib import Path
sys.argv=['run.py','helpers-only'];g=runpy.run_path(str(Path(__file__).with_name('run.py')))
W=g['W'];D=g['D'];A=D/'audit4';A.mkdir(exist_ok=False)
for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 for mode,lp in [('old',str(W/f'x7/runs/d634ff96a62/{prog}/native/out')+':'+g['OLD']),('new',str(D/f'native/{prog}/out')+':'+str(D/'aeneas-objs')+':'+g['PK'])]:
  code='''module
import NS.Funs
open Lean Elab Command Meta
set_option pp.fullNames true
set_option pp.universes true
set_option format.width 100000
set_option maxHeartbeats 0
run_cmd liftTermElabM do
  let rows ← liftM <| IO.FS.Handle.mk "ROWS" .write
  let trace ← liftM <| IO.FS.Handle.mk "TRACE" .write
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    liftM <| trace.putStrLn n.toString
    liftM <| trace.flush
    let ty ← Meta.ppExpr ci.type
    let row := Json.mkObj [("name", toJson n.toString), ("type", toJson ty.pretty)]
    liftM <| rows.putStrLn s!"X20JSON {row.compress}"
  liftM <| rows.flush
'''.replace('NS',ns).replace('ROWS',str(A/f'{prog}-{mode}.jsonl')).replace('TRACE',str(A/f'{prog}-{mode}.names'))
  src=A/(prog+'-'+mode+'.lean');src.write_text(code)
  g['lean']('inventory4-'+prog+'-'+mode,src,A,lp)
