#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
import runpy,sys
from pathlib import Path
sys.argv=['run.py','helpers-only'];g=runpy.run_path(str(Path(__file__).with_name('run.py')));D=g['D'];P=D/'inventory-pp-probe';P.mkdir(exist_ok=False)
src=P/'Probe.lean';src.write_text('''module
import AspisX1.Funs
open Lean Elab Command Meta
run_cmd do
  let env ← getEnv
  let rows := env.constants.toList
  logInfo m!"X20COUNT {rows.length}"
  for (n, ci) in rows.take 5 do
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    logInfo m!"X20FIRST {n}: {ty}"
''')
g['lean']('inventory-pp-probe',src,P,str(g['W']/'x7/runs/d634ff96a62/verifier/native/out')+':'+g['OLD'])
