module
import AspisX1.Funs
open Lean Elab Command Meta
set_option pp.fullNames true
set_option pp.universes true
set_option format.width 100000
set_option maxHeartbeats 0
run_cmd liftTermElabM do
  let rows ← liftM <| IO.FS.Handle.mk "/home/dombarker/project-offloads/future-version-20261111/x20/audit4/verifier-old.jsonl" .write
  let trace ← liftM <| IO.FS.Handle.mk "/home/dombarker/project-offloads/future-version-20261111/x20/audit4/verifier-old.names" .write
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    liftM <| trace.putStrLn n.toString
    liftM <| trace.flush
    let ty ← Meta.ppExpr ci.type
    let row := Json.mkObj [("name", toJson n.toString), ("type", toJson ty.pretty)]
    liftM <| rows.putStrLn s!"X20JSON {row.compress}"
  liftM <| rows.flush
