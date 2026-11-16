module
import AspisX1.Funs
open Lean Elab Command Meta
set_option pp.fullNames true
set_option pp.universes true
set_option format.width 100000
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    let row := Json.mkObj [("name", toJson n.toString), ("type", toJson ty.pretty)]
    logInfo m!"X20JSON {row.compress}"
