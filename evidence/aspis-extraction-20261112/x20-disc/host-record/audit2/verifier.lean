module
import AspisX1.Funs
open Lean Elab Command Meta
set_option pp.fullNames true
set_option pp.universes true
set_option format.width 100000
set_option maxHeartbeats 0
run_cmd liftTermElabM do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    let ty ← Meta.ppExpr ci.type
    let row := Json.mkObj [("name", toJson n.toString), ("type", toJson ty.pretty)]
    liftIO <| IO.println s!"X20JSON {row.compress}"
