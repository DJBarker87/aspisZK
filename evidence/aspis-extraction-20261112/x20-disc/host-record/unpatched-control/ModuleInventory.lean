module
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
