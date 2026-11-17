module
import AspisX1.Funs
import AspisX2.Funs
open Lean Elab Command Meta
set_option maxHeartbeats 0
run_cmd do
  let h ← IO.FS.Handle.mk "/home/dombarker/project-offloads/future-version-20261111/x21env/gates-r3a/x21-inventory.jsonl" .write
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    if n.toString.startsWith "AspisX1." || n.toString.startsWith "AspisX2." then
      let row := Json.mkObj [("name", toJson n.toString), ("type", toJson (reprStr ci.type)), ("levels", toJson (reprStr ci.levelParams)), ("value", toJson (reprStr ci.value?))]
      h.putStrLn row.compress
  h.flush
