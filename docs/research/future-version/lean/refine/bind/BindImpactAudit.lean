import AspisR33FailureBoundModel
import AspisR33Correspondence
import Lean.Util.FoldConsts

/-! Read-only inspection of the BASELINE environment, compiled with the lane
object overlay excluded. Direct type references distinguish R0P.Public from
LiteralTranscript.Public. No refinement theorem is introduced. -/
open Lean Elab Command
set_option maxRecDepth 100000
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for entry in env.constants.toList do
    let declName := entry.1
    let ci := entry.2
    match ci with
    | .thmInfo _ =>
      if ci.type.getUsedConstants.contains ``R0P.Public then
        count := count + 1
        logInfo m!"CORE_PUBLIC_STATEMENT {declName}\n{ci.type}"
    | _ => pure ()
  logInfo m!"CORE_PUBLIC_STATEMENT_COUNT {count}"
