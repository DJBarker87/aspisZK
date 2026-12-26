import Trees
import Attempt9
open Lean

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

run_cmd do
  Lean.Elab.Command.liftCoreM do
    let (_,seen) ← (V2.Coupling.abstractHash
      ``V2.Prover9.Checked.prove_f5w24_attempt_refines_wire_of_valid
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
    logInfo m!"Hash-dependent declarations: {(seen.toList.filter (·.2)).length}"

#print axioms OpenHash.V2.Prover9.Checked.prove_f5w24_attempt_refines_wire_of_valid
#check OpenHash.V2.Prover9.Checked.prove_f5w24_attempt_refines_wire_of_valid
