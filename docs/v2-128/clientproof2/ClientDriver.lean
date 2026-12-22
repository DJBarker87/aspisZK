import Sessions
import Durable
noncomputable section
namespace V2.ClientProof.Driver
open Lean AspisV2Client f5w24_prover wallet_driver
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

-- Abstract only the six calls in the parallel branch and its reservation.
-- Specialising their parameters recovers the translated definition.
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let calls := [``reserve_seed, ``invoke, ``ProverSessionC1.start_attempt, ``ProverSessionC1.finish_c1,
      ``ProverSessionC2.finish_c2, ``ProverSessionFolded.finish_folded]
    let info ← getConstInfoDefn ``wallet_driver.prove_f5w24_attempt
    let mut val := info.value
    let mut ty := info.type
    for k in calls.reverse do
      let arg := (← getConstInfo k).type
      let a := mkFVar (← mkFreshFVarId)
      let val' := val.replace fun e => if e.isConstOf k then some a else none
      if val' == val then throwError "missing driver call {k}"
      val := mkLambda k.getString!.toName .default arg (val'.abstract #[a])
      ty := mkForall k.getString!.toName .default arg ty
    let n := `V2.ClientProof.Driver.interpret
    addDecl (.defnDecl ⟨⟨n,[],ty⟩,val,info.hints,.safe,[n]⟩)

theorem original : interpret reserve_seed invoke ProverSessionC1.start_attempt
    ProverSessionC1.finish_c1 ProverSessionC2.finish_c2 ProverSessionFolded.finish_folded =
    wallet_driver.prove_f5w24_attempt := by with_unfolding_all rfl

#print axioms original
end V2.ClientProof.Driver
