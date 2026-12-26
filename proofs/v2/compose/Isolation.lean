import compose.Withdrawal

namespace V2.Compose
open Lean

-- Elaborate both soundness statements before the witness module exists.
run_cmd do
  let env ← getEnv
  for n in [`V2.Compose.stackHeightLivenessRow, `V2.Compose.clearReturnDataLivenessRow,
            `V2.Compose.Linked.Withdrawal.sysvarLivenessRow] do
    if env.contains n then throwError "unexpected witness dependency {n}"

example {R I V : Type} {h m Q k t : ℕ} (E : Experiment R I V h m Q k) :
    E.Runtime → E.Coupling → (A : E.SerialReduction t) → E.GamesFor A → E.Security t :=
  v2_composed_security_pin5 E

example {R I V : Type} (d : Linked.Withdrawal R I V) :
    d.trial.Runtime → d.source.Coupling →
    Linked.Withdrawal.Poseidon2W24 d.source.schedule → d.trial.Security 256 :=
  d.security

#check @v2_composed_security_pin5
#check @Linked.Withdrawal.security
#print axioms v2_composed_security_pin5
#print axioms Linked.Withdrawal.security
end V2.Compose
