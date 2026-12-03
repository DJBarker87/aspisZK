import SatCall

/-! Verification that the model's real guard triple (`PTOP.Satisfier.Payment.earlyGuard`,
`traceGuard`, `guard4` in `SatCall.lean`) consists of fixed public tests on the challenges
(`List Q4 → Bool` and `PublicChallenges7 → Bool`, completely independent of the payment,
witness, or public statement) and that the real availability `(PTOP.Satisfier.Payment.data t).available`
is the constant `fun _ => true`. Thus the constant-guard / constant-readiness hypotheses
`hguards` and `hready` of `RrFixAvgPublic.redirect_resistance_table_compiled_averaged_public`
hold literally for the model's real effects. -/

set_option autoImplicit false

noncomputable section
namespace ManySpend.RrFix

open PVSim.Causal PVSim.Prelude AspisV8R19.DuplexFrames

def realEarlyGuard : List Q4 → Bool := PTOP.Satisfier.Payment.earlyGuard
def realTraceGuard : PublicChallenges7 → Bool := PTOP.Satisfier.Payment.traceGuard
def realGuard4 : PublicChallenges7 → Bool := PTOP.Satisfier.Payment.guard4
def realReadyFn : Nat → Fin 16 → Bool := fun _ _ => true

theorem satCall_effects_match_real_guards (t : Nat) :
    PTOP.Satisfier.Payment.earlyGuard = realEarlyGuard ∧
    PTOP.Satisfier.Payment.traceGuard = realTraceGuard ∧
    PTOP.Satisfier.Payment.guard4 = realGuard4 ∧
    (PTOP.Satisfier.Payment.data t).available = realReadyFn t :=
  ⟨rfl, rfl, rfl, rfl⟩

end ManySpend.RrFix
end

#print axioms ManySpend.RrFix.satCall_effects_match_real_guards
