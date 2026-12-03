import R2LEffectsWrappers

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_entropy PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 600000
attribute [local instance] Classical.propDecidable

/-- Unroll exactly one emitted loop step; the callback body stays opaque. -/
theorem sampler_loop_unroll {T : Type} (inst : EntropySource T)
    (iter : core.ops.range.Range Usize) (nonce : Array U8 32#usize) (state : T) :
    StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop inst iter nonce state = (do
      let step ← StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop.body inst nonce iter state
      match step with
      | .done result => ok result
      | .cont next => StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop inst next.1 nonce next.2) := by
  unfold StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy_loop
  rw [loop]
  simp only [Aeneas.Std.uncurry, bind_tc_eq]
  congr 1
  all_goals
    funext step
    cases step <;> rfl

#print axioms sampler_loop_unroll
end PTOP.R2L
end
