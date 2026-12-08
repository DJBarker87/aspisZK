import R2LMaterialRange

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Finite operational specification of ordered rejection. Each rejected word
and updated expander is retained; exhaustion consumes exactly the given fuel.
The use of the emitted next_word is deliberate and attached by its step theorem. -/
def rejectM31 {H : Type} (dg : aspis_core.digest.Digest32 H) : Nat →
    Profile21SourceExpander H → Result
      ((core.result.Result aspis_core.field.M31 aspis_prover.state_only_hiding.StateOnlyMaskBuildError) ×
        Profile21SourceExpander H)
  | 0, self => ok (.Err .MaskSampleExhausted, self)
  | n+1, self => do
    let (word, next) ← Profile21SourceExpander.next_word dg self
    let candidate := word &&& 2147483647#u32
    if candidate < aspis_core.field.P then ok (.Ok candidate, next)
    else rejectM31 dg n next

/-- The exact emitted rejection body, classified before invoking its loop.
This equation retains next_word's errors, divergence and visible effects. -/
theorem rejection_body {H : Type} (dg : aspis_core.digest.Digest32 H)
    (it : core.ops.range.Range I32) (self : Profile21SourceExpander H)
    (hlo : 0 ≤ it.start.val) (hhi : it.start.val ≤ 16) (hend : it.end = 16#i32) :
    Profile21SourceExpander.m31_loop.body dg it self =
      if h : it.start.val < 16 then (do
        let (word, next) ← Profile21SourceExpander.next_word dg self
        let candidate := word &&& 2147483647#u32
        if candidate < aspis_core.field.P then ok (ControlFlow.done (core.result.Result.Ok candidate, next))
        else ok (ControlFlow.cont ((⟨IScalar.ofIntCore (it.start.val + 1)
          (by change -2147483648 ≤ _ ∧ _ < 2147483648; omega), 16#i32⟩ : core.ops.range.Range I32), next)))
      else ok (ControlFlow.done (.Err .MaskSampleExhausted, self)) := by
  unfold Profile21SourceExpander.m31_loop.body
  rw [range16_next it hlo hhi hend]
  split <;> simp only [bind_ok, lift] <;> rfl

#print axioms rejection_body
end PTOP.R2L.Material
end
