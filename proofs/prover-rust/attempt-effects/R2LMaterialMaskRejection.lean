import R2LMaterialMaskWord

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
open aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Finite rejection semantics for the material expander. Rejected words and
all first failures retain their exact source state and effect order. -/
def rejectMaskM31 {H : Type} (dg : aspis_core.digest.Digest32 H) : Nat →
    SeedExpander H → Result ((core.result.Result aspis_core.field.M31 StateOnlyMaskBuildError) ×
      SeedExpander H)
  | 0, self => ok (.Err .MaskSampleExhausted, self)
  | n+1, self => do
    let (word, next) ← SeedExpander.next_word dg self
    let candidate := word &&& 2147483647#u32
    if candidate < aspis_core.field.P then ok (.Ok candidate, next)
    else rejectMaskM31 dg n next

/-- Aeneas step equation for a live cursor. The iterator equation is supplied
by PVQM31.usize_range_next_lt, without a platform-width or allocation premise. -/
theorem mask_rejection_body_some {H : Type} (dg : aspis_core.digest.Digest32 H)
    (it it' : core.ops.range.Range Usize) (self : SeedExpander H)
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some it.start, it')) :
    SeedExpander.m31_loop.body dg it self = (do
      let (word, next) ← SeedExpander.next_word dg self
      let candidate := word &&& 2147483647#u32
      if candidate < aspis_core.field.P then
        ok (ControlFlow.done (core.result.Result.Ok candidate, next))
      else ok (ControlFlow.cont (it', next))) := by
  unfold SeedExpander.m31_loop.body
  rw [hn]
  simp only [bind_ok, lift, uncurry_apply_pair]

/-- Exhaustion performs no further word read. The range supplier proves hn
whenever end.val <= start.val, so these two step equations cover every cursor. -/
theorem mask_rejection_body_none {H : Type} (dg : aspis_core.digest.Digest32 H)
    (it : core.ops.range.Range Usize) (self : SeedExpander H)
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it)) :
    SeedExpander.m31_loop.body dg it self =
      ok (ControlFlow.done (core.result.Result.Err StateOnlyMaskBuildError.MaskSampleExhausted, self)) := by
  unfold SeedExpander.m31_loop.body
  rw [hn]
  simp only [bind_ok, uncurry_apply_pair]

#print axioms mask_rejection_body_some
#print axioms mask_rejection_body_none
end PTOP.R2L.Material
end
