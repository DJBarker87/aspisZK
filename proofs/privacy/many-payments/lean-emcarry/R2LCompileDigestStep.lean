import CompilerRowCarryBits30
import I3SliceArrayLength

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false

/-- A single exact emitted step, valid at every limb index and both flag
values. The false flag still advances the counter and performs no array read. -/
theorem digest_step_spec (digest : Array aspis_core.field.M31 8#usize)
    (valid : Bool) (limb : Usize) :
    forest_digest_canonical_loop.body digest valid limb =
      if limb.val < 8 then
        ok (ControlFlow.cont
          (valid && decide (digest[limb.val]! < aspis_core.field.P),
           Usize.wrapping_add limb 1#usize))
      else ok (ControlFlow.done valid) := by
  unfold forest_digest_canonical_loop.body
  simp only [lift, bind_ok, I3.slice_array_length]
  by_cases hk : limb.val < 8
  · have hs : limb < 8#usize := hk
    simp only [hs, hk, ↓reduceIte]
    cases valid
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Bool.false_and]
    · rw [I2.idx_ok29 digest limb hk]
      simp only [↓reduceIte, bind_ok, Bool.true_and]
  · have hs : ¬ limb < 8#usize := hk
    simp only [hs, hk, ↓reduceIte]

#print axioms digest_step_spec
end PTOP.R2L.Compile
