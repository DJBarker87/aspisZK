import R2LAttemptCIndexed
import R2LAttemptGuardCells

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
abbrev InterpolationColumn := Array aspis_core.field.M31 22#usize

def interpolationScaleAction (x : aspis_core.field.M31) (v : InterpolationColumn) (k : Usize) :
    Result InterpolationColumn := do
  let value ← aspis_core.field.M31.mul v[k.val]! x
  ok (v.set k value)

theorem guard4_interpolation_scale_body_spec (x : aspis_core.field.M31)
    (v : InterpolationColumn) (k : Usize) :
    prover.guard4.interpolation_scale_loop.body x v k =
      indexedStep 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationScaleAction x) v k := by
  by_cases entered : k < 22#usize
  · simp only [prover.guard4.interpolation_scale_loop.body, indexedStep,
      interpolationScaleAction, entered, show k.val < 22 from entered, ite_true]
    rw [I2.idx_ok29 v k entered, bind_ok]
    simp only [Std.bind_assoc, bind_ok]
    apply congrArg (fun f => aspis_core.field.M31.mul v[k.val]! x >>= f)
    funext value
    rw [guard_update_ok v k value entered, bind_ok]
    simp only [lift, bind_ok]
  · simp only [prover.guard4.interpolation_scale_loop.body, indexedStep,
      entered, show ¬k.val < 22 from entered, ite_false]

theorem guard4_interpolation_scale_loop_spec (platform : I1.PlatformWord64)
    (v : InterpolationColumn) (x : aspis_core.field.M31) (k : Usize) :
    prover.guard4.interpolation_scale_loop v x k =
      indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationScaleAction x) (22-k.val) v k := by
  unfold prover.guard4.interpolation_scale_loop
  simp only [guard4_interpolation_scale_body_spec]
  exact indexed_loop_spec 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (interpolationScaleAction x) (indexed_usize_progress platform 22 (by decide)) v k

theorem guard4_interpolation_scale_spec (platform : I1.PlatformWord64)
    (v : InterpolationColumn) (x : aspis_core.field.M31) (start : Usize) :
    prover.guard4.interpolation_scale v x start =
      indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationScaleAction x) (22-start.val) v start := by
  exact guard4_interpolation_scale_loop_spec platform v x start

/-- Every raw product and subtraction is retained; no total field inverse is used. -/
def interpolationReduceAction (b : InterpolationColumn) (x : aspis_core.field.M31)
    (v : InterpolationColumn) (k : Usize) : Result InterpolationColumn := do
  let product ← aspis_core.field.M31.mul x b[k.val]!
  let value ← aspis_core.field.M31.sub v[k.val]! product
  ok (v.set k value)

theorem guard4_interpolation_reduce_body_spec (b : InterpolationColumn) (x : aspis_core.field.M31)
    (v : InterpolationColumn) (k : Usize) :
    prover.guard4.interpolation_reduce_loop.body b x v k =
      indexedStep 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationReduceAction b x) v k := by
  by_cases entered : k < 22#usize
  · simp only [prover.guard4.interpolation_reduce_loop.body, indexedStep,
      interpolationReduceAction, entered, show k.val < 22 from entered, ite_true]
    rw [I2.idx_ok29 v k entered, bind_ok, I2.idx_ok29 b k entered, bind_ok]
    simp only [Std.bind_assoc, bind_ok]
    apply congrArg (fun f => aspis_core.field.M31.mul x b[k.val]! >>= f)
    funext product
    apply congrArg (fun f => aspis_core.field.M31.sub v[k.val]! product >>= f)
    funext value
    rw [guard_update_ok v k value entered, bind_ok]
    simp only [lift, bind_ok]
  · simp only [prover.guard4.interpolation_reduce_loop.body, indexedStep,
      entered, show ¬k.val < 22 from entered, ite_false]

theorem guard4_interpolation_reduce_loop_spec (platform : I1.PlatformWord64)
    (v b : InterpolationColumn) (x : aspis_core.field.M31) (k : Usize) :
    prover.guard4.interpolation_reduce_loop v b x k =
      indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationReduceAction b x) (22-k.val) v k := by
  unfold prover.guard4.interpolation_reduce_loop
  simp only [guard4_interpolation_reduce_body_spec]
  exact indexed_loop_spec 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (interpolationReduceAction b x) (indexed_usize_progress platform 22 (by decide)) v k

theorem guard4_interpolation_reduce_spec (platform : I1.PlatformWord64)
    (v b : InterpolationColumn) (x : aspis_core.field.M31) (start : Usize) :
    prover.guard4.interpolation_reduce v b x start =
      indexedModel 22 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (interpolationReduceAction b x) (22-start.val) v start := by
  exact guard4_interpolation_reduce_loop_spec platform v b x start

#print axioms guard4_interpolation_scale_body_spec
#print axioms guard4_interpolation_scale_loop_spec
#print axioms guard4_interpolation_scale_spec
#print axioms guard4_interpolation_reduce_body_spec
#print axioms guard4_interpolation_reduce_loop_spec
#print axioms guard4_interpolation_reduce_spec
end PTOP.R2L.C
end
