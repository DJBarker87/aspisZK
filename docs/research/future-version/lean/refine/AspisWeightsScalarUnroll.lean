import AspisSmallDotRefine
import AspisWideArithmeticRefine

/-! Exact four-step source behaviour of scalar_factor, including noncanonical
inputs and any arithmetic failure. No source field arithmetic is unfolded. -/
set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Four typed entries always have this shape, on the whole emitted domain. -/
theorem weights_array_four {α : Type} (v : Array α 4#usize) :
    ∃ a b c d, v = Array.make 4#usize [a,b,c,d] := by
  have hn : v.val.length = 4 := v.property
  generalize hl : v.val = l at hn
  cases l with
  | nil => simp at hn
  | cons a l =>
    cases l with
    | nil => simp at hn
    | cons b l =>
      cases l with
      | nil => simp at hn
      | cons c l =>
        cases l with
        | nil => simp at hn
        | cons d l =>
          cases l with
          | nil =>
            refine ⟨a,b,c,d,?_⟩
            apply (Array.eq_iff _ _).mpr
            simpa using hl
          | cons x l => simp at hn

/-- Whole-domain sequential semantics; an arithmetic abort stays an abort.
The permutation is exactly [0,3,2,1] and the accumulator begins at ZERO. -/
theorem weights_scalar_factor_unroll
    (f0 f1 f2 f3 : aspis_core.field.QM31)
    (p0 p1 p2 p3 : aspis_core.field.wide_exact.WideExact) :
    aspis_r1_cost_probe.weights.Weights.scalar_factor
      (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) =
    (do
      let q0 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p0 f0
      let v0 ← aspis_core.field.wide_exact.WideExact.add
        aspis_core.field.wide_exact.WideExact.ZERO q0
      let q1 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p3 f1
      let v1 ← aspis_core.field.wide_exact.WideExact.add v0 q1
      let q2 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p2 f2
      let v2 ← aspis_core.field.wide_exact.WideExact.add v1 q2
      let q3 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p1 f3
      let v3 ← aspis_core.field.wide_exact.WideExact.add v2 q3
      aspis_core.field.wide_exact.WideExact.mul_m31 v3
        aspis_r1_cost_probe.weights.QUARTER) := by
  have inc0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have inc1 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have inc2 : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have inc3 : Usize.wrapping_add 3#usize 1#usize = 4#usize := by
    apply UScalar.val_eq_imp
    exact usize_small_add_one _ (by decide)
  have body0 (v : aspis_core.field.wide_exact.WideExact) :
      aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) v 0#usize =
      (do
        let q ← aspis_core.field.wide_exact.WideExact.mul_qm31 p0 f0
        let w ← aspis_core.field.wide_exact.WideExact.add v q
        Result.ok (ControlFlow.cont (β := aspis_core.field.wide_exact.WideExact) (w,1#usize))) := by
    simp [aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body,
      aspis_r1_cost_probe.weights.PERM, Array.index_usize, inc0, bind_lift]
  have body1 (v : aspis_core.field.wide_exact.WideExact) :
      aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) v 1#usize =
      (do
        let q ← aspis_core.field.wide_exact.WideExact.mul_qm31 p3 f1
        let w ← aspis_core.field.wide_exact.WideExact.add v q
        Result.ok (ControlFlow.cont (β := aspis_core.field.wide_exact.WideExact) (w,2#usize))) := by
    simp [aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body,
      aspis_r1_cost_probe.weights.PERM, Array.index_usize, inc1, bind_lift]
  have body2 (v : aspis_core.field.wide_exact.WideExact) :
      aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) v 2#usize =
      (do
        let q ← aspis_core.field.wide_exact.WideExact.mul_qm31 p2 f2
        let w ← aspis_core.field.wide_exact.WideExact.add v q
        Result.ok (ControlFlow.cont (β := aspis_core.field.wide_exact.WideExact) (w,3#usize))) := by
    simp [aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body,
      aspis_r1_cost_probe.weights.PERM, Array.index_usize, inc2, bind_lift]
  have body3 (v : aspis_core.field.wide_exact.WideExact) :
      aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) v 3#usize =
      (do
        let q ← aspis_core.field.wide_exact.WideExact.mul_qm31 p1 f3
        let w ← aspis_core.field.wide_exact.WideExact.add v q
        Result.ok (ControlFlow.cont (β := aspis_core.field.wide_exact.WideExact) (w,4#usize))) := by
    simp [aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body,
      aspis_r1_cost_probe.weights.PERM, Array.index_usize, inc3, bind_lift]
  have body4 (v : aspis_core.field.wide_exact.WideExact) :
      aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) v 4#usize =
      Result.ok (ControlFlow.done v) := by
    simp [aspis_r1_cost_probe.weights.Weights.scalar_factor_loop.body]
  have done4 (v : aspis_core.field.wide_exact.WideExact) :
      aspis_r1_cost_probe.weights.Weights.scalar_factor_loop
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) v 4#usize =
      Result.ok v := by
    unfold aspis_r1_cost_probe.weights.Weights.scalar_factor_loop
    rw [loop]
    simp only [body4, bind_ok, Std.bind_assoc]
  have done3 (v : aspis_core.field.wide_exact.WideExact) :
      aspis_r1_cost_probe.weights.Weights.scalar_factor_loop
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) v 3#usize =
      (do
        let q3 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p1 f3
        let v3 ← aspis_core.field.wide_exact.WideExact.add v q3
        Result.ok v3) := by
    unfold aspis_r1_cost_probe.weights.Weights.scalar_factor_loop at done4 ⊢
    rw [loop]
    simp only [body3, bind_ok, Std.bind_assoc, done4]
  have done2 (v : aspis_core.field.wide_exact.WideExact) :
      aspis_r1_cost_probe.weights.Weights.scalar_factor_loop
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) v 2#usize =
      (do
        let q2 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p2 f2
        let v2 ← aspis_core.field.wide_exact.WideExact.add v q2
        let q3 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p1 f3
        let v3 ← aspis_core.field.wide_exact.WideExact.add v2 q3
        Result.ok v3) := by
    unfold aspis_r1_cost_probe.weights.Weights.scalar_factor_loop at done3 ⊢
    rw [loop]
    simp only [body2, bind_ok, Std.bind_assoc, done3]
  have done1 (v : aspis_core.field.wide_exact.WideExact) :
      aspis_r1_cost_probe.weights.Weights.scalar_factor_loop
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) v 1#usize =
      (do
        let q1 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p3 f1
        let v1 ← aspis_core.field.wide_exact.WideExact.add v q1
        let q2 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p2 f2
        let v2 ← aspis_core.field.wide_exact.WideExact.add v1 q2
        let q3 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p1 f3
        let v3 ← aspis_core.field.wide_exact.WideExact.add v2 q3
        Result.ok v3) := by
    unfold aspis_r1_cost_probe.weights.Weights.scalar_factor_loop at done2 ⊢
    rw [loop]
    simp only [body1, bind_ok, Std.bind_assoc, done2]
  have done0 (v : aspis_core.field.wide_exact.WideExact) :
      aspis_r1_cost_probe.weights.Weights.scalar_factor_loop
        (Array.make 4#usize [f0,f1,f2,f3]) (Array.make 4#usize [p0,p1,p2,p3]) v 0#usize =
      (do
        let q0 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p0 f0
        let v0 ← aspis_core.field.wide_exact.WideExact.add v q0
        let q1 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p3 f1
        let v1 ← aspis_core.field.wide_exact.WideExact.add v0 q1
        let q2 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p2 f2
        let v2 ← aspis_core.field.wide_exact.WideExact.add v1 q2
        let q3 ← aspis_core.field.wide_exact.WideExact.mul_qm31 p1 f3
        let v3 ← aspis_core.field.wide_exact.WideExact.add v2 q3
        Result.ok v3) := by
    unfold aspis_r1_cost_probe.weights.Weights.scalar_factor_loop at done1 ⊢
    rw [loop]
    simp only [body0, bind_ok, Std.bind_assoc, done1]
  simp only [aspis_r1_cost_probe.weights.Weights.scalar_factor]
  rw [done0]
  simp only [bind_ok, Std.bind_assoc]

#print axioms weights_array_four
#print axioms weights_scalar_factor_unroll
end AspisRefine
