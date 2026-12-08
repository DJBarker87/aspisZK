import R2LAttemptGuardCells
import PathFrame

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Generic native-array failure, preserving its actual Aeneas error. -/
theorem guard_index_invalid {A : Type} {n : Usize} (a : Array A n) (i : Usize)
    (outside : n.val ≤ i.val) : Array.index_usize a i = fail .arrayOutOfBounds := by
  have hl : a.val.length = n.val := a.property
  have hn : a.val[i.val]? = none := by simp only [List.getElem?_eq_none_iff]; omega
  simp only [Array.index_usize, Array.getElem?_Usize_eq, hn]

/-- Exact pivot-search step on every matrix and every pair of indices. It
compares raw words, including noncanonical words; no field equality law is assumed. -/
theorem extra_mask_pivot_body_spec
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (col pivot : Usize) :
    prover.extra_mask_full_rank_loop1_loop0.body matrix col pivot =
      if pivot < 4#usize then
        if col.val < 5 then
          if (matrix[pivot.val]!)[col.val]! = aspis_core.field.M31.ZERO then
            ok (.cont (Usize.wrapping_add pivot 1#usize))
          else ok (.done pivot)
        else fail .arrayOutOfBounds
      else ok (.done pivot) := by
  by_cases hp : pivot < 4#usize
  · simp only [prover.extra_mask_full_rank_loop1_loop0.body, hp, ite_true]
    rw [I2.idx_ok29 matrix pivot hp, bind_ok]
    by_cases hc : col.val < 5
    · simp only [hc, ite_true]
      rw [I2.idx_ok29 matrix[pivot.val]! col hc, bind_ok]
      simp only [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
        bind_tc_eq, bind_ok, lift, decide_eq_true_eq]
    · simp only [hc, ite_false]
      rw [guard_index_invalid matrix[pivot.val]! col (by change 5 ≤ col.val; omega), bind_fail]
  · simp only [prover.extra_mask_full_rank_loop1_loop0.body, hp, ite_false]

/-- Finite raw-word pivot search. Every candidate row is kept in order. -/
def extraMaskPivotModel (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (col : Usize) : Nat → Usize → Result Usize
  | 0, pivot => ok pivot
  | fuel+1, pivot =>
    if pivot < 4#usize then
      if col.val < 5 then
        if (matrix[pivot.val]!)[col.val]! = aspis_core.field.M31.ZERO then
          extraMaskPivotModel matrix col fuel (Usize.wrapping_add pivot 1#usize)
        else ok pivot
      else fail .arrayOutOfBounds
    else ok pivot

theorem extra_mask_pivot_loop_step
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col pivot : Usize) :
    prover.extra_mask_full_rank_loop1_loop0 matrix col pivot = (do
      let flow ← prover.extra_mask_full_rank_loop1_loop0.body matrix col pivot
      match flow with
      | .cont next => prover.extra_mask_full_rank_loop1_loop0 matrix col next
      | .done out => ok out) := by
  unfold prover.extra_mask_full_rank_loop1_loop0
  rw [loop.eq_1]
  apply congrArg (fun f => prover.extra_mask_full_rank_loop1_loop0.body matrix col pivot >>= f)
  funext flow
  cases flow <;> rfl

/-- The budget invariant prevents truncation of any legitimate candidate scan. -/
theorem extra_mask_pivot_loop_fuel (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col : Usize)
    (fuel : Nat) (pivot : Usize) (budget : 4 ≤ pivot.val + fuel) :
    prover.extra_mask_full_rank_loop1_loop0 matrix col pivot = extraMaskPivotModel matrix col fuel pivot := by
  induction fuel generalizing pivot with
  | zero =>
    have stop : ¬pivot < 4#usize := by change ¬pivot.val < 4; omega
    rw [extra_mask_pivot_loop_step]
    simp only [extra_mask_pivot_body_spec, extraMaskPivotModel, stop, ite_false, bind_ok]
  | succ fuel ih =>
    rw [extra_mask_pivot_loop_step]
    by_cases hp : pivot < 4#usize
    · by_cases hc : col.val < 5
      · by_cases hz : (matrix[pivot.val]!)[col.val]! = aspis_core.field.M31.ZERO
        · have next : (Usize.wrapping_add pivot 1#usize).val = pivot.val + 1 := by
            simpa only [show (1#usize).val = 1 from rfl] using
              I2.wrap_add_small platform pivot 1#usize (by change pivot.val+1 < 65536; change pivot.val < 4 at hp; omega)
          have budget1 : 4 ≤ (Usize.wrapping_add pivot 1#usize).val + fuel := by rw [next]; omega
          simp only [extra_mask_pivot_body_spec, extraMaskPivotModel, hp, hc, hz, ite_true, bind_ok]
          exact ih _ budget1
        · simp only [extra_mask_pivot_body_spec, extraMaskPivotModel, hp, hc, hz,
            ite_true, ite_false, bind_ok]
      · simp only [extra_mask_pivot_body_spec, extraMaskPivotModel, hp, hc, ite_true, ite_false, bind_fail]
    · simp only [extra_mask_pivot_body_spec, extraMaskPivotModel, hp, ite_false, bind_ok]

/-- Full source result for every column and initial pivot, including malformed
indices, raw-word zero comparisons and a start beyond the last row. -/
theorem extra_mask_pivot_loop_spec (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col pivot : Usize) :
    prover.extra_mask_full_rank_loop1_loop0 matrix col pivot =
      extraMaskPivotModel matrix col (4-pivot.val) pivot := by
  exact extra_mask_pivot_loop_fuel platform matrix col (4-pivot.val) pivot (by omega)

#print axioms extra_mask_pivot_loop_step
#print axioms extra_mask_pivot_loop_fuel
#print axioms extra_mask_pivot_loop_spec
#print axioms guard_index_invalid
#print axioms extra_mask_pivot_body_spec
end PTOP.R2L
end
