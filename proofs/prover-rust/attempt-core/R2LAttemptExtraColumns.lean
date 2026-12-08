import R2LAttemptExtraSwapReadback

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-- Literal four component writes, in source give-back order. -/
def extraColumnCell (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (x : aspis_core.field.QM31) (col : Usize) :=
  let m0 := matrix.set 0#usize ((matrix[0]!).set col x.c0.a)
  let m1 := m0.set 1#usize ((m0[1]!).set col x.c0.b)
  let m2 := m1.set 2#usize ((m1[2]!).set col x.c1.a)
  m2.set 3#usize ((m2[3]!).set col x.c1.b)

/-- Every input, including stopped starting columns; typed bounds rule out
array failure in each entered body. Raw components are preserved verbatim. -/
theorem extra_mask_columns_body_spec
    (columns : Array aspis_core.field.QM31 5#usize)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col : Usize) :
    prover.extra_mask_full_rank_loop0.body columns matrix col =
      if col < 5#usize then
        ok (.cont (extraColumnCell matrix columns[col.val]! col, Usize.wrapping_add col 1#usize))
      else ok (.done matrix) := by
  by_cases hc : col < 5#usize
  · have hci : col.val < 5 := hc
    simp only [prover.extra_mask_full_rank_loop0.body, hc, ite_true]
    rw [I2.idx_ok29 columns col hci, bind_ok]
    rw [guard_index_mut_ok matrix 0#usize (by decide), bind_ok]
    simp only [uncurry_apply_pair]
    rw [guard_update_ok (n := 5#usize) _ col _ hci, bind_ok]
    rw [guard_index_mut_ok (n := 4#usize) _ 1#usize (by decide), bind_ok]
    simp only [uncurry_apply_pair]
    rw [guard_update_ok (n := 5#usize) _ col _ hci, bind_ok]
    rw [guard_index_mut_ok (n := 4#usize) _ 2#usize (by decide), bind_ok]
    simp only [uncurry_apply_pair]
    rw [guard_update_ok (n := 5#usize) _ col _ hci, bind_ok]
    rw [guard_index_mut_ok (n := 4#usize) _ 3#usize (by decide), bind_ok]
    simp only [uncurry_apply_pair]
    rw [guard_update_ok (n := 5#usize) _ col _ hci, bind_ok]
    simp only [lift, bind_ok, extraColumnCell,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl]
  · simp only [prover.extra_mask_full_rank_loop0.body, hc, ite_false]

/-- Bounded model of the component writer, without concrete matrix evaluation. -/
def extraColumnsModel (columns : Array aspis_core.field.QM31 5#usize) :
    Nat → Array (Array aspis_core.field.M31 5#usize) 4#usize → Usize →
      Array (Array aspis_core.field.M31 5#usize) 4#usize
  | 0, matrix, _ => matrix
  | fuel+1, matrix, col =>
    if col < 5#usize then
      extraColumnsModel columns fuel (extraColumnCell matrix columns[col.val]! col)
        (Usize.wrapping_add col 1#usize)
    else matrix

theorem extra_mask_columns_loop_step
    (columns : Array aspis_core.field.QM31 5#usize)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col : Usize) :
    prover.extra_mask_full_rank_loop0 columns matrix col = (do
      let flow ← prover.extra_mask_full_rank_loop0.body columns matrix col
      match flow with
      | .cont next => prover.extra_mask_full_rank_loop0 columns next.1 next.2
      | .done out => ok out) := by
  unfold prover.extra_mask_full_rank_loop0
  rw [loop.eq_1]
  apply congrArg (fun g => prover.extra_mask_full_rank_loop0.body columns matrix col >>= g)
  funext flow
  cases flow with
  | cont next => cases next; rfl
  | done out => rfl

theorem extra_mask_columns_loop_fuel (platform : I1.PlatformWord64)
    (columns : Array aspis_core.field.QM31 5#usize) (fuel : Nat)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col : Usize)
    (budget : 5 ≤ col.val+fuel) :
    prover.extra_mask_full_rank_loop0 columns matrix col = ok (extraColumnsModel columns fuel matrix col) := by
  induction fuel generalizing matrix col with
  | zero =>
    have stop : ¬col < 5#usize := by change ¬col.val < 5; omega
    rw [extra_mask_columns_loop_step]
    simp only [extra_mask_columns_body_spec, stop, ite_false, bind_ok, extraColumnsModel]
  | succ fuel ih =>
    rw [extra_mask_columns_loop_step]
    by_cases hc : col < 5#usize
    · have next : (Usize.wrapping_add col 1#usize).val = col.val+1 := by
        simpa only [show (1#usize).val = 1 from rfl] using
          I2.wrap_add_small platform col 1#usize
            (by change col.val+1 < 65536; change col.val < 5 at hc; omega)
      simp only [extra_mask_columns_body_spec, extraColumnsModel, hc, ite_true, bind_ok]
      exact ih _ _ (by rw [next]; omega)
    · simp only [extra_mask_columns_body_spec, extraColumnsModel, hc, ite_false, bind_ok]

/-- Complete result equation for the emitted matrix construction loop. -/
theorem extra_mask_columns_loop_spec (platform : I1.PlatformWord64)
    (columns : Array aspis_core.field.QM31 5#usize)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (col : Usize) :
    prover.extra_mask_full_rank_loop0 columns matrix col =
      ok (extraColumnsModel columns (5-col.val) matrix col) := by
  exact extra_mask_columns_loop_fuel platform columns _ matrix col (by omega)

#print axioms extra_mask_columns_body_spec
#print axioms extra_mask_columns_loop_step
#print axioms extra_mask_columns_loop_fuel
#print axioms extra_mask_columns_loop_spec
end PTOP.R2L
end
