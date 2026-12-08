import R2LAttemptExtraCells

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Generic successful update, with its bound discharged at each source site. -/
theorem guard_update_ok {A : Type} [Inhabited A] {n : Usize} (a : Array A n) (i : Usize)
    (x : A) (hi : i.val < n.val) : Array.update a i x = ok (a.set i x) := by
  obtain ⟨out, hout⟩ := I2.upd_ex29 a i x hi
  exact hout.trans (congrArg Result.ok (I2.update_return_eq_set _ _ _ _ hout))

/-- Read and give-back pair of the native mutable index, with no hidden row. -/
theorem guard_index_mut_ok {A : Type} [Inhabited A] {n : Usize}
    (a : Array A n) (i : Usize) (hi : i.val < n.val) :
    Array.index_mut_usize a i = ok (a[i.val]!, a.set i) := by
  simp only [Array.index_mut_usize, I2.idx_ok29 a i hi, bind_tc_eq, bind_ok]

/-- Literal ordered pair of writes. The second row is read AFTER the first
write, exactly as the emitted mutable-array give-back requires, including aliasing. -/
def extraSwapCell (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank pivot j : Usize) : Array (Array aspis_core.field.M31 5#usize) 4#usize :=
  let a := matrix[rank.val]!
  let b := matrix[pivot.val]!
  let mid := matrix.set rank (a.set j b[j.val]!)
  mid.set pivot ((mid[pivot.val]!).set j a[j.val]!)

/-- Every swap step, including both invalid row indices and a stopped start. -/
theorem extra_mask_swap_body_spec (rank pivot : Usize)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) (j : Usize) :
    prover.extra_mask_swap_rows_loop.body rank pivot matrix j =
      if j < 5#usize then
        if rank.val < 4 then
          if pivot.val < 4 then
            ok (.cont (extraSwapCell matrix rank pivot j, Usize.wrapping_add j 1#usize))
          else fail .arrayOutOfBounds
        else fail .arrayOutOfBounds
      else ok (.done matrix) := by
  by_cases hj : j < 5#usize
  · have hji : j.val < 5 := hj
    simp only [prover.extra_mask_swap_rows_loop.body, hj, ite_true]
    by_cases hr : rank.val < 4
    · rw [I2.idx_ok29 matrix rank hr, bind_ok, I2.idx_ok29 matrix[rank.val]! j hji, bind_ok]
      simp only [hr, ite_true]
      by_cases hp : pivot.val < 4
      · simp only [hp, ite_true]
        rw [I2.idx_ok29 matrix pivot hp, bind_ok, I2.idx_ok29 matrix[pivot.val]! j hji, bind_ok]
        rw [guard_index_mut_ok matrix rank hr, bind_ok]
        simp only [uncurry_apply_pair]
        rw [guard_update_ok (n := 5#usize) _ j _ hji, bind_ok]
        rw [guard_index_mut_ok (n := 4#usize) _ pivot hp, bind_ok]
        simp only [uncurry_apply_pair]
        rw [guard_update_ok (n := 5#usize) _ j _ hji, bind_ok]
        simp only [lift, bind_ok, extraSwapCell]
      · simp only [hp, ite_false]
        rw [guard_index_invalid matrix pivot (by change 4 ≤ pivot.val; omega), bind_fail]
    · simp only [hr, ite_false]
      rw [guard_index_invalid matrix rank (by change 4 ≤ rank.val; omega), bind_fail]
  · simp only [prover.extra_mask_swap_rows_loop.body, hj, ite_false]

#print axioms guard_index_mut_ok
#print axioms guard_update_ok
#print axioms extra_mask_swap_body_spec
end PTOP.R2L
end
