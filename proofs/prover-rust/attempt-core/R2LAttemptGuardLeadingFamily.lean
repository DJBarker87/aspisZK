import R2LAttemptExtraLinearRank

noncomputable section
namespace PTOP.R2L
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Sparse triangular core. The size and the selected pivot positions remain
symbolic; no finite matrix or field recurrence is evaluated. -/
theorem guard_leading_family_independent {K I : Type} [Field K] [Fintype I]
    [DecidableEq I] {n : Nat} (position : I → Fin n) (injective : Function.Injective position)
    (rows : I → Fin n → K)
    (leadingZero : ∀ i q, q.val < (position i).val → rows i q = 0)
    (leadingOne : ∀ i, rows i (position i) = 1) : LinearIndependent K rows := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have allZero : ∀ p : Nat, ∀ i : I, (position i).val = p → g i = 0 := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro i hi
      have single : (∑ j : I, g j * rows j (position i)) = g i := by
        rw [Finset.sum_eq_single i]
        · rw [leadingOne, mul_one]
        · intro j _ different
          by_cases lower : (position j).val < p
          · rw [ih (position j).val lower j rfl, zero_mul]
          · have distinct : (position j).val ≠ (position i).val := by
              intro eq
              exact different (injective (Fin.ext eq))
            have upper : (position i).val < (position j).val := by omega
            rw [leadingZero j (position i) upper, mul_zero]
        · intro absent
          exact False.elim (absent (Finset.mem_univ i))
      have coord := congrFun hg (position i)
      have equation : (∑ j : I, g j * rows j (position i)) = 0 := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using coord
      exact single.symm.trans equation
  intro i
  exact allZero (position i).val i rfl

#print axioms guard_leading_family_independent
end PTOP.R2L
end
