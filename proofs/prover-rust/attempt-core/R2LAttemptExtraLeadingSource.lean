import R2LAttemptExtraLeading

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Source readback needed by the pure independence extension. The conclusion
is about any witnesses of the exact operations; determinism attaches the leaf
suppliers, and no alternative implementation replaces a source function. -/
theorem extra_pivot_arm_leading_readback (platform : I1.PlatformWord64)
    (matrix swapped : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank pivot col : Usize) (inverse : aspis_core.field.M31)
    (normalized : Array aspis_core.field.M31 5#usize)
    (out : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (hr : rank.val < 4) (hp : pivot.val < 4) (hc : col.val < 5)
    (ordered : rank.val ≤ pivot.val) (cm : extraMatrixCanonical matrix)
    (zeros : extraTrailingZero matrix rank.val col.val)
    (nonzero : (matrix[pivot.val]!)[col.val]! ≠ aspis_core.field.M31.ZERO)
    (hswap : prover.extra_mask_swap_rows matrix rank pivot = ok swapped)
    (hinv : prover.extra_mask_pivot_inverse swapped[rank.val]! col = ok inverse)
    (hnorm : prover.extra_mask_normalize_row swapped[rank.val]! inverse col = ok normalized)
    (helim : prover.extra_mask_full_rank_loop1_loop1 (swapped.set rank normalized) col normalized
      (Usize.wrapping_add rank 1#usize) = ok out) :
    (∀ r k : Nat, r < rank.val → k < 5 → absM31 (out[r]!)[k]! = absM31 (matrix[r]!)[k]!) ∧
    (∀ k : Nat, k < col.val → absM31 (out[rank.val]!)[k]! = 0) ∧
    absM31 (out[rank.val]!)[col.val]! = 1 := by
  obtain ⟨s, hs, cs, zs, ns, spanS⟩ := extra_mask_swap_rank_invariant platform matrix rank pivot col
    hr hp hc ordered cm zeros nonzero
  have seq : s = swapped := Result.ok_injective (hs.symm.trans hswap)
  subst s
  obtain ⟨iv, norm, hi, hn, ci, pivotOne, post⟩ := extra_mask_normalize_elementary platform
    swapped[rank.val]! col hc (cs _ · hr) ns (fun k hk => zs rank.val k (le_refl _) hr hk)
  have ieq : iv = inverse := Result.ok_injective (hi.symm.trans hinv)
  subst iv
  have neq : norm = normalized := Result.ok_injective (hn.symm.trans hnorm)
  subst norm
  have cn := extra_matrix_canonical_set swapped rank hr normalized cs (fun k hk => (post k hk).1)
  have next : (Usize.wrapping_add rank 1#usize).val = rank.val+1 := by
    simpa only [show (1#usize).val = 1 from rfl] using
      I2.wrap_add_small platform rank 1#usize (by change rank.val+1 < 65536; omega)
  obtain ⟨o, ho, co, earlier, zo⟩ := extra_mask_matrix_loop_zero_prefix platform
    (swapped.set rank normalized) col (Usize.wrapping_add rank 1#usize) hc (by rw [next]; omega)
    normalized cn (fun k hk => (post k hk).1) pivotOne (by
      intro r k lower hri hk
      rw [guard_set_read swapped rank r normalized hr, if_neg (by rw [next] at lower; omega)]
      exact zs r k (by rw [next] at lower; omega) hri hk)
  have oeq : o = out := Result.ok_injective (ho.symm.trans helim)
  subst o
  obtain ⟨s, hs, swapRead⟩ := extra_mask_swap_rows_readback platform matrix rank pivot hr hp
  have seq : s = swapped := Result.ok_injective (hs.symm.trans hswap)
  subst s
  have pivotRead : ∀ k : Nat, k < 5 → absM31 (out[rank.val]!)[k]! = absM31 normalized[k]! := by
    intro k hk
    rw [earlier rank.val k (by rw [next]; omega) hk,
      guard_set_read swapped rank rank.val normalized hr, if_pos rfl]
  refine ⟨?_, ?_, ?_⟩
  · intro r k hri hk
    rw [earlier r k (by rw [next]; omega) hk,
      guard_set_read swapped rank r normalized hr, if_neg (by omega), swapRead r k hk,
      if_neg (by omega), if_neg (by omega)]
  · intro k hk
    rw [pivotRead k (by omega), (post k (by omega)).2,
      zs rank.val k (le_refl _) hr hk, zero_mul]
  · rw [pivotRead col.val hc, pivotOne, absM31_one]

/-- Leading-row independence is preserved by the successful source pivot arm. -/
theorem extra_pivot_arm_leading_independent (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank pivot col : Usize) (hr : rank.val < 4) (hp : pivot.val < 4)
    (hc : col.val < 5) (ordered : rank.val ≤ pivot.val)
    (cm : extraMatrixCanonical matrix) (zeros : extraTrailingZero matrix rank.val col.val)
    (nonzero : (matrix[pivot.val]!)[col.val]! ≠ aspis_core.field.M31.ZERO)
    (independent : extraLeadingIndependent matrix rank.val col.val) :
    ∃ swapped inverse normalized out,
      prover.extra_mask_swap_rows matrix rank pivot = ok swapped ∧
      prover.extra_mask_pivot_inverse swapped[rank.val]! col = ok inverse ∧
      prover.extra_mask_normalize_row swapped[rank.val]! inverse col = ok normalized ∧
      prover.extra_mask_full_rank_loop1_loop1 (swapped.set rank normalized) col normalized
        (Usize.wrapping_add rank 1#usize) = ok out ∧
      extraMatrixCanonical out ∧ extraTrailingZero out (rank.val+1) (col.val+1) ∧
      extraMatrixSpan out = extraMatrixSpan matrix ∧
      extraLeadingIndependent out (rank.val+1) (col.val+1) := by
  obtain ⟨swapped, inverse, normalized, out, hs, hi, hn, he, co, zo, span⟩ :=
    extra_mask_pivot_arm_invariant platform matrix rank pivot col hr hp hc ordered cm zeros nonzero
  obtain ⟨earlier, newZero, newOne⟩ := extra_pivot_arm_leading_readback platform matrix swapped
    rank pivot col inverse normalized out hr hp hc ordered cm zeros nonzero hs hi hn he
  refine ⟨swapped, inverse, normalized, out, hs, hi, hn, he, co, zo, span, ?_⟩
  exact extra_leading_independent_extend (extraLeadingRows matrix) (extraLeadingRows out)
    rank.val col.val hr independent
    (fun r hri k hk => earlier r.val k hri (by omega)) newZero newOne

#print axioms extra_pivot_arm_leading_readback
#print axioms extra_pivot_arm_leading_independent
end PTOP.R2L
end
