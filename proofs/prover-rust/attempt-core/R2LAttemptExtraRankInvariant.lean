import R2LAttemptExtraMatrixZero
import R2LAttemptExtraSwapSpan
import R2LAttemptGuardPivotPost

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- Canonicality is preserved by a typed canonical row replacement. -/
theorem extra_matrix_canonical_set
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (i : Usize) (hi : i.val < 4) (row : Array aspis_core.field.M31 5#usize)
    (cm : extraMatrixCanonical matrix) (cr : ∀ k : Nat, k < 5 → CanonM31 row[k]!) :
    extraMatrixCanonical (matrix.set i row) := by
  intro r k hr hk
  rw [guard_set_read matrix i r row hi]
  by_cases same : r = i.val
  · simpa only [same, ite_true] using cr k hk
  · simpa only [same, ite_false] using cm r k hr hk

def extraTrailingZero (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank col : Nat) : Prop :=
  ∀ r k : Nat, rank ≤ r → r < 4 → k < col → absM31 (matrix[r]!)[k]! = 0

/-- Swapping a selected trailing pivot preserves the input invariants and
transports its raw nonzero entry to the rank row. -/
theorem extra_mask_swap_rank_invariant (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank pivot col : Usize) (hr : rank.val < 4) (hp : pivot.val < 4)
    (hc : col.val < 5) (ordered : rank.val ≤ pivot.val)
    (cm : extraMatrixCanonical matrix) (zeros : extraTrailingZero matrix rank.val col.val)
    (nonzero : (matrix[pivot.val]!)[col.val]! ≠ aspis_core.field.M31.ZERO) :
    ∃ out, prover.extra_mask_swap_rows matrix rank pivot = ok out ∧
      extraMatrixCanonical out ∧ extraTrailingZero out rank.val col.val ∧
      (out[rank.val]!)[col.val]! ≠ aspis_core.field.M31.ZERO ∧
      extraMatrixSpan out = extraMatrixSpan matrix := by
  obtain ⟨out, hout, post⟩ := extra_mask_swap_rows_readback platform matrix rank pivot hr hp
  obtain ⟨out1, hout1, span⟩ := extra_mask_swap_preserves_span platform matrix rank pivot hr hp
  have sameOut : out1 = out := Result.ok_injective (hout1.symm.trans hout)
  subst out1
  refine ⟨out, hout, ?_, ?_, ?_, span⟩
  · intro r k hri hk
    rw [post r k hk]
    by_cases rr : r = rank.val
    · rw [if_pos rr]; exact cm _ _ hp hk
    · rw [if_neg rr]
      by_cases rp : r = pivot.val
      · rw [if_pos rp]; exact cm _ _ hr hk
      · rw [if_neg rp]; exact cm _ _ hri hk
  · intro r k lower hri hk
    rw [post r k (by omega)]
    by_cases rr : r = rank.val
    · rw [if_pos rr]; exact zeros _ k ordered hp hk
    · rw [if_neg rr]
      by_cases rp : r = pivot.val
      · rw [if_pos rp]; exact zeros _ k (le_refl _) hr hk
      · rw [if_neg rp]; exact zeros r k lower hri hk
  · simpa only [post rank.val col.val hc, ite_true] using nonzero

/-- The successful pivot arm of the emitted rank step has canonical words,
row-span preservation, and the next trailing zero prefix. The source inverse
is guarded by the raw nonzero pivot and canonicality, explicitly. -/
theorem extra_mask_pivot_arm_invariant (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank pivot col : Usize) (hr : rank.val < 4) (hp : pivot.val < 4)
    (hc : col.val < 5) (ordered : rank.val ≤ pivot.val)
    (cm : extraMatrixCanonical matrix) (zeros : extraTrailingZero matrix rank.val col.val)
    (nonzero : (matrix[pivot.val]!)[col.val]! ≠ aspis_core.field.M31.ZERO) :
    ∃ swapped inverse normalized out,
      prover.extra_mask_swap_rows matrix rank pivot = ok swapped ∧
      prover.extra_mask_pivot_inverse swapped[rank.val]! col = ok inverse ∧
      prover.extra_mask_normalize_row swapped[rank.val]! inverse col = ok normalized ∧
      prover.extra_mask_full_rank_loop1_loop1 (swapped.set rank normalized) col normalized
        (Usize.wrapping_add rank 1#usize) = ok out ∧
      extraMatrixCanonical out ∧
      extraTrailingZero out (rank.val+1) (col.val+1) ∧
      extraMatrixSpan out = extraMatrixSpan matrix := by
  obtain ⟨swapped, hswap, cs, zs, ns, spanS⟩ := extra_mask_swap_rank_invariant platform matrix
    rank pivot col hr hp hc ordered cm zeros nonzero
  obtain ⟨inverse, normalized, hinv, hnorm, ci, pivotOne, post⟩ :=
    extra_mask_normalize_elementary platform swapped[rank.val]! col hc (cs _ · hr) ns
      (fun k hk => zs rank.val k (le_refl _) hr hk)
  have cn : extraMatrixCanonical (swapped.set rank normalized) :=
    extra_matrix_canonical_set swapped rank hr normalized cs (fun k hk => (post k hk).1)
  have fixed : (swapped.set rank normalized)[rank.val]! = normalized := by
    rw [guard_set_read swapped rank rank.val normalized hr, if_pos rfl]
  have zn : extraTrailingZero (swapped.set rank normalized) rank.val col.val := by
    intro r k lower hri hk
    rw [guard_set_read swapped rank r normalized hr]
    by_cases same : r = rank.val
    · rw [if_pos same]
      rw [(post k (by omega)).2, zs rank.val k (le_refl _) hr hk, zero_mul]
    · rw [if_neg same]
      exact zs r k lower hri hk
  have spanN : extraMatrixSpan (swapped.set rank normalized) = extraMatrixSpan swapped := by
    obtain ⟨iv, norm, hi, hn, po, sp⟩ := extra_mask_normalize_preserves_span platform swapped
      rank col hr hc (cs _ · hr) ns (fun k hk => zs rank.val k (le_refl _) hr hk)
    have ieq : iv = inverse := Result.ok_injective (hi.symm.trans hinv)
    subst iv
    have neq : norm = normalized := Result.ok_injective (hn.symm.trans hnorm)
    subst norm
    exact sp
  have next : (Usize.wrapping_add rank 1#usize).val = rank.val+1 := by
    simpa only [show (1#usize).val = 1 from rfl] using
      I2.wrap_add_small platform rank 1#usize (by change rank.val+1 < 65536; omega)
  obtain ⟨out, hout, co, earlier, zo⟩ := extra_mask_matrix_loop_zero_prefix platform
    (swapped.set rank normalized) col (Usize.wrapping_add rank 1#usize) hc (by rw [next]; omega)
    normalized cn (fun k hk => (post k hk).1) pivotOne
    (by intro r k lower hri hk; exact zn r k (by rw [next] at lower; omega) hri hk)
  obtain ⟨out1, hout1, co1, fixed1, spanE⟩ := extra_mask_matrix_loop_preserves_span platform
    (swapped.set rank normalized) col rank (Usize.wrapping_add rank 1#usize) hc
    (by rw [next]; omega) (by rw [next]; omega) cn
    (by rw [fixed]; intro k hk; rw [(post k (by omega)).2, zs rank.val k (le_refl _) hr hk, zero_mul])
  rw [fixed] at hout1
  have eqout : out1 = out := Result.ok_injective (hout1.symm.trans hout)
  subst out1
  refine ⟨swapped, inverse, normalized, out, hswap, hinv, hnorm, hout, co, ?_, ?_⟩
  · intro r k lower hri hk
    exact zo r k (by rw [next]; exact lower) hri (by omega)
  · exact spanE.trans (spanN.trans spanS)

#print axioms extra_matrix_canonical_set
#print axioms extra_mask_swap_rank_invariant
#print axioms extra_mask_pivot_arm_invariant
end PTOP.R2L
end
