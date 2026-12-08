import R2LAttemptExtraRowSpan
import R2LAttemptExtraSwapReadback

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

def extraRowValue (row : Array aspis_core.field.M31 5#usize) : Fin 5 → M31Exact :=
  fun k => absM31 row[k.val]!

def extraMatrixRows (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) :
    Fin 4 → Fin 5 → M31Exact := fun r => extraRowValue matrix[r.val]!

def extraMatrixSpan (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize) :=
  Submodule.span M31Exact (Set.range (extraMatrixRows matrix))

/-- Native outer-array update is the corresponding mathematical row replacement. -/
theorem extra_matrix_update_rows
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (i : Usize) (hi : i.val < 4) (row : Array aspis_core.field.M31 5#usize) :
    extraMatrixRows (matrix.set i row) =
      Function.update (extraMatrixRows matrix) (⟨i.val, hi⟩ : Fin 4) (extraRowValue row) := by
  funext r k
  change absM31 ((matrix.set i row)[r.val]!)[k.val]! =
    (Function.update (extraMatrixRows matrix) (⟨i.val, hi⟩ : Fin 4) (extraRowValue row) r) k
  rw [guard_set_read matrix i r.val row hi]
  by_cases same : r = (⟨i.val, hi⟩ : Fin 4)
  · subst r
    simp only [ite_true, Function.update_self, extraRowValue]
  · have different : r.val ≠ i.val := by intro h; exact same (Fin.ext h)
    rw [if_neg different, Function.update_of_ne same]
    rfl

/-- Actual guarded source normalization preserves the full matrix row span.
The prefix-zero invariant turns a suffix writer into a full elementary scaling.
The source inverse is invoked only at the explicitly nonzero selected entry. -/
theorem extra_mask_normalize_preserves_span (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (rank col : Usize) (hr : rank.val < 4) (hc : col.val < 5)
    (canonical : ∀ k : Nat, k < 5 → CanonM31 (matrix[rank.val]!)[k]!)
    (nonzero : (matrix[rank.val]!)[col.val]! ≠ aspis_core.field.M31.ZERO)
    (prefixZero : ∀ k : Nat, k < col.val → absM31 (matrix[rank.val]!)[k]! = 0) :
    ∃ inverse out,
      prover.extra_mask_pivot_inverse matrix[rank.val]! col = ok inverse ∧
      prover.extra_mask_normalize_row matrix[rank.val]! inverse col = ok out ∧
      out[col.val]! = aspis_core.field.M31.ONE ∧
      extraMatrixSpan (matrix.set rank out) = extraMatrixSpan matrix := by
  obtain ⟨inverse, out, hinv, hout, ci, pivotOne, post⟩ :=
    extra_mask_normalize_elementary platform matrix[rank.val]! col hc canonical nonzero prefixZero
  refine ⟨inverse, out, hinv, hout, pivotOne, ?_⟩
  let i : Fin 4 := ⟨rank.val, hr⟩
  let a : M31Exact := (absM31 (matrix[rank.val]!)[col.val]!)⁻¹
  have hn : absM31 (matrix[rank.val]!)[col.val]! ≠ 0 := by
    intro he
    exact nonzero (absM31_injective_on _ _ (canonical _ hc) m31_zero_canon (he.trans absM31_zero.symm))
  have scaled : extraRowValue out = a • extraMatrixRows matrix i := by
    funext k
    change absM31 out[k.val]! = a * absM31 (matrix[rank.val]!)[k.val]!
    exact (post k.val k.isLt).2.trans (mul_comm _ _)
  unfold extraMatrixSpan
  rw [extra_matrix_update_rows matrix rank hr out, scaled]
  exact extra_rowspan_scale (extraMatrixRows matrix) i a (inv_ne_zero hn)

/-- A source elimination against a distinct retained pivot row preserves row
span. The scalar is the target's actual pivot-column entry, not an invented one. -/
theorem extra_mask_eliminate_preserves_span (platform : I1.PlatformWord64)
    (matrix : Array (Array aspis_core.field.M31 5#usize) 4#usize)
    (target pivot : Usize) (ht : target.val < 4) (hp : pivot.val < 4)
    (different : pivot.val ≠ target.val) (col : Usize) (hc : col.val < 5)
    (ct : ∀ k : Nat, k < 5 → CanonM31 (matrix[target.val]!)[k]!)
    (cp : ∀ k : Nat, k < 5 → CanonM31 (matrix[pivot.val]!)[k]!)
    (prefixZero : ∀ k : Nat, k < col.val → absM31 (matrix[pivot.val]!)[k]! = 0) :
    ∃ out,
      prover.extra_mask_eliminate_row matrix[target.val]! matrix[pivot.val]!
        (matrix[target.val]!)[col.val]! col = ok out ∧
      extraMatrixSpan (matrix.set target out) = extraMatrixSpan matrix := by
  obtain ⟨out, hout, post⟩ := extra_mask_eliminate_elementary platform
    matrix[target.val]! matrix[pivot.val]! (matrix[target.val]!)[col.val]! col ct cp (ct _ hc) prefixZero
  refine ⟨out, hout, ?_⟩
  let t : Fin 4 := ⟨target.val, ht⟩
  let p : Fin 4 := ⟨pivot.val, hp⟩
  let a := absM31 (matrix[target.val]!)[col.val]!
  have hd : p ≠ t := by intro h; exact different (congrArg (fun q : Fin 4 => q.val) h)
  have subtracted : extraRowValue out = extraMatrixRows matrix t - a • extraMatrixRows matrix p := by
    funext k
    exact (post k.val k.isLt).2
  unfold extraMatrixSpan
  rw [extra_matrix_update_rows matrix target ht out, subtracted]
  exact extra_rowspan_subtract (extraMatrixRows matrix) t p hd a

#print axioms extra_matrix_update_rows
#print axioms extra_mask_normalize_preserves_span
#print axioms extra_mask_eliminate_preserves_span
end PTOP.R2L
end
