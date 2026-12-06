import LateRowsPivot

/-! Carrier of the pivot balance and the pivot instance.

`balancedAt pivot inactive` has range exactly the sum-zero columns on `insert pivot inactive`,
whichever member of the dependent set is the pivot. This is the same statement as
`TraceLink.balanceAt_range_independent` (codex/pv-link-tr-20261118, lean/TraceLink.lean:56), stated
for the specification's own `balancedAt` so that no import of that branch is needed.
Source helper statements only; nothing here is attached to the implementation. -/
noncomputable section
open scoped BigOperators
namespace PTOP.LateRowsPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows
attribute [local instance] Classical.propDecidable
attribute [local semireducible] balancedAt

variable {F : Type*} [Field F] {n : ℕ}

theorem inactiveLAt_eq_sum (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (hpivot : pivot ∉ inactive) (C : Column F n) :
    inactiveLAt pivot inactive C = ∑ j ∈ insert pivot inactive, C j := by
  rw [Finset.sum_insert hpivot]; rfl

/-- The image of the pivot balance is the sum-zero carrier on the dependent set. -/
theorem balancedAt_range (pivot : Fin n → Bool) (inactive : Finset (Fin n → Bool))
    (hpivot : pivot ∉ inactive) :
    Set.range (balancedAt (F := F) pivot inactive) =
      {C | ∑ j ∈ insert pivot inactive, C j = 0} := by
  ext C
  constructor
  · rintro ⟨D, rfl⟩
    rw [Set.mem_setOf_eq, ← inactiveLAt_eq_sum pivot inactive hpivot]
    exact inactive_balancedAt pivot inactive hpivot D
  · intro hC
    rw [Set.mem_setOf_eq, ← inactiveLAt_eq_sum pivot inactive hpivot] at hC
    refine ⟨C, ?_⟩
    funext row
    change (if row = pivot then -(∑ j ∈ inactive, C j) else C row) = C row
    by_cases hr : row = pivot
    · subst hr
      have : C row + ∑ j ∈ inactive, C j = 0 := hC
      rw [if_pos rfl]; exact (eq_neg_of_add_eq_zero_left this).symm
    · rw [if_neg hr]

/-- Independence of the pivot: with the dependent set `I` fixed, the range does not depend on which
member is overwritten. -/
theorem balancedAt_range_independent (I : Finset (Fin n → Bool)) (d e : Fin n → Bool)
    (hd : d ∈ I) (he : e ∈ I) :
    Set.range (balancedAt (F := F) d (I.erase d)) = Set.range (balancedAt (F := F) e (I.erase e)) := by
  rw [balancedAt_range d (I.erase d) (Finset.notMem_erase d I),
    balancedAt_range e (I.erase e) (Finset.notMem_erase e I),
    Finset.insert_erase hd, Finset.insert_erase he]

/-- Transposition of the balanced column against arbitrary weights.  If `m` is balanced on `I` at
`pivot ∈ I` (its pivot cell is minus the sum of the other cells of `I`) then the weighted sum over
`I` is the sum over `I ∖ {pivot}` of the pivot-relative weights `raw r - raw pivot`.  This is the
specification-side form of the code's `guard_balanced_column`, which computes
`out[r] = raw[r] - raw[1023]` on inactive rows. -/
theorem balancedAt_transpose (I : Finset (Fin n → Bool)) (pivot : Fin n → Bool) (hp : pivot ∈ I)
    (raw m : (Fin n → Bool) → F) (hm : m pivot = -∑ r ∈ I.erase pivot, m r) :
    ∑ r ∈ I, raw r * m r = ∑ r ∈ I.erase pivot, (raw r - raw pivot) * m r := by
  rw [← Finset.add_sum_erase I _ hp, hm]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.mul_sum]
  ring

/-- The same for the image of `balancedAt pivot J` with `I = insert pivot J`. -/
theorem balancedAt_transpose_image (J : Finset (Fin n → Bool)) (pivot : Fin n → Bool)
    (hpivot : pivot ∉ J) (raw C : (Fin n → Bool) → F) :
    ∑ r ∈ insert pivot J, raw r * balancedAt pivot J C r =
      ∑ r ∈ J, (raw r - raw pivot) * C r := by
  have hp : pivot ∈ insert pivot J := Finset.mem_insert_self _ _
  have hm : balancedAt pivot J C pivot = -∑ r ∈ (insert pivot J).erase pivot, balancedAt pivot J C r := by
    rw [Finset.erase_insert hpivot]
    change (if pivot = pivot then -(∑ j ∈ J, C j) else C pivot) = _
    rw [if_pos rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    change C r = if r = pivot then _ else C r
    rw [if_neg (by rintro rfl; exact hpivot hr)]
  rw [balancedAt_transpose _ pivot hp raw _ hm, Finset.erase_insert hpivot]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  change (if r = pivot then _ else C r) = C r
  rw [if_neg (by rintro rfl; exact hpivot hr)]

end PTOP.LateRowsPivot
#print axioms PTOP.LateRowsPivot.inactiveLAt_eq_sum
#print axioms PTOP.LateRowsPivot.balancedAt_range
#print axioms PTOP.LateRowsPivot.balancedAt_range_independent
#print axioms PTOP.LateRowsPivot.balancedAt_transpose
#print axioms PTOP.LateRowsPivot.balancedAt_transpose_image
