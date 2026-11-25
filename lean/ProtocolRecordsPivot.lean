import ProtocolRecords

/-! Pivot-parametric versions of the row-indexed `balance` / `extend` of
`PTOP.ProtocolRecords` (lines 268-285 there), with the all-zero-index instance equal to the
existing definitions. In `batch` the column `C l` is read at `row j`, so `balance`'s index 0 is a
ROW index (the argument of the coefficient-to-row map `row`), not a coefficient index.
Source helper statements only; no implementation attachment. -/
noncomputable section
open scoped BigOperators
namespace PTOP.ProtocolRecordsPivot
open ProtocolRecords
variable {E : Type*} [Field E]

/-- Dependent row `p`: overwritten by the negated sum of the inactive rows. -/
def balanceAt {r : ℕ} (p : Fin r) (inactive : Finset (Fin r)) (x : Vec E r) : Vec E r :=
  fun i => if i = p then -(∑ j ∈ inactive, x j) else x i

theorem balanceAt_zero {r : ℕ} (hr : 0 < r) (inactive : Finset (Fin r)) (x : Vec E r) :
    balanceAt ⟨0, hr⟩ inactive x = balance inactive x := by
  funext i
  simp only [balanceAt, balance, Fin.ext_iff]

/-- With `p` outside the inactive set, the dependent row and the inactive rows sum to zero. -/
theorem balanceAt_sum {r : ℕ} (p : Fin r) (inactive : Finset (Fin r)) (hp : p ∉ inactive)
    (x : Vec E r) :
    balanceAt p inactive x p + ∑ j ∈ inactive, balanceAt p inactive x j = 0 := by
  have h (j) (hj : j ∈ inactive) : j ≠ p := fun he => hp (he ▸ hj)
  simp only [balanceAt, ite_true]
  rw [Finset.sum_congr rfl (fun j hj => if_neg (h j hj))]
  exact neg_add_cancel _

/-- Independent coordinates exclude the pivot row. -/
def extendAt {S : Type*} [Zero S] {r : ℕ} (p : Fin r) (x : Vec S (r-1)) : Vec S r :=
  fun i => if h : i = p then 0 else
    x ⟨if i.val < p.val then i.val else i.val - 1, by
      have hi := i.isLt
      have hp := p.isLt
      have hne : i.val ≠ p.val := fun e => h (Fin.ext e)
      split_ifs with hl <;> omega⟩

theorem extendAt_zero {S : Type*} [Zero S] {r : ℕ} (hr : 0 < r) (x : Vec S (r-1)) :
    extendAt ⟨0, hr⟩ x = extend x := by
  funext i
  by_cases h : i.val = 0
  · have : i = ⟨0, hr⟩ := Fin.ext h
    simp [extendAt, extend, this]
  · have hne : i ≠ ⟨0, hr⟩ := fun e => h (congrArg Fin.val e)
    have hlt : ¬ i.val < 0 := Nat.not_lt_zero _
    simp only [extendAt, extend, hne, h, dite_false, hlt, if_false]

end PTOP.ProtocolRecordsPivot
#print axioms PTOP.ProtocolRecordsPivot.balanceAt_zero
#print axioms PTOP.ProtocolRecordsPivot.balanceAt_sum
#print axioms PTOP.ProtocolRecordsPivot.extendAt_zero
