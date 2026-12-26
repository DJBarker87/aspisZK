import Priv3.P5.Matrices

noncomputable section
namespace V2.Coupling.R3.Lower
open Sound ZK3.Concrete
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

abbrev Obs := Fin 119 → M
variable (p : Points)
def v (j : ℕ) : Obs := fun i => baseEntry p i.val j
def B := Submodule.span M {x : Obs | ∃ r < 1023,
  x = fun i => baseEntry p i.val (row r) - if inactive (row r) then baseEntry p i.val 1023 else 0}
def R := Submodule.span M {x : Obs | ∃ j < 1024, x = v p j}

theorem involution (j : ℕ) (hj : j < 1024) : row (row j) = j := by
  have all : (List.range 1024).all (fun k => row (row k) == k) = true := by unfold row; decide
  exact beq_iff_eq.mp (List.all_eq_true.mp all j (List.mem_range.mpr hj))

theorem subset : B p ≤ R p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,h,rfl⟩
  have small : row r < 1024 := by unfold row; omega
  have a : v p (row r) ∈ R p := Submodule.subset_span ⟨_,small,rfl⟩
  have b : v p 1023 ∈ R p := Submodule.subset_span ⟨1023,by decide,rfl⟩
  by_cases hit : inactive (row r) = true
  · simp only [hit,ite_true]; exact (R p).sub_mem a b
  · simp only [ite_eq_right hit,sub_zero]; exact a

theorem anchor (j : ℕ) (small : j < 1023) :
    v p j - (if inactive j then v p 1023 else 0) ∈ B p := by
  have lt : row j < 1023 := by
    have ne : row j ≠ 1023 := by
      intro eq
      have inv := involution j (by omega)
      rw [eq,show row 1023 = 1023 from rfl] at inv
      omega
    unfold row at *
    omega
  apply Submodule.subset_span
  refine ⟨row j,lt,?_⟩
  rw [involution _ (by omega)]
  split <;> rfl

theorem equality :
    Module.finrank M (B p) = Module.finrank M (R p) ↔ v p 1023 ∈ B p := by
  constructor
  · intro h
    rw [Submodule.eq_of_le_of_finrank_eq (subset p) h]
    exact Submodule.subset_span ⟨1023,by decide,rfl⟩
  · intro pivot
    suffices h : R p ≤ B p by rw [le_antisymm (subset p) h]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,h,rfl⟩
    by_cases last : j = 1023
    · exact last.symm ▸ pivot
    have adj := anchor p j (by omega)
    have k : (if inactive j then v p 1023 else 0) ∈ B p := by
      split
      · exact pivot
      · exact (B p).zero_mem
    simpa using (B p).add_mem adj k

/-- A raw relation whose coefficients on inactive rows have nonzero sum
supplies the missing direction at any balanced rank. -/
theorem relation (w : Fin 1024 → M)
    (ker : ∑ j, w j • v p j.val = 0)
    (nz : (∑ j, if inactive j.val then w j else 0) ≠ 0) :
    Module.finrank M (B p) = Module.finrank M (R p) := by
  apply (equality p).mpr
  have h : ∑ j, (w j • v p j.val -
      (if inactive j.val then w j else 0) • v p 1023) ∈ B p := by
    apply Submodule.sum_mem
    intro j _
    by_cases last : j.val = 1023
    · rw [last,ite_eq_left (show inactive 1023 = true from rfl),sub_self]
      exact (B p).zero_mem
    have adj := (B p).smul_mem (w j) (anchor p j.val (by omega))
    simpa only [smul_sub,smul_ite,smul_zero,ite_smul,zero_smul] using adj
  rw [Finset.sum_sub_distrib,ker,zero_sub,← Finset.sum_smul] at h
  have back := (B p).smul_mem (∑ j, if inactive j.val then w j else 0)⁻¹ ((B p).neg_mem h)
  simpa only [neg_neg,inv_smul_smul₀ nz] using back

#print axioms equality
#print axioms relation
end V2.Coupling.R3.Lower
