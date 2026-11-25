import I3PreparedProductModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase I3SumProducts
open scoped BigOperators

theorem prepared_raw_reconstruct (v : Nat → QM31Exact) (right : Array aspis_core.field.QM31 3#usize)
    (sums : Array (Array U64 3#usize) 3#usize) (n : Nat)
    (h : PreparedOuterInvariant sums v right n) :
    reconstructQMExact sums=∑ k ∈ Finset.range n, v k*absQM31 right[k]! := by
  have h00 := (h 0 (by decide) 0 (by decide)).2
  have h01 := (h 0 (by decide) 1 (by decide)).2
  have h02 := (h 0 (by decide) 2 (by decide)).2
  have h10 := (h 1 (by decide) 0 (by decide)).2
  have h11 := (h 1 (by decide) 1 (by decide)).2
  have h12 := (h 1 (by decide) 2 (by decide)).2
  have h20 := (h 2 (by decide) 0 (by decide)).2
  have h21 := (h 2 (by decide) 1 (by decide)).2
  have h22 := (h 2 (by decide) 2 (by decide)).2
  rw [←reconstruct_prepared_dot v right n]
  unfold matrixCell at h00 h01 h02 h10 h11 h12 h20 h21 h22
  norm_num at h00 h01 h02 h10 h11 h12 h20 h21 h22
  unfold reconstructQMExact reconstructCMExact reconstructExactChannels
  norm_num
  rw [h00,h01,h02,h10,h11,h12,h20,h21,h22]
  simp

#print axioms prepared_raw_reconstruct
end I3
