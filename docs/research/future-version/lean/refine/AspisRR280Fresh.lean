import AspisRR273Reuse

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round280

/-- Prefix reuse can be tested after cutting the tail, for any fixed selected run. -/
theorem selected_fresh_cut_iff (bs : List Round228.KBlk) (i : Nat)
    (r : Run) (c : HonestIdeal.Coins) :
    (HonestIdeal.KSFailure r c ∧ ¬ Round243.ReusedK (Round272.cut bs) i) ↔
      (HonestIdeal.KSFailure r c ∧ ¬ Round243.ReusedK bs i) := by
  rw [Round273.reusedK_cut_iff]

#print axioms selected_fresh_cut_iff
end AspisRR.Round280
end
