import AspisRR273Score
import AspisRR273Reuse

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round281
open AspisRR AspisRR.Round228
attribute [local instance] Classical.propDecidable

/-- Failure and prefix-only reuse for a selected submission block. -/
def selectedFresh (pre : List KBlk) (b : KBlk) (coins : HonestIdeal.Coins) : Prop :=
  match b with
  | .sub L inp ok V =>
      HonestIdeal.KSFailure
        (pre.flatMap KBlk.log ++ L ++ V, (⟨inp, [], [], 0, 0⟩, ok)) coins ∧
      ¬ Round243.ReusedK (pre ++ [b]) (pre.filter KBlk.isSub).length
  | _ => False

/-- The number of fresh failing submissions for fixed extractor coins. -/
def selectedFreshScore (bs : List KBlk) (coins : HonestIdeal.Coins) : Nat :=
  Round273.prefixScore (fun pre b => if selectedFresh pre b coins then 1 else 0) [] bs

/-- Truncation after the last submission preserves the prefix-based score. -/
theorem selectedFreshScore_cut (bs : List KBlk) (coins : HonestIdeal.Coins) :
    selectedFreshScore (Round272.cut bs) coins = selectedFreshScore bs coins := by
  exact (Round273.prefixScore_cut _ bs).symm

#print axioms selectedFreshScore_cut
end AspisRR.Round281
end
