import AspisPinnedTree1Leaves
import AspisPinnedTree1Counts
import AspisHonestSparseLeaves
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree1HashLeaves_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (hashLeaves pinnedParsed pinnedQueries 1 (AspisOneTx.sortedAll pinnedQueries 1) [])).2 = some tree1Live00 := by
  rw [tree1Sorted]
  have sorted : ([10,2,3,0,17,20,5,18,11,1,19,15,21,6,7,4,14,13,12,8,16,9].map (index pinnedQueries 1)).Pairwise (· < ·) := by
    simp [index, pinnedQueries, queryNumbers, List.pairwise_cons]
  rw [HonestSparseLeaves.hashLeaves_forward H pinnedParsed pinnedQueries 1 _ [] sorted (by simp)]
  simp only [List.reverse_nil, List.nil_append, List.map_cons, List.map_nil]
  rw [tree1Leaf10_address, recorded_answer0465 H h, tree1Leaf02_address, recorded_answer0466 H h, tree1Leaf03_address, recorded_answer0467 H h, tree1Leaf00_address, recorded_answer0468 H h, tree1Leaf17_address, recorded_answer0469 H h, tree1Leaf20_address, recorded_answer0470 H h, tree1Leaf05_address, recorded_answer0471 H h, tree1Leaf18_address, recorded_answer0472 H h, tree1Leaf11_address, recorded_answer0473 H h, tree1Leaf01_address, recorded_answer0474 H h, tree1Leaf19_address, recorded_answer0475 H h, tree1Leaf15_address, recorded_answer0476 H h, tree1Leaf21_address, recorded_answer0477 H h, tree1Leaf06_address, recorded_answer0478 H h, tree1Leaf07_address, recorded_answer0479 H h, tree1Leaf04_address, recorded_answer0480 H h, tree1Leaf14_address, recorded_answer0481 H h, tree1Leaf13_address, recorded_answer0482 H h, tree1Leaf12_address, recorded_answer0483 H h, tree1Leaf08_address, recorded_answer0484 H h, tree1Leaf16_address, recorded_answer0485 H h, tree1Leaf09_address, recorded_answer0486 H h]
  rfl
#print axioms tree1HashLeaves_of_recorded
end AspisRefine.Pinned
