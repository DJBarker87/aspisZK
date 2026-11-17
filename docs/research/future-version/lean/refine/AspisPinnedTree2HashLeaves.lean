import AspisPinnedTree2Leaves
import AspisPinnedTree2Counts
import AspisHonestSparseLeaves
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree2HashLeaves_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (hashLeaves pinnedParsed pinnedQueries 2 (AspisOneTx.sortedAll pinnedQueries 2) [])).2 = some tree2Live00 := by
  rw [tree2Sorted]
  have sorted : ([10,2,3,0,17,20,5,18,11,1,19,15,21,6,7,4,14,13,12,8,16,9].map (index pinnedQueries 2)).Pairwise (· < ·) := by
    simp [index, pinnedQueries, queryNumbers, List.pairwise_cons]
  rw [HonestSparseLeaves.hashLeaves_forward H pinnedParsed pinnedQueries 2 _ [] sorted (by simp)]
  simp only [List.reverse_nil, List.nil_append, List.map_cons, List.map_nil]
  rw [tree2Leaf10_address, recorded_answer0794 H h, tree2Leaf02_address, recorded_answer0795 H h, tree2Leaf03_address, recorded_answer0796 H h, tree2Leaf00_address, recorded_answer0797 H h, tree2Leaf17_address, recorded_answer0798 H h, tree2Leaf20_address, recorded_answer0799 H h, tree2Leaf05_address, recorded_answer0800 H h, tree2Leaf18_address, recorded_answer0801 H h, tree2Leaf11_address, recorded_answer0802 H h, tree2Leaf01_address, recorded_answer0803 H h, tree2Leaf19_address, recorded_answer0804 H h, tree2Leaf15_address, recorded_answer0805 H h, tree2Leaf21_address, recorded_answer0806 H h, tree2Leaf06_address, recorded_answer0807 H h, tree2Leaf07_address, recorded_answer0808 H h, tree2Leaf04_address, recorded_answer0809 H h, tree2Leaf14_address, recorded_answer0810 H h, tree2Leaf13_address, recorded_answer0811 H h, tree2Leaf12_address, recorded_answer0812 H h, tree2Leaf08_address, recorded_answer0813 H h, tree2Leaf16_address, recorded_answer0814 H h, tree2Leaf09_address, recorded_answer0815 H h]
  rfl
#print axioms tree2HashLeaves_of_recorded
end AspisRefine.Pinned
