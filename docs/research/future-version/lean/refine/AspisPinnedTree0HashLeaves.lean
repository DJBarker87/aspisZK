import AspisPinnedTree0Leaves
import AspisPinnedTree0Counts
import AspisHonestSparseLeaves
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
theorem tree0HashLeaves_of_recorded (H : Bytes → State) (h : RecordedAgreement H) :
    (eval H (hashLeaves pinnedParsed pinnedQueries 0 (AspisOneTx.sortedAll pinnedQueries 0) [])).2 = some tree0Live00 := by
  rw [tree0Sorted]
  have sorted : ([10,2,3,0,17,20,5,18,11,1,19,15,21,6,7,4,14,13,12,8,16,9].map (index pinnedQueries 0)).Pairwise (· < ·) := by
    simp [index, pinnedQueries, queryNumbers, List.pairwise_cons]
  rw [HonestSparseLeaves.hashLeaves_forward H pinnedParsed pinnedQueries 0 _ [] sorted (by simp)]
  simp only [List.reverse_nil, List.nil_append, List.map_cons, List.map_nil]
  rw [tree0Leaf10_address, recorded_answer0136 H h, tree0Leaf02_address, recorded_answer0137 H h, tree0Leaf03_address, recorded_answer0138 H h, tree0Leaf00_address, recorded_answer0139 H h, tree0Leaf17_address, recorded_answer0140 H h, tree0Leaf20_address, recorded_answer0141 H h, tree0Leaf05_address, recorded_answer0142 H h, tree0Leaf18_address, recorded_answer0143 H h, tree0Leaf11_address, recorded_answer0144 H h, tree0Leaf01_address, recorded_answer0145 H h, tree0Leaf19_address, recorded_answer0146 H h, tree0Leaf15_address, recorded_answer0147 H h, tree0Leaf21_address, recorded_answer0148 H h, tree0Leaf06_address, recorded_answer0149 H h, tree0Leaf07_address, recorded_answer0150 H h, tree0Leaf04_address, recorded_answer0151 H h, tree0Leaf14_address, recorded_answer0152 H h, tree0Leaf13_address, recorded_answer0153 H h, tree0Leaf12_address, recorded_answer0154 H h, tree0Leaf08_address, recorded_answer0155 H h, tree0Leaf16_address, recorded_answer0156 H h, tree0Leaf09_address, recorded_answer0157 H h]
  rfl
#print axioms tree0HashLeaves_of_recorded
end AspisRefine.Pinned
