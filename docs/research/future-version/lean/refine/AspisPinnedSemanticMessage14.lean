import AspisPinnedSemanticRow14
import AspisPinnedExpansionCertificates
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
open HonestCompactRows
def sem14MessageBytes : Bytes := octets [3,32,0,0,0,50,225,63,106,252,127,54,34,70,185,62,22,235,170,117,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem sem14Header_bytes : header 14 = octets [3,32,0,0,0] := by rfl
theorem sem14Part00_expand : expand 1 sem14Part00 = octets [50,225,63,106,252,127,54,34,70,185,62,22,235,170,117,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by
  have len : (expand 1 sem14Part00).length = 32 := Parser.model_expand_length _ _ (by rw [sem14Part00_length])
  apply eq_from_slices 1 64 _ _ (by rw [len] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  all_goals simp only [slice, expand, sem14Part00, List.range_succ, List.range_zero, List.map_append, List.map_singleton, List.flatten_append, List.flatten_cons, List.flatten_nil, List.flatten_singleton, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def sem14ExpandedBytesAtom000 : Bytes := octets [3,32,0,0,0]
theorem sem14ExpandedBytesAtom000_length : sem14ExpandedBytesAtom000.length = 5 := by rfl
def sem14ExpandedBytesAtom001 : Bytes := octets [50,225,63,106,252,127,54,34,70,185,62,22,235,170,117,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem sem14ExpandedBytesAtom001_length : sem14ExpandedBytesAtom001.length = 32 := by rfl
def sem14ExpandedBytesAtom002 : Bytes := octets [3,32,0,0,0,50,225,63,106,252,127,54,34,70,185,62,22,235,170,117,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem sem14ExpandedBytesAtom002_length : sem14ExpandedBytesAtom002.length = 37 := by rfl
def sem14ExpandedBytes : Bytes := sem14ExpandedBytesAtom000 ++ (sem14ExpandedBytesAtom001)
def sem14ExpandedBytesRight : Bytes := sem14ExpandedBytesAtom002
theorem sem14ExpandedBytesRight_source : sem14MessageBytes = sem14ExpandedBytesRight := by rfl
attribute [local irreducible] sem14ExpandedBytesAtom000 sem14ExpandedBytesAtom001 sem14ExpandedBytesAtom002
theorem sem14ExpandedBytesCell000 : slice sem14ExpandedBytes 0 64 = slice sem14ExpandedBytesRight 0 64 := by
  simp only [slice, sem14ExpandedBytes, sem14ExpandedBytesRight, sem14ExpandedBytesAtom000, sem14ExpandedBytesAtom001, sem14ExpandedBytesAtom002, sem14ExpandedBytesAtom000_length, sem14ExpandedBytesAtom001_length, sem14ExpandedBytesAtom002_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem14ExpandedBytes_eq : sem14ExpandedBytes = sem14MessageBytes := by
  rw [sem14ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem14ExpandedBytes, sem14ExpandedBytesAtom000_length, sem14ExpandedBytesAtom001_length, sem14ExpandedBytesAtom002_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem14ExpandedBytesRight, sem14ExpandedBytesAtom000_length, sem14ExpandedBytesAtom001_length, sem14ExpandedBytesAtom002_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem14ExpandedBytesCell000
attribute [local irreducible] sem14Physical sem14MessageBytes sem14Part00
theorem sem14Logical_bytes : sem14Logical = sem14MessageBytes := by
  rw [sem14Logical, sem14Header_bytes]
  rw [sem14Physical]
  simp only [List.append_nil]
  rw [sem14Part00_expand]
  with_unfolding_all exact sem14ExpandedBytes_eq
theorem sem14Logical_length : sem14Logical.length = 37 := by
  rw [sem14Logical_bytes]
  simp only [sem14MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem14Logical_bytes
end AspisRefine.Pinned
