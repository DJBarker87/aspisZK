import AspisPinnedSemanticRow05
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
def sem05MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem05Header_bytes : header 5 = octets [0,0,0,0,0] := by rfl
def sem05ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem05ExpandedBytesAtom000_length : sem05ExpandedBytesAtom000.length = 5 := by rfl
def sem05ExpandedBytesAtom001 : Bytes := octets []
theorem sem05ExpandedBytesAtom001_length : sem05ExpandedBytesAtom001.length = 0 := by rfl
def sem05ExpandedBytes : Bytes := sem05ExpandedBytesAtom000 ++ (sem05ExpandedBytesAtom001)
def sem05ExpandedBytesRight : Bytes := sem05ExpandedBytesAtom000
theorem sem05ExpandedBytesRight_source : sem05MessageBytes = sem05ExpandedBytesRight := by rfl
attribute [local irreducible] sem05ExpandedBytesAtom000 sem05ExpandedBytesAtom001
theorem sem05ExpandedBytesCell000 : slice sem05ExpandedBytes 0 64 = slice sem05ExpandedBytesRight 0 64 := by
  simp only [slice, sem05ExpandedBytes, sem05ExpandedBytesRight, sem05ExpandedBytesAtom000, sem05ExpandedBytesAtom001, sem05ExpandedBytesAtom000_length, sem05ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem05ExpandedBytes_eq : sem05ExpandedBytes = sem05MessageBytes := by
  rw [sem05ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem05ExpandedBytes, sem05ExpandedBytesAtom000_length, sem05ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem05ExpandedBytesRight, sem05ExpandedBytesAtom000_length, sem05ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem05ExpandedBytesCell000
attribute [local irreducible] sem05Physical sem05MessageBytes
theorem sem05Logical_bytes : sem05Logical = sem05MessageBytes := by
  rw [sem05Logical, sem05Header_bytes]
  rw [sem05Physical]
  with_unfolding_all exact sem05ExpandedBytes_eq
theorem sem05Logical_length : sem05Logical.length = 5 := by
  rw [sem05Logical_bytes]
  simp only [sem05MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem05Logical_bytes
end AspisRefine.Pinned
