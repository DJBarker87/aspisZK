import AspisPinnedSemanticRow07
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
def sem07MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem07Header_bytes : header 7 = octets [0,0,0,0,0] := by rfl
def sem07ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem07ExpandedBytesAtom000_length : sem07ExpandedBytesAtom000.length = 5 := by rfl
def sem07ExpandedBytesAtom001 : Bytes := octets []
theorem sem07ExpandedBytesAtom001_length : sem07ExpandedBytesAtom001.length = 0 := by rfl
def sem07ExpandedBytes : Bytes := sem07ExpandedBytesAtom000 ++ (sem07ExpandedBytesAtom001)
def sem07ExpandedBytesRight : Bytes := sem07ExpandedBytesAtom000
theorem sem07ExpandedBytesRight_source : sem07MessageBytes = sem07ExpandedBytesRight := by rfl
attribute [local irreducible] sem07ExpandedBytesAtom000 sem07ExpandedBytesAtom001
theorem sem07ExpandedBytesCell000 : slice sem07ExpandedBytes 0 64 = slice sem07ExpandedBytesRight 0 64 := by
  simp only [slice, sem07ExpandedBytes, sem07ExpandedBytesRight, sem07ExpandedBytesAtom000, sem07ExpandedBytesAtom001, sem07ExpandedBytesAtom000_length, sem07ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem07ExpandedBytes_eq : sem07ExpandedBytes = sem07MessageBytes := by
  rw [sem07ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem07ExpandedBytes, sem07ExpandedBytesAtom000_length, sem07ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem07ExpandedBytesRight, sem07ExpandedBytesAtom000_length, sem07ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem07ExpandedBytesCell000
attribute [local irreducible] sem07Physical sem07MessageBytes
theorem sem07Logical_bytes : sem07Logical = sem07MessageBytes := by
  rw [sem07Logical, sem07Header_bytes]
  rw [sem07Physical]
  with_unfolding_all exact sem07ExpandedBytes_eq
theorem sem07Logical_length : sem07Logical.length = 5 := by
  rw [sem07Logical_bytes]
  simp only [sem07MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem07Logical_bytes
end AspisRefine.Pinned
