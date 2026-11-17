import AspisPinnedSemanticRow06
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
def sem06MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem06Header_bytes : header 6 = octets [0,0,0,0,0] := by rfl
def sem06ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem06ExpandedBytesAtom000_length : sem06ExpandedBytesAtom000.length = 5 := by rfl
def sem06ExpandedBytesAtom001 : Bytes := octets []
theorem sem06ExpandedBytesAtom001_length : sem06ExpandedBytesAtom001.length = 0 := by rfl
def sem06ExpandedBytes : Bytes := sem06ExpandedBytesAtom000 ++ (sem06ExpandedBytesAtom001)
def sem06ExpandedBytesRight : Bytes := sem06ExpandedBytesAtom000
theorem sem06ExpandedBytesRight_source : sem06MessageBytes = sem06ExpandedBytesRight := by rfl
attribute [local irreducible] sem06ExpandedBytesAtom000 sem06ExpandedBytesAtom001
theorem sem06ExpandedBytesCell000 : slice sem06ExpandedBytes 0 64 = slice sem06ExpandedBytesRight 0 64 := by
  simp only [slice, sem06ExpandedBytes, sem06ExpandedBytesRight, sem06ExpandedBytesAtom000, sem06ExpandedBytesAtom001, sem06ExpandedBytesAtom000_length, sem06ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem06ExpandedBytes_eq : sem06ExpandedBytes = sem06MessageBytes := by
  rw [sem06ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem06ExpandedBytes, sem06ExpandedBytesAtom000_length, sem06ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem06ExpandedBytesRight, sem06ExpandedBytesAtom000_length, sem06ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem06ExpandedBytesCell000
attribute [local irreducible] sem06Physical sem06MessageBytes
theorem sem06Logical_bytes : sem06Logical = sem06MessageBytes := by
  rw [sem06Logical, sem06Header_bytes]
  rw [sem06Physical]
  with_unfolding_all exact sem06ExpandedBytes_eq
theorem sem06Logical_length : sem06Logical.length = 5 := by
  rw [sem06Logical_bytes]
  simp only [sem06MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem06Logical_bytes
end AspisRefine.Pinned
