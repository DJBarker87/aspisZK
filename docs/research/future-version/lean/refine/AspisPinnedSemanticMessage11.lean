import AspisPinnedSemanticRow11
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
def sem11MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem11Header_bytes : header 11 = octets [0,0,0,0,0] := by rfl
def sem11ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem11ExpandedBytesAtom000_length : sem11ExpandedBytesAtom000.length = 5 := by rfl
def sem11ExpandedBytesAtom001 : Bytes := octets []
theorem sem11ExpandedBytesAtom001_length : sem11ExpandedBytesAtom001.length = 0 := by rfl
def sem11ExpandedBytes : Bytes := sem11ExpandedBytesAtom000 ++ (sem11ExpandedBytesAtom001)
def sem11ExpandedBytesRight : Bytes := sem11ExpandedBytesAtom000
theorem sem11ExpandedBytesRight_source : sem11MessageBytes = sem11ExpandedBytesRight := by rfl
attribute [local irreducible] sem11ExpandedBytesAtom000 sem11ExpandedBytesAtom001
theorem sem11ExpandedBytesCell000 : slice sem11ExpandedBytes 0 64 = slice sem11ExpandedBytesRight 0 64 := by
  simp only [slice, sem11ExpandedBytes, sem11ExpandedBytesRight, sem11ExpandedBytesAtom000, sem11ExpandedBytesAtom001, sem11ExpandedBytesAtom000_length, sem11ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem11ExpandedBytes_eq : sem11ExpandedBytes = sem11MessageBytes := by
  rw [sem11ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem11ExpandedBytes, sem11ExpandedBytesAtom000_length, sem11ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem11ExpandedBytesRight, sem11ExpandedBytesAtom000_length, sem11ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem11ExpandedBytesCell000
attribute [local irreducible] sem11Physical sem11MessageBytes
theorem sem11Logical_bytes : sem11Logical = sem11MessageBytes := by
  rw [sem11Logical, sem11Header_bytes]
  rw [sem11Physical]
  with_unfolding_all exact sem11ExpandedBytes_eq
theorem sem11Logical_length : sem11Logical.length = 5 := by
  rw [sem11Logical_bytes]
  simp only [sem11MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem11Logical_bytes
end AspisRefine.Pinned
