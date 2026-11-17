import AspisPinnedSemanticRow10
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
def sem10MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem10Header_bytes : header 10 = octets [0,0,0,0,0] := by rfl
def sem10ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem10ExpandedBytesAtom000_length : sem10ExpandedBytesAtom000.length = 5 := by rfl
def sem10ExpandedBytesAtom001 : Bytes := octets []
theorem sem10ExpandedBytesAtom001_length : sem10ExpandedBytesAtom001.length = 0 := by rfl
def sem10ExpandedBytes : Bytes := sem10ExpandedBytesAtom000 ++ (sem10ExpandedBytesAtom001)
def sem10ExpandedBytesRight : Bytes := sem10ExpandedBytesAtom000
theorem sem10ExpandedBytesRight_source : sem10MessageBytes = sem10ExpandedBytesRight := by rfl
attribute [local irreducible] sem10ExpandedBytesAtom000 sem10ExpandedBytesAtom001
theorem sem10ExpandedBytesCell000 : slice sem10ExpandedBytes 0 64 = slice sem10ExpandedBytesRight 0 64 := by
  simp only [slice, sem10ExpandedBytes, sem10ExpandedBytesRight, sem10ExpandedBytesAtom000, sem10ExpandedBytesAtom001, sem10ExpandedBytesAtom000_length, sem10ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem10ExpandedBytes_eq : sem10ExpandedBytes = sem10MessageBytes := by
  rw [sem10ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem10ExpandedBytes, sem10ExpandedBytesAtom000_length, sem10ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem10ExpandedBytesRight, sem10ExpandedBytesAtom000_length, sem10ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem10ExpandedBytesCell000
attribute [local irreducible] sem10Physical sem10MessageBytes
theorem sem10Logical_bytes : sem10Logical = sem10MessageBytes := by
  rw [sem10Logical, sem10Header_bytes]
  rw [sem10Physical]
  with_unfolding_all exact sem10ExpandedBytes_eq
theorem sem10Logical_length : sem10Logical.length = 5 := by
  rw [sem10Logical_bytes]
  simp only [sem10MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem10Logical_bytes
end AspisRefine.Pinned
