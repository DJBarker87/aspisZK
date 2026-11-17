import AspisPinnedSemanticRow03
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
def sem03MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem03Header_bytes : header 3 = octets [0,0,0,0,0] := by rfl
def sem03ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem03ExpandedBytesAtom000_length : sem03ExpandedBytesAtom000.length = 5 := by rfl
def sem03ExpandedBytesAtom001 : Bytes := octets []
theorem sem03ExpandedBytesAtom001_length : sem03ExpandedBytesAtom001.length = 0 := by rfl
def sem03ExpandedBytes : Bytes := sem03ExpandedBytesAtom000 ++ (sem03ExpandedBytesAtom001)
def sem03ExpandedBytesRight : Bytes := sem03ExpandedBytesAtom000
theorem sem03ExpandedBytesRight_source : sem03MessageBytes = sem03ExpandedBytesRight := by rfl
attribute [local irreducible] sem03ExpandedBytesAtom000 sem03ExpandedBytesAtom001
theorem sem03ExpandedBytesCell000 : slice sem03ExpandedBytes 0 64 = slice sem03ExpandedBytesRight 0 64 := by
  simp only [slice, sem03ExpandedBytes, sem03ExpandedBytesRight, sem03ExpandedBytesAtom000, sem03ExpandedBytesAtom001, sem03ExpandedBytesAtom000_length, sem03ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem03ExpandedBytes_eq : sem03ExpandedBytes = sem03MessageBytes := by
  rw [sem03ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem03ExpandedBytes, sem03ExpandedBytesAtom000_length, sem03ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem03ExpandedBytesRight, sem03ExpandedBytesAtom000_length, sem03ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem03ExpandedBytesCell000
attribute [local irreducible] sem03Physical sem03MessageBytes
theorem sem03Logical_bytes : sem03Logical = sem03MessageBytes := by
  rw [sem03Logical, sem03Header_bytes]
  rw [sem03Physical]
  with_unfolding_all exact sem03ExpandedBytes_eq
theorem sem03Logical_length : sem03Logical.length = 5 := by
  rw [sem03Logical_bytes]
  simp only [sem03MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem03Logical_bytes
end AspisRefine.Pinned
