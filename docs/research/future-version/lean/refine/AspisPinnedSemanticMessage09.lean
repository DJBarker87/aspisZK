import AspisPinnedSemanticRow09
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
def sem09MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem09Header_bytes : header 9 = octets [0,0,0,0,0] := by rfl
def sem09ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem09ExpandedBytesAtom000_length : sem09ExpandedBytesAtom000.length = 5 := by rfl
def sem09ExpandedBytesAtom001 : Bytes := octets []
theorem sem09ExpandedBytesAtom001_length : sem09ExpandedBytesAtom001.length = 0 := by rfl
def sem09ExpandedBytes : Bytes := sem09ExpandedBytesAtom000 ++ (sem09ExpandedBytesAtom001)
def sem09ExpandedBytesRight : Bytes := sem09ExpandedBytesAtom000
theorem sem09ExpandedBytesRight_source : sem09MessageBytes = sem09ExpandedBytesRight := by rfl
attribute [local irreducible] sem09ExpandedBytesAtom000 sem09ExpandedBytesAtom001
theorem sem09ExpandedBytesCell000 : slice sem09ExpandedBytes 0 64 = slice sem09ExpandedBytesRight 0 64 := by
  simp only [slice, sem09ExpandedBytes, sem09ExpandedBytesRight, sem09ExpandedBytesAtom000, sem09ExpandedBytesAtom001, sem09ExpandedBytesAtom000_length, sem09ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem09ExpandedBytes_eq : sem09ExpandedBytes = sem09MessageBytes := by
  rw [sem09ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem09ExpandedBytes, sem09ExpandedBytesAtom000_length, sem09ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem09ExpandedBytesRight, sem09ExpandedBytesAtom000_length, sem09ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem09ExpandedBytesCell000
attribute [local irreducible] sem09Physical sem09MessageBytes
theorem sem09Logical_bytes : sem09Logical = sem09MessageBytes := by
  rw [sem09Logical, sem09Header_bytes]
  rw [sem09Physical]
  with_unfolding_all exact sem09ExpandedBytes_eq
theorem sem09Logical_length : sem09Logical.length = 5 := by
  rw [sem09Logical_bytes]
  simp only [sem09MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem09Logical_bytes
end AspisRefine.Pinned
