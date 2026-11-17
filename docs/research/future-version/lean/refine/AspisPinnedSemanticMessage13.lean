import AspisPinnedSemanticRow13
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
def sem13MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem13Header_bytes : header 13 = octets [0,0,0,0,0] := by rfl
def sem13ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem13ExpandedBytesAtom000_length : sem13ExpandedBytesAtom000.length = 5 := by rfl
def sem13ExpandedBytesAtom001 : Bytes := octets []
theorem sem13ExpandedBytesAtom001_length : sem13ExpandedBytesAtom001.length = 0 := by rfl
def sem13ExpandedBytes : Bytes := sem13ExpandedBytesAtom000 ++ (sem13ExpandedBytesAtom001)
def sem13ExpandedBytesRight : Bytes := sem13ExpandedBytesAtom000
theorem sem13ExpandedBytesRight_source : sem13MessageBytes = sem13ExpandedBytesRight := by rfl
attribute [local irreducible] sem13ExpandedBytesAtom000 sem13ExpandedBytesAtom001
theorem sem13ExpandedBytesCell000 : slice sem13ExpandedBytes 0 64 = slice sem13ExpandedBytesRight 0 64 := by
  simp only [slice, sem13ExpandedBytes, sem13ExpandedBytesRight, sem13ExpandedBytesAtom000, sem13ExpandedBytesAtom001, sem13ExpandedBytesAtom000_length, sem13ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem13ExpandedBytes_eq : sem13ExpandedBytes = sem13MessageBytes := by
  rw [sem13ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem13ExpandedBytes, sem13ExpandedBytesAtom000_length, sem13ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem13ExpandedBytesRight, sem13ExpandedBytesAtom000_length, sem13ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem13ExpandedBytesCell000
attribute [local irreducible] sem13Physical sem13MessageBytes
theorem sem13Logical_bytes : sem13Logical = sem13MessageBytes := by
  rw [sem13Logical, sem13Header_bytes]
  rw [sem13Physical]
  with_unfolding_all exact sem13ExpandedBytes_eq
theorem sem13Logical_length : sem13Logical.length = 5 := by
  rw [sem13Logical_bytes]
  simp only [sem13MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem13Logical_bytes
end AspisRefine.Pinned
