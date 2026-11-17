import AspisPinnedSemanticRow04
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
def sem04MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem04Header_bytes : header 4 = octets [0,0,0,0,0] := by rfl
def sem04ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem04ExpandedBytesAtom000_length : sem04ExpandedBytesAtom000.length = 5 := by rfl
def sem04ExpandedBytesAtom001 : Bytes := octets []
theorem sem04ExpandedBytesAtom001_length : sem04ExpandedBytesAtom001.length = 0 := by rfl
def sem04ExpandedBytes : Bytes := sem04ExpandedBytesAtom000 ++ (sem04ExpandedBytesAtom001)
def sem04ExpandedBytesRight : Bytes := sem04ExpandedBytesAtom000
theorem sem04ExpandedBytesRight_source : sem04MessageBytes = sem04ExpandedBytesRight := by rfl
attribute [local irreducible] sem04ExpandedBytesAtom000 sem04ExpandedBytesAtom001
theorem sem04ExpandedBytesCell000 : slice sem04ExpandedBytes 0 64 = slice sem04ExpandedBytesRight 0 64 := by
  simp only [slice, sem04ExpandedBytes, sem04ExpandedBytesRight, sem04ExpandedBytesAtom000, sem04ExpandedBytesAtom001, sem04ExpandedBytesAtom000_length, sem04ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem04ExpandedBytes_eq : sem04ExpandedBytes = sem04MessageBytes := by
  rw [sem04ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem04ExpandedBytes, sem04ExpandedBytesAtom000_length, sem04ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem04ExpandedBytesRight, sem04ExpandedBytesAtom000_length, sem04ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem04ExpandedBytesCell000
attribute [local irreducible] sem04Physical sem04MessageBytes
theorem sem04Logical_bytes : sem04Logical = sem04MessageBytes := by
  rw [sem04Logical, sem04Header_bytes]
  rw [sem04Physical]
  with_unfolding_all exact sem04ExpandedBytes_eq
theorem sem04Logical_length : sem04Logical.length = 5 := by
  rw [sem04Logical_bytes]
  simp only [sem04MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem04Logical_bytes
end AspisRefine.Pinned
