import AspisPinnedSemanticRow08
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
def sem08MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem08Header_bytes : header 8 = octets [0,0,0,0,0] := by rfl
def sem08ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem08ExpandedBytesAtom000_length : sem08ExpandedBytesAtom000.length = 5 := by rfl
def sem08ExpandedBytesAtom001 : Bytes := octets []
theorem sem08ExpandedBytesAtom001_length : sem08ExpandedBytesAtom001.length = 0 := by rfl
def sem08ExpandedBytes : Bytes := sem08ExpandedBytesAtom000 ++ (sem08ExpandedBytesAtom001)
def sem08ExpandedBytesRight : Bytes := sem08ExpandedBytesAtom000
theorem sem08ExpandedBytesRight_source : sem08MessageBytes = sem08ExpandedBytesRight := by rfl
attribute [local irreducible] sem08ExpandedBytesAtom000 sem08ExpandedBytesAtom001
theorem sem08ExpandedBytesCell000 : slice sem08ExpandedBytes 0 64 = slice sem08ExpandedBytesRight 0 64 := by
  simp only [slice, sem08ExpandedBytes, sem08ExpandedBytesRight, sem08ExpandedBytesAtom000, sem08ExpandedBytesAtom001, sem08ExpandedBytesAtom000_length, sem08ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem08ExpandedBytes_eq : sem08ExpandedBytes = sem08MessageBytes := by
  rw [sem08ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem08ExpandedBytes, sem08ExpandedBytesAtom000_length, sem08ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem08ExpandedBytesRight, sem08ExpandedBytesAtom000_length, sem08ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem08ExpandedBytesCell000
attribute [local irreducible] sem08Physical sem08MessageBytes
theorem sem08Logical_bytes : sem08Logical = sem08MessageBytes := by
  rw [sem08Logical, sem08Header_bytes]
  rw [sem08Physical]
  with_unfolding_all exact sem08ExpandedBytes_eq
theorem sem08Logical_length : sem08Logical.length = 5 := by
  rw [sem08Logical_bytes]
  simp only [sem08MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem08Logical_bytes
end AspisRefine.Pinned
