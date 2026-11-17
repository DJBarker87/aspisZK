import AspisPinnedSemanticRow00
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
def sem00MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem00Header_bytes : header 0 = octets [0,0,0,0,0] := by rfl
def sem00ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem00ExpandedBytesAtom000_length : sem00ExpandedBytesAtom000.length = 5 := by rfl
def sem00ExpandedBytesAtom001 : Bytes := octets []
theorem sem00ExpandedBytesAtom001_length : sem00ExpandedBytesAtom001.length = 0 := by rfl
def sem00ExpandedBytes : Bytes := sem00ExpandedBytesAtom000 ++ (sem00ExpandedBytesAtom001)
def sem00ExpandedBytesRight : Bytes := sem00ExpandedBytesAtom000
theorem sem00ExpandedBytesRight_source : sem00MessageBytes = sem00ExpandedBytesRight := by rfl
attribute [local irreducible] sem00ExpandedBytesAtom000 sem00ExpandedBytesAtom001
theorem sem00ExpandedBytesCell000 : slice sem00ExpandedBytes 0 64 = slice sem00ExpandedBytesRight 0 64 := by
  simp only [slice, sem00ExpandedBytes, sem00ExpandedBytesRight, sem00ExpandedBytesAtom000, sem00ExpandedBytesAtom001, sem00ExpandedBytesAtom000_length, sem00ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem00ExpandedBytes_eq : sem00ExpandedBytes = sem00MessageBytes := by
  rw [sem00ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem00ExpandedBytes, sem00ExpandedBytesAtom000_length, sem00ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem00ExpandedBytesRight, sem00ExpandedBytesAtom000_length, sem00ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem00ExpandedBytesCell000
attribute [local irreducible] sem00Physical sem00MessageBytes
theorem sem00Logical_bytes : sem00Logical = sem00MessageBytes := by
  rw [sem00Logical, sem00Header_bytes]
  rw [sem00Physical]
  with_unfolding_all exact sem00ExpandedBytes_eq
theorem sem00Logical_length : sem00Logical.length = 5 := by
  rw [sem00Logical_bytes]
  simp only [sem00MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem00Logical_bytes
end AspisRefine.Pinned
