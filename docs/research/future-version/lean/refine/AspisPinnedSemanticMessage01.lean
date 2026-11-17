import AspisPinnedSemanticRow01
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
def sem01MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem01Header_bytes : header 1 = octets [0,0,0,0,0] := by rfl
def sem01ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem01ExpandedBytesAtom000_length : sem01ExpandedBytesAtom000.length = 5 := by rfl
def sem01ExpandedBytesAtom001 : Bytes := octets []
theorem sem01ExpandedBytesAtom001_length : sem01ExpandedBytesAtom001.length = 0 := by rfl
def sem01ExpandedBytes : Bytes := sem01ExpandedBytesAtom000 ++ (sem01ExpandedBytesAtom001)
def sem01ExpandedBytesRight : Bytes := sem01ExpandedBytesAtom000
theorem sem01ExpandedBytesRight_source : sem01MessageBytes = sem01ExpandedBytesRight := by rfl
attribute [local irreducible] sem01ExpandedBytesAtom000 sem01ExpandedBytesAtom001
theorem sem01ExpandedBytesCell000 : slice sem01ExpandedBytes 0 64 = slice sem01ExpandedBytesRight 0 64 := by
  simp only [slice, sem01ExpandedBytes, sem01ExpandedBytesRight, sem01ExpandedBytesAtom000, sem01ExpandedBytesAtom001, sem01ExpandedBytesAtom000_length, sem01ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem01ExpandedBytes_eq : sem01ExpandedBytes = sem01MessageBytes := by
  rw [sem01ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem01ExpandedBytes, sem01ExpandedBytesAtom000_length, sem01ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem01ExpandedBytesRight, sem01ExpandedBytesAtom000_length, sem01ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem01ExpandedBytesCell000
attribute [local irreducible] sem01Physical sem01MessageBytes
theorem sem01Logical_bytes : sem01Logical = sem01MessageBytes := by
  rw [sem01Logical, sem01Header_bytes]
  rw [sem01Physical]
  with_unfolding_all exact sem01ExpandedBytes_eq
theorem sem01Logical_length : sem01Logical.length = 5 := by
  rw [sem01Logical_bytes]
  simp only [sem01MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem01Logical_bytes
end AspisRefine.Pinned
