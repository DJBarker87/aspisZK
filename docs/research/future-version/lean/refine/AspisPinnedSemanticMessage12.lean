import AspisPinnedSemanticRow12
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
def sem12MessageBytes : Bytes := octets [0,0,0,0,0]
theorem sem12Header_bytes : header 12 = octets [0,0,0,0,0] := by rfl
def sem12ExpandedBytesAtom000 : Bytes := octets [0,0,0,0,0]
theorem sem12ExpandedBytesAtom000_length : sem12ExpandedBytesAtom000.length = 5 := by rfl
def sem12ExpandedBytesAtom001 : Bytes := octets []
theorem sem12ExpandedBytesAtom001_length : sem12ExpandedBytesAtom001.length = 0 := by rfl
def sem12ExpandedBytes : Bytes := sem12ExpandedBytesAtom000 ++ (sem12ExpandedBytesAtom001)
def sem12ExpandedBytesRight : Bytes := sem12ExpandedBytesAtom000
theorem sem12ExpandedBytesRight_source : sem12MessageBytes = sem12ExpandedBytesRight := by rfl
attribute [local irreducible] sem12ExpandedBytesAtom000 sem12ExpandedBytesAtom001
theorem sem12ExpandedBytesCell000 : slice sem12ExpandedBytes 0 64 = slice sem12ExpandedBytesRight 0 64 := by
  simp only [slice, sem12ExpandedBytes, sem12ExpandedBytesRight, sem12ExpandedBytesAtom000, sem12ExpandedBytesAtom001, sem12ExpandedBytesAtom000_length, sem12ExpandedBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem12ExpandedBytes_eq : sem12ExpandedBytes = sem12MessageBytes := by
  rw [sem12ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem12ExpandedBytes, sem12ExpandedBytesAtom000_length, sem12ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem12ExpandedBytesRight, sem12ExpandedBytesAtom000_length, sem12ExpandedBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem12ExpandedBytesCell000
attribute [local irreducible] sem12Physical sem12MessageBytes
theorem sem12Logical_bytes : sem12Logical = sem12MessageBytes := by
  rw [sem12Logical, sem12Header_bytes]
  rw [sem12Physical]
  with_unfolding_all exact sem12ExpandedBytes_eq
theorem sem12Logical_length : sem12Logical.length = 5 := by
  rw [sem12Logical_bytes]
  simp only [sem12MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem12Logical_bytes
end AspisRefine.Pinned
