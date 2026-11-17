import AspisPinnedSemanticRow02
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
def sem02MessageBytes : Bytes := octets [1,32,0,0,0,107,89,76,24,186,198,156,47,16,46,181,8,77,176,232,40,219,76,189,70,83,165,33,238,179,38,15,94,46,254,199,112]
theorem sem02Header_bytes : header 2 = octets [1,32,0,0,0] := by rfl
def sem02ExpandedBytesAtom000 : Bytes := octets [1,32,0,0,0]
theorem sem02ExpandedBytesAtom000_length : sem02ExpandedBytesAtom000.length = 5 := by rfl
def sem02ExpandedBytesAtom001 : Bytes := octets [107,89,76,24,186,198,156,47,16,46,181,8,77,176,232,40,219,76,189,70,83,165,33,238,179,38,15,94,46,254,199,112]
theorem sem02ExpandedBytesAtom001_length : sem02ExpandedBytesAtom001.length = 32 := by rfl
def sem02ExpandedBytesAtom002 : Bytes := octets [1,32,0,0,0,107,89,76,24,186,198,156,47,16,46,181,8,77,176,232,40,219,76,189,70,83,165,33,238,179,38,15,94,46,254,199,112]
theorem sem02ExpandedBytesAtom002_length : sem02ExpandedBytesAtom002.length = 37 := by rfl
def sem02ExpandedBytes : Bytes := sem02ExpandedBytesAtom000 ++ (sem02ExpandedBytesAtom001)
def sem02ExpandedBytesRight : Bytes := sem02ExpandedBytesAtom002
theorem sem02ExpandedBytesRight_source : sem02MessageBytes = sem02ExpandedBytesRight := by rfl
attribute [local irreducible] sem02ExpandedBytesAtom000 sem02ExpandedBytesAtom001 sem02ExpandedBytesAtom002
theorem sem02ExpandedBytesCell000 : slice sem02ExpandedBytes 0 64 = slice sem02ExpandedBytesRight 0 64 := by
  simp only [slice, sem02ExpandedBytes, sem02ExpandedBytesRight, sem02ExpandedBytesAtom000, sem02ExpandedBytesAtom001, sem02ExpandedBytesAtom002, sem02ExpandedBytesAtom000_length, sem02ExpandedBytesAtom001_length, sem02ExpandedBytesAtom002_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem02ExpandedBytes_eq : sem02ExpandedBytes = sem02MessageBytes := by
  rw [sem02ExpandedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [sem02ExpandedBytes, sem02ExpandedBytesAtom000_length, sem02ExpandedBytesAtom001_length, sem02ExpandedBytesAtom002_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [sem02ExpandedBytesRight, sem02ExpandedBytesAtom000_length, sem02ExpandedBytesAtom001_length, sem02ExpandedBytesAtom002_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact sem02ExpandedBytesCell000
attribute [local irreducible] sem02Physical sem02MessageBytes sem02Part00
theorem sem02Logical_bytes : sem02Logical = sem02MessageBytes := by
  rw [sem02Logical, sem02Header_bytes]
  rw [sem02Physical]
  unfold sem02Part00
  with_unfolding_all exact sem02ExpandedBytes_eq
theorem sem02Logical_length : sem02Logical.length = 37 := by
  rw [sem02Logical_bytes]
  simp only [sem02MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
#print axioms sem02Logical_bytes
end AspisRefine.Pinned
