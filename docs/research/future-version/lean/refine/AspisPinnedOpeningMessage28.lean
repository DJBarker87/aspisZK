import AspisPinnedSegmentReads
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
def row28Physical : Bytes := octets [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem row28Physical_length : row28Physical.length = 32 := by
  simp only [row28Physical, List.length_append, octets_length, List.length_cons, List.length_nil]
def row28ReadBytesAtom000 : Bytes := octets [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem row28ReadBytesAtom000_length : row28ReadBytesAtom000.length = 32 := by rfl
def row28ReadBytes : Bytes := row28ReadBytesAtom000
def row28ReadBytesRight : Bytes := row28ReadBytesAtom000
theorem row28ReadBytesRight_source : row28Physical = row28ReadBytesRight := by rfl
attribute [local irreducible] row28ReadBytesAtom000
theorem row28ReadBytesCell000 : slice row28ReadBytes 0 64 = slice row28ReadBytesRight 0 64 := by
  simp only [slice, row28ReadBytes, row28ReadBytesRight, row28ReadBytesAtom000, row28ReadBytesAtom000_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row28ReadBytes_eq : row28ReadBytes = row28Physical := by
  rw [row28ReadBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [row28ReadBytes, row28ReadBytesAtom000_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [row28ReadBytesRight, row28ReadBytesAtom000_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact row28ReadBytesCell000
theorem row28StoredPart0 : slice proofBytes 7495 32 = octets [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] := by
  rw [← slice_slice proofBytes 7216 1024 279 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row28Physical_read : slice proofBytes 7495 32 = row28Physical := by
  rw [row28StoredPart0]
  all_goals with_unfolding_all exact row28ReadBytes_eq
def row28MessageBytes : Bytes := octets [32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem row28Message_length : row28MessageBytes.length = 36 := by
  simp only [row28MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
def row28FramedBytesAtom000 : Bytes := octets [32,0,0,0]
theorem row28FramedBytesAtom000_length : row28FramedBytesAtom000.length = 4 := by rfl
def row28FramedBytesAtom001 : Bytes := octets [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem row28FramedBytesAtom001_length : row28FramedBytesAtom001.length = 32 := by rfl
def row28FramedBytesAtom002 : Bytes := octets [32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem row28FramedBytesAtom002_length : row28FramedBytesAtom002.length = 36 := by rfl
def row28FramedBytes : Bytes := row28FramedBytesAtom000 ++ (row28FramedBytesAtom001)
def row28FramedBytesRight : Bytes := row28FramedBytesAtom002
theorem row28FramedBytesRight_source : row28MessageBytes = row28FramedBytesRight := by rfl
attribute [local irreducible] row28FramedBytesAtom000 row28FramedBytesAtom001 row28FramedBytesAtom002
theorem row28FramedBytesCell000 : slice row28FramedBytes 0 64 = slice row28FramedBytesRight 0 64 := by
  simp only [slice, row28FramedBytes, row28FramedBytesRight, row28FramedBytesAtom000, row28FramedBytesAtom001, row28FramedBytesAtom002, row28FramedBytesAtom000_length, row28FramedBytesAtom001_length, row28FramedBytesAtom002_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row28FramedBytes_eq : row28FramedBytes = row28MessageBytes := by
  rw [row28FramedBytesRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [row28FramedBytes, row28FramedBytesAtom000_length, row28FramedBytesAtom001_length, row28FramedBytesAtom002_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [row28FramedBytesRight, row28FramedBytesAtom000_length, row28FramedBytesAtom001_length, row28FramedBytesAtom002_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact row28FramedBytesCell000
theorem row28Model_bytes : rowBytes pinnedParsed 28 = row28MessageBytes := by
  change framed (slice proofBytes 7495 32) = _
  rw [row28Physical_read]
  unfold framed
  rw [row28Physical_length]
  unfold row28Physical
  have hdr : le32 32 = octets [32,0,0,0] := by rfl
  rw [hdr]
  with_unfolding_all exact row28FramedBytes_eq
#print axioms row28Model_bytes
end AspisRefine.Pinned
