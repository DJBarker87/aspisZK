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
def row29Physical : Bytes := (octets [199,91,117,51,5,6,13,60,84,40,150,102,136,201,119,59,85,240,86,109,240,177,50,109,149,15,41,59,232,193,211,0,59,0,18,114,12,133,99,7,253,70,109,23,214,133,52,76,13,33,89,91,59,188,48,78,44,145,121,97,179,89,201,98,118,199,206,92,192,3,66,32,94,161,81,100,154,35,173,17,38,190,132,34,219,241,208,62,127,93,126,44,24,65,116,50,52,158,24,114,146,29,109,62,203,159,161,33,86,25,61,24,100,2,128,115,100,145,87,27,134,53,59,98,79,115,176,56] ++ octets [23,55,69,78,207,122,125,52,166,27,49,57,138,39,249,53,110,95,177,56,197,91,181,85,114,227,158,87,62,102,117,79,71,78,180,99,125,191,164,86,48,100,134,47,144,65,158,13,135,79,16,19,16,202,192,89,59,109,160,64,37,32,137,22,14,179,178,58,110,151,146,18,11,113,20,39,248,219,233,116,140,105,82,50,13,102,162,7,119,255,116,95,142,145,127,46])
theorem row29Physical_length : row29Physical.length = 224 := by
  simp only [row29Physical, List.length_append, octets_length, List.length_cons, List.length_nil]
def row29ReadBytesAtom000 : Bytes := octets [199,91,117,51,5,6,13,60,84,40,150,102,136,201,119,59,85,240,86,109,240,177,50,109,149,15,41,59,232,193,211,0,59,0,18,114,12,133,99,7,253,70,109,23,214,133,52,76,13,33,89,91,59,188,48,78,44,145,121,97,179,89,201,98,118,199,206,92,192,3,66,32,94,161,81,100,154,35,173,17,38,190,132,34,219,241,208,62,127,93,126,44,24,65,116,50,52,158,24,114,146,29,109,62,203,159,161,33,86,25,61,24,100,2,128,115,100,145,87,27,134,53,59,98,79,115,176,56]
theorem row29ReadBytesAtom000_length : row29ReadBytesAtom000.length = 128 := by rfl
def row29ReadBytesAtom001 : Bytes := octets [23,55,69,78,207,122,125,52,166,27,49,57,138,39,249,53,110,95,177,56,197,91,181,85,114,227,158,87,62,102,117,79,71,78,180,99,125,191,164,86,48,100,134,47,144,65,158,13,135,79,16,19,16,202,192,89,59,109,160,64,37,32,137,22,14,179,178,58,110,151,146,18,11,113,20,39,248,219,233,116,140,105,82,50,13,102,162,7,119,255,116,95,142,145,127,46]
theorem row29ReadBytesAtom001_length : row29ReadBytesAtom001.length = 96 := by rfl
def row29ReadBytes : Bytes := row29ReadBytesAtom000 ++ (row29ReadBytesAtom001)
def row29ReadBytesRight : Bytes := (row29ReadBytesAtom000 ++ row29ReadBytesAtom001)
theorem row29ReadBytesRight_source : row29Physical = row29ReadBytesRight := by rfl
attribute [local irreducible] row29ReadBytesAtom000 row29ReadBytesAtom001
theorem row29ReadBytesCell000 : slice row29ReadBytes 0 64 = slice row29ReadBytesRight 0 64 := by
  simp only [slice, row29ReadBytes, row29ReadBytesRight, row29ReadBytesAtom000, row29ReadBytesAtom000_length, row29ReadBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row29ReadBytesCell001 : slice row29ReadBytes 64 64 = slice row29ReadBytesRight 64 64 := by
  simp only [slice, row29ReadBytes, row29ReadBytesRight, row29ReadBytesAtom000, row29ReadBytesAtom000_length, row29ReadBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row29ReadBytesCell002 : slice row29ReadBytes 128 64 = slice row29ReadBytesRight 128 64 := by
  have dL0 : row29ReadBytesAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [row29ReadBytesAtom000_length] <;> omega)
  have dR0 : row29ReadBytesAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [row29ReadBytesAtom000_length] <;> omega)
  simp only [slice, row29ReadBytes, row29ReadBytesRight, row29ReadBytesAtom001, row29ReadBytesAtom000_length, row29ReadBytesAtom001_length, dL0, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row29ReadBytesCell003 : slice row29ReadBytes 192 64 = slice row29ReadBytesRight 192 64 := by
  have dL0 : row29ReadBytesAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [row29ReadBytesAtom000_length] <;> omega)
  have dR0 : row29ReadBytesAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [row29ReadBytesAtom000_length] <;> omega)
  simp only [slice, row29ReadBytes, row29ReadBytesRight, row29ReadBytesAtom001, row29ReadBytesAtom000_length, row29ReadBytesAtom001_length, dL0, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row29ReadBytes_eq : row29ReadBytes = row29Physical := by
  rw [row29ReadBytesRight_source]
  apply eq_from_slices 4 64 _ _ (by simp only [row29ReadBytes, row29ReadBytesAtom000_length, row29ReadBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [row29ReadBytesRight, row29ReadBytesAtom000_length, row29ReadBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact row29ReadBytesCell000
  · exact row29ReadBytesCell001
  · exact row29ReadBytesCell002
  · exact row29ReadBytesCell003
theorem row29StoredPart0 : slice proofBytes 7527 128 = octets [199,91,117,51,5,6,13,60,84,40,150,102,136,201,119,59,85,240,86,109,240,177,50,109,149,15,41,59,232,193,211,0,59,0,18,114,12,133,99,7,253,70,109,23,214,133,52,76,13,33,89,91,59,188,48,78,44,145,121,97,179,89,201,98,118,199,206,92,192,3,66,32,94,161,81,100,154,35,173,17,38,190,132,34,219,241,208,62,127,93,126,44,24,65,116,50,52,158,24,114,146,29,109,62,203,159,161,33,86,25,61,24,100,2,128,115,100,145,87,27,134,53,59,98,79,115,176,56] := by
  rw [← slice_slice proofBytes 7216 1024 311 128 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row29StoredPart1 : slice proofBytes 7655 96 = octets [23,55,69,78,207,122,125,52,166,27,49,57,138,39,249,53,110,95,177,56,197,91,181,85,114,227,158,87,62,102,117,79,71,78,180,99,125,191,164,86,48,100,134,47,144,65,158,13,135,79,16,19,16,202,192,89,59,109,160,64,37,32,137,22,14,179,178,58,110,151,146,18,11,113,20,39,248,219,233,116,140,105,82,50,13,102,162,7,119,255,116,95,142,145,127,46] := by
  rw [← slice_slice proofBytes 7216 1024 439 96 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row29Physical_read : slice proofBytes 7527 224 = row29Physical := by
  rw [slice_join proofBytes 7527 128 96]
  rw [row29StoredPart0, row29StoredPart1]
  all_goals with_unfolding_all exact row29ReadBytes_eq
def row29MessageBytes : Bytes := (octets [224,0,0,0,199,91,117,51,5,6,13,60,84,40,150,102,136,201,119,59,85,240,86,109,240,177,50,109,149,15,41,59,232,193,211,0,59,0,18,114,12,133,99,7,253,70,109,23,214,133,52,76,13,33,89,91,59,188,48,78,44,145,121,97,179,89,201,98,118,199,206,92,192,3,66,32,94,161,81,100,154,35,173,17,38,190,132,34,219,241,208,62,127,93,126,44,24,65,116,50,52,158,24,114,146,29,109,62,203,159,161,33,86,25,61,24,100,2,128,115,100,145,87,27,134,53,59,98] ++ octets [79,115,176,56,23,55,69,78,207,122,125,52,166,27,49,57,138,39,249,53,110,95,177,56,197,91,181,85,114,227,158,87,62,102,117,79,71,78,180,99,125,191,164,86,48,100,134,47,144,65,158,13,135,79,16,19,16,202,192,89,59,109,160,64,37,32,137,22,14,179,178,58,110,151,146,18,11,113,20,39,248,219,233,116,140,105,82,50,13,102,162,7,119,255,116,95,142,145,127,46])
theorem row29Message_length : row29MessageBytes.length = 228 := by
  simp only [row29MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
def row29FramedBytesAtom000 : Bytes := octets [224,0,0,0]
theorem row29FramedBytesAtom000_length : row29FramedBytesAtom000.length = 4 := by rfl
def row29FramedBytesAtom001 : Bytes := octets [199,91,117,51,5,6,13,60,84,40,150,102,136,201,119,59,85,240,86,109,240,177,50,109,149,15,41,59,232,193,211,0,59,0,18,114,12,133,99,7,253,70,109,23,214,133,52,76,13,33,89,91,59,188,48,78,44,145,121,97,179,89,201,98,118,199,206,92,192,3,66,32,94,161,81,100,154,35,173,17,38,190,132,34,219,241,208,62,127,93,126,44,24,65,116,50,52,158,24,114,146,29,109,62,203,159,161,33,86,25,61,24,100,2,128,115,100,145,87,27,134,53,59,98,79,115,176,56]
theorem row29FramedBytesAtom001_length : row29FramedBytesAtom001.length = 128 := by rfl
def row29FramedBytesAtom002 : Bytes := octets [23,55,69,78,207,122,125,52,166,27,49,57,138,39,249,53,110,95,177,56,197,91,181,85,114,227,158,87,62,102,117,79,71,78,180,99,125,191,164,86,48,100,134,47,144,65,158,13,135,79,16,19,16,202,192,89,59,109,160,64,37,32,137,22,14,179,178,58,110,151,146,18,11,113,20,39,248,219,233,116,140,105,82,50,13,102,162,7,119,255,116,95,142,145,127,46]
theorem row29FramedBytesAtom002_length : row29FramedBytesAtom002.length = 96 := by rfl
def row29FramedBytesAtom003 : Bytes := octets [224,0,0,0,199,91,117,51,5,6,13,60,84,40,150,102,136,201,119,59,85,240,86,109,240,177,50,109,149,15,41,59,232,193,211,0,59,0,18,114,12,133,99,7,253,70,109,23,214,133,52,76,13,33,89,91,59,188,48,78,44,145,121,97,179,89,201,98,118,199,206,92,192,3,66,32,94,161,81,100,154,35,173,17,38,190,132,34,219,241,208,62,127,93,126,44,24,65,116,50,52,158,24,114,146,29,109,62,203,159,161,33,86,25,61,24,100,2,128,115,100,145,87,27,134,53,59,98]
theorem row29FramedBytesAtom003_length : row29FramedBytesAtom003.length = 128 := by rfl
def row29FramedBytesAtom004 : Bytes := octets [79,115,176,56,23,55,69,78,207,122,125,52,166,27,49,57,138,39,249,53,110,95,177,56,197,91,181,85,114,227,158,87,62,102,117,79,71,78,180,99,125,191,164,86,48,100,134,47,144,65,158,13,135,79,16,19,16,202,192,89,59,109,160,64,37,32,137,22,14,179,178,58,110,151,146,18,11,113,20,39,248,219,233,116,140,105,82,50,13,102,162,7,119,255,116,95,142,145,127,46]
theorem row29FramedBytesAtom004_length : row29FramedBytesAtom004.length = 100 := by rfl
def row29FramedBytes : Bytes := row29FramedBytesAtom000 ++ ((row29FramedBytesAtom001 ++ row29FramedBytesAtom002))
def row29FramedBytesRight : Bytes := (row29FramedBytesAtom003 ++ row29FramedBytesAtom004)
theorem row29FramedBytesRight_source : row29MessageBytes = row29FramedBytesRight := by rfl
attribute [local irreducible] row29FramedBytesAtom000 row29FramedBytesAtom001 row29FramedBytesAtom002 row29FramedBytesAtom003 row29FramedBytesAtom004
theorem row29FramedBytesCell000 : slice row29FramedBytes 0 64 = slice row29FramedBytesRight 0 64 := by
  simp only [slice, row29FramedBytes, row29FramedBytesRight, row29FramedBytesAtom000, row29FramedBytesAtom001, row29FramedBytesAtom003, row29FramedBytesAtom000_length, row29FramedBytesAtom001_length, row29FramedBytesAtom002_length, row29FramedBytesAtom003_length, row29FramedBytesAtom004_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row29FramedBytesCell001 : slice row29FramedBytes 64 64 = slice row29FramedBytesRight 64 64 := by
  have dL0 : row29FramedBytesAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [row29FramedBytesAtom000_length] <;> omega)
  simp only [slice, row29FramedBytes, row29FramedBytesRight, row29FramedBytesAtom001, row29FramedBytesAtom003, row29FramedBytesAtom000_length, row29FramedBytesAtom001_length, row29FramedBytesAtom002_length, row29FramedBytesAtom003_length, row29FramedBytesAtom004_length, dL0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row29FramedBytesCell002 : slice row29FramedBytes 128 64 = slice row29FramedBytesRight 128 64 := by
  have dL0 : row29FramedBytesAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [row29FramedBytesAtom000_length] <;> omega)
  have dR0 : row29FramedBytesAtom003.drop 128 = [] := List.drop_eq_nil_of_le (by rw [row29FramedBytesAtom003_length] <;> omega)
  simp only [slice, row29FramedBytes, row29FramedBytesRight, row29FramedBytesAtom001, row29FramedBytesAtom002, row29FramedBytesAtom004, row29FramedBytesAtom000_length, row29FramedBytesAtom001_length, row29FramedBytesAtom002_length, row29FramedBytesAtom003_length, row29FramedBytesAtom004_length, dL0, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row29FramedBytesCell003 : slice row29FramedBytes 192 64 = slice row29FramedBytesRight 192 64 := by
  have dL0 : row29FramedBytesAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [row29FramedBytesAtom000_length] <;> omega)
  have dL1 : row29FramedBytesAtom001.drop 188 = [] := List.drop_eq_nil_of_le (by rw [row29FramedBytesAtom001_length] <;> omega)
  have dR0 : row29FramedBytesAtom003.drop 192 = [] := List.drop_eq_nil_of_le (by rw [row29FramedBytesAtom003_length] <;> omega)
  simp only [slice, row29FramedBytes, row29FramedBytesRight, row29FramedBytesAtom002, row29FramedBytesAtom004, row29FramedBytesAtom000_length, row29FramedBytesAtom001_length, row29FramedBytesAtom002_length, row29FramedBytesAtom003_length, row29FramedBytesAtom004_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row29FramedBytes_eq : row29FramedBytes = row29MessageBytes := by
  rw [row29FramedBytesRight_source]
  apply eq_from_slices 4 64 _ _ (by simp only [row29FramedBytes, row29FramedBytesAtom000_length, row29FramedBytesAtom001_length, row29FramedBytesAtom002_length, row29FramedBytesAtom003_length, row29FramedBytesAtom004_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [row29FramedBytesRight, row29FramedBytesAtom000_length, row29FramedBytesAtom001_length, row29FramedBytesAtom002_length, row29FramedBytesAtom003_length, row29FramedBytesAtom004_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact row29FramedBytesCell000
  · exact row29FramedBytesCell001
  · exact row29FramedBytesCell002
  · exact row29FramedBytesCell003
theorem row29Model_bytes : rowBytes pinnedParsed 29 = row29MessageBytes := by
  change framed (slice proofBytes 7527 224) = _
  rw [row29Physical_read]
  unfold framed
  rw [row29Physical_length]
  unfold row29Physical
  have hdr : le32 224 = octets [224,0,0,0] := by rfl
  rw [hdr]
  with_unfolding_all exact row29FramedBytes_eq
#print axioms row29Model_bytes
end AspisRefine.Pinned
