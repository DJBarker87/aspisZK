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
def row30Physical : Bytes := (octets [187,93,190,244,79,27,222,234,110,47,124,152,176,53,211,3,235,169,162,94,170,24,181,178,45,75,243,251,163,229,24,194,101,123,126,68,52,114,60,59,121,107,216,76,191,178,140,17,130,114,162,65,4,217,183,68,20,5,26,86,47,229,51,40,84,215,176,38,254,109,191,5,3,232,159,37,216,169,15,70,202,17,162,47,95,219,87,30,144,52,196,93,219,92,206,20,72,74,205,78,247,121,62,80,171,70,37,81,247,20,103,73,121,136,74,114,82,128,184,76,64,190,220,6,142,198,88,0] ++ octets [214,10,232,38,155,83,174,56,202,195,81,79,90,79,117,7,173,92,131,90,99,220,205,119,121,184,103,97,58,145,131,117,136,191,28,60,146,221,76,5,208,194,122,106,215,85,218,80,161,230,16,67,44,76,239,23,169,162,73,103,55,177,54,10,244,173,69,63,47,216,255,96,55,36,219,125,230,165,231,98,140,223,48,77,252,181,160,123,162,76,7,24,201,19,68,57,108,49,155,75,128,154,27,75,89,105,90,78,183,178,250,60,115,205,241,31,4,129,146,31,78,34,30,103,33,246,158,91])
theorem row30Physical_length : row30Physical.length = 256 := by
  simp only [row30Physical, List.length_append, octets_length, List.length_cons, List.length_nil]
def row30ReadBytesAtom000 : Bytes := octets [187,93,190,244,79,27,222,234,110,47,124,152,176,53,211,3,235,169,162,94,170,24,181,178,45,75,243,251,163,229,24,194,101,123,126,68,52,114,60,59,121,107,216,76,191,178,140,17,130,114,162,65,4,217,183,68,20,5,26,86,47,229,51,40,84,215,176,38,254,109,191,5,3,232,159,37,216,169,15,70,202,17,162,47,95,219,87,30,144,52,196,93,219,92,206,20,72,74,205,78,247,121,62,80,171,70,37,81,247,20,103,73,121,136,74,114,82,128,184,76,64,190,220,6,142,198,88,0]
theorem row30ReadBytesAtom000_length : row30ReadBytesAtom000.length = 128 := by rfl
def row30ReadBytesAtom001 : Bytes := octets [214,10,232,38,155,83,174,56,202,195,81,79,90,79,117,7,173,92,131,90,99,220,205,119,121,184,103,97,58,145,131,117,136,191,28,60,146,221,76,5,208,194,122,106,215,85,218,80,161,230,16,67,44,76,239,23,169,162,73,103,55,177,54,10,244,173,69,63,47,216,255,96,55,36,219,125,230,165,231,98,140,223,48,77,252,181,160,123,162,76,7,24,201,19,68,57,108,49,155,75,128,154,27,75,89,105,90,78,183,178,250,60,115,205,241,31,4,129,146,31,78,34,30,103,33,246,158,91]
theorem row30ReadBytesAtom001_length : row30ReadBytesAtom001.length = 128 := by rfl
def row30ReadBytes : Bytes := row30ReadBytesAtom000 ++ (row30ReadBytesAtom001)
def row30ReadBytesRight : Bytes := (row30ReadBytesAtom000 ++ row30ReadBytesAtom001)
theorem row30ReadBytesRight_source : row30Physical = row30ReadBytesRight := by rfl
attribute [local irreducible] row30ReadBytesAtom000 row30ReadBytesAtom001
theorem row30ReadBytesCell000 : slice row30ReadBytes 0 64 = slice row30ReadBytesRight 0 64 := by
  simp only [slice, row30ReadBytes, row30ReadBytesRight, row30ReadBytesAtom000, row30ReadBytesAtom000_length, row30ReadBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30ReadBytesCell001 : slice row30ReadBytes 64 64 = slice row30ReadBytesRight 64 64 := by
  simp only [slice, row30ReadBytes, row30ReadBytesRight, row30ReadBytesAtom000, row30ReadBytesAtom000_length, row30ReadBytesAtom001_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30ReadBytesCell002 : slice row30ReadBytes 128 64 = slice row30ReadBytesRight 128 64 := by
  have dL0 : row30ReadBytesAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [row30ReadBytesAtom000_length] <;> omega)
  have dR0 : row30ReadBytesAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [row30ReadBytesAtom000_length] <;> omega)
  simp only [slice, row30ReadBytes, row30ReadBytesRight, row30ReadBytesAtom001, row30ReadBytesAtom000_length, row30ReadBytesAtom001_length, dL0, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30ReadBytesCell003 : slice row30ReadBytes 192 64 = slice row30ReadBytesRight 192 64 := by
  have dL0 : row30ReadBytesAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [row30ReadBytesAtom000_length] <;> omega)
  have dR0 : row30ReadBytesAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [row30ReadBytesAtom000_length] <;> omega)
  simp only [slice, row30ReadBytes, row30ReadBytesRight, row30ReadBytesAtom001, row30ReadBytesAtom000_length, row30ReadBytesAtom001_length, dL0, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30ReadBytes_eq : row30ReadBytes = row30Physical := by
  rw [row30ReadBytesRight_source]
  apply eq_from_slices 4 64 _ _ (by simp only [row30ReadBytes, row30ReadBytesAtom000_length, row30ReadBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [row30ReadBytesRight, row30ReadBytesAtom000_length, row30ReadBytesAtom001_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact row30ReadBytesCell000
  · exact row30ReadBytesCell001
  · exact row30ReadBytesCell002
  · exact row30ReadBytesCell003
theorem row30StoredPart0 : slice proofBytes 7751 128 = octets [187,93,190,244,79,27,222,234,110,47,124,152,176,53,211,3,235,169,162,94,170,24,181,178,45,75,243,251,163,229,24,194,101,123,126,68,52,114,60,59,121,107,216,76,191,178,140,17,130,114,162,65,4,217,183,68,20,5,26,86,47,229,51,40,84,215,176,38,254,109,191,5,3,232,159,37,216,169,15,70,202,17,162,47,95,219,87,30,144,52,196,93,219,92,206,20,72,74,205,78,247,121,62,80,171,70,37,81,247,20,103,73,121,136,74,114,82,128,184,76,64,190,220,6,142,198,88,0] := by
  rw [← slice_slice proofBytes 7216 1024 535 128 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30StoredPart1 : slice proofBytes 7879 128 = octets [214,10,232,38,155,83,174,56,202,195,81,79,90,79,117,7,173,92,131,90,99,220,205,119,121,184,103,97,58,145,131,117,136,191,28,60,146,221,76,5,208,194,122,106,215,85,218,80,161,230,16,67,44,76,239,23,169,162,73,103,55,177,54,10,244,173,69,63,47,216,255,96,55,36,219,125,230,165,231,98,140,223,48,77,252,181,160,123,162,76,7,24,201,19,68,57,108,49,155,75,128,154,27,75,89,105,90,78,183,178,250,60,115,205,241,31,4,129,146,31,78,34,30,103,33,246,158,91] := by
  rw [← slice_slice proofBytes 7216 1024 663 128 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30Physical_read : slice proofBytes 7751 256 = row30Physical := by
  rw [slice_join proofBytes 7751 128 128]
  rw [row30StoredPart0, row30StoredPart1]
  all_goals with_unfolding_all exact row30ReadBytes_eq
def row30MessageBytes : Bytes := (octets [0,1,0,0,187,93,190,244,79,27,222,234,110,47,124,152,176,53,211,3,235,169,162,94,170,24,181,178,45,75,243,251,163,229,24,194,101,123,126,68,52,114,60,59,121,107,216,76,191,178,140,17,130,114,162,65,4,217,183,68,20,5,26,86,47,229,51,40,84,215,176,38,254,109,191,5,3,232,159,37,216,169,15,70,202,17,162,47,95,219,87,30,144,52,196,93,219,92,206,20,72,74,205,78,247,121,62,80,171,70,37,81,247,20,103,73,121,136,74,114,82,128,184,76,64,190,220,6] ++ octets [142,198,88,0,214,10,232,38,155,83,174,56,202,195,81,79,90,79,117,7,173,92,131,90,99,220,205,119,121,184,103,97,58,145,131,117,136,191,28,60,146,221,76,5,208,194,122,106,215,85,218,80,161,230,16,67,44,76,239,23,169,162,73,103,55,177,54,10,244,173,69,63,47,216,255,96,55,36,219,125,230,165,231,98,140,223,48,77,252,181,160,123,162,76,7,24,201,19,68,57,108,49,155,75,128,154,27,75,89,105,90,78,183,178,250,60,115,205,241,31,4,129,146,31,78,34,30,103] ++ octets [33,246,158,91])
theorem row30Message_length : row30MessageBytes.length = 260 := by
  simp only [row30MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil]
def row30FramedBytesAtom000 : Bytes := octets [0,1,0,0]
theorem row30FramedBytesAtom000_length : row30FramedBytesAtom000.length = 4 := by rfl
def row30FramedBytesAtom001 : Bytes := octets [187,93,190,244,79,27,222,234,110,47,124,152,176,53,211,3,235,169,162,94,170,24,181,178,45,75,243,251,163,229,24,194,101,123,126,68,52,114,60,59,121,107,216,76,191,178,140,17,130,114,162,65,4,217,183,68,20,5,26,86,47,229,51,40,84,215,176,38,254,109,191,5,3,232,159,37,216,169,15,70,202,17,162,47,95,219,87,30,144,52,196,93,219,92,206,20,72,74,205,78,247,121,62,80,171,70,37,81,247,20,103,73,121,136,74,114,82,128,184,76,64,190,220,6,142,198,88,0]
theorem row30FramedBytesAtom001_length : row30FramedBytesAtom001.length = 128 := by rfl
def row30FramedBytesAtom002 : Bytes := octets [214,10,232,38,155,83,174,56,202,195,81,79,90,79,117,7,173,92,131,90,99,220,205,119,121,184,103,97,58,145,131,117,136,191,28,60,146,221,76,5,208,194,122,106,215,85,218,80,161,230,16,67,44,76,239,23,169,162,73,103,55,177,54,10,244,173,69,63,47,216,255,96,55,36,219,125,230,165,231,98,140,223,48,77,252,181,160,123,162,76,7,24,201,19,68,57,108,49,155,75,128,154,27,75,89,105,90,78,183,178,250,60,115,205,241,31,4,129,146,31,78,34,30,103,33,246,158,91]
theorem row30FramedBytesAtom002_length : row30FramedBytesAtom002.length = 128 := by rfl
def row30FramedBytesAtom003 : Bytes := octets [0,1,0,0,187,93,190,244,79,27,222,234,110,47,124,152,176,53,211,3,235,169,162,94,170,24,181,178,45,75,243,251,163,229,24,194,101,123,126,68,52,114,60,59,121,107,216,76,191,178,140,17,130,114,162,65,4,217,183,68,20,5,26,86,47,229,51,40,84,215,176,38,254,109,191,5,3,232,159,37,216,169,15,70,202,17,162,47,95,219,87,30,144,52,196,93,219,92,206,20,72,74,205,78,247,121,62,80,171,70,37,81,247,20,103,73,121,136,74,114,82,128,184,76,64,190,220,6]
theorem row30FramedBytesAtom003_length : row30FramedBytesAtom003.length = 128 := by rfl
def row30FramedBytesAtom004 : Bytes := octets [142,198,88,0,214,10,232,38,155,83,174,56,202,195,81,79,90,79,117,7,173,92,131,90,99,220,205,119,121,184,103,97,58,145,131,117,136,191,28,60,146,221,76,5,208,194,122,106,215,85,218,80,161,230,16,67,44,76,239,23,169,162,73,103,55,177,54,10,244,173,69,63,47,216,255,96,55,36,219,125,230,165,231,98,140,223,48,77,252,181,160,123,162,76,7,24,201,19,68,57,108,49,155,75,128,154,27,75,89,105,90,78,183,178,250,60,115,205,241,31,4,129,146,31,78,34,30,103]
theorem row30FramedBytesAtom004_length : row30FramedBytesAtom004.length = 128 := by rfl
def row30FramedBytesAtom005 : Bytes := octets [33,246,158,91]
theorem row30FramedBytesAtom005_length : row30FramedBytesAtom005.length = 4 := by rfl
def row30FramedBytes : Bytes := row30FramedBytesAtom000 ++ ((row30FramedBytesAtom001 ++ row30FramedBytesAtom002))
def row30FramedBytesRight : Bytes := (row30FramedBytesAtom003 ++ row30FramedBytesAtom004 ++ row30FramedBytesAtom005)
theorem row30FramedBytesRight_source : row30MessageBytes = row30FramedBytesRight := by rfl
attribute [local irreducible] row30FramedBytesAtom000 row30FramedBytesAtom001 row30FramedBytesAtom002 row30FramedBytesAtom003 row30FramedBytesAtom004 row30FramedBytesAtom005
theorem row30FramedBytesCell000 : slice row30FramedBytes 0 64 = slice row30FramedBytesRight 0 64 := by
  simp only [slice, row30FramedBytes, row30FramedBytesRight, row30FramedBytesAtom000, row30FramedBytesAtom001, row30FramedBytesAtom003, row30FramedBytesAtom000_length, row30FramedBytesAtom001_length, row30FramedBytesAtom002_length, row30FramedBytesAtom003_length, row30FramedBytesAtom004_length, row30FramedBytesAtom005_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30FramedBytesCell001 : slice row30FramedBytes 64 64 = slice row30FramedBytesRight 64 64 := by
  have dL0 : row30FramedBytesAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [row30FramedBytesAtom000_length] <;> omega)
  simp only [slice, row30FramedBytes, row30FramedBytesRight, row30FramedBytesAtom001, row30FramedBytesAtom003, row30FramedBytesAtom000_length, row30FramedBytesAtom001_length, row30FramedBytesAtom002_length, row30FramedBytesAtom003_length, row30FramedBytesAtom004_length, row30FramedBytesAtom005_length, dL0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30FramedBytesCell002 : slice row30FramedBytes 128 64 = slice row30FramedBytesRight 128 64 := by
  have dL0 : row30FramedBytesAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [row30FramedBytesAtom000_length] <;> omega)
  have dR0 : row30FramedBytesAtom003.drop 128 = [] := List.drop_eq_nil_of_le (by rw [row30FramedBytesAtom003_length] <;> omega)
  simp only [slice, row30FramedBytes, row30FramedBytesRight, row30FramedBytesAtom001, row30FramedBytesAtom002, row30FramedBytesAtom004, row30FramedBytesAtom000_length, row30FramedBytesAtom001_length, row30FramedBytesAtom002_length, row30FramedBytesAtom003_length, row30FramedBytesAtom004_length, row30FramedBytesAtom005_length, dL0, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30FramedBytesCell003 : slice row30FramedBytes 192 64 = slice row30FramedBytesRight 192 64 := by
  have dL0 : row30FramedBytesAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [row30FramedBytesAtom000_length] <;> omega)
  have dL1 : row30FramedBytesAtom001.drop 188 = [] := List.drop_eq_nil_of_le (by rw [row30FramedBytesAtom001_length] <;> omega)
  have dR0 : row30FramedBytesAtom003.drop 192 = [] := List.drop_eq_nil_of_le (by rw [row30FramedBytesAtom003_length] <;> omega)
  simp only [slice, row30FramedBytes, row30FramedBytesRight, row30FramedBytesAtom002, row30FramedBytesAtom004, row30FramedBytesAtom000_length, row30FramedBytesAtom001_length, row30FramedBytesAtom002_length, row30FramedBytesAtom003_length, row30FramedBytesAtom004_length, row30FramedBytesAtom005_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30FramedBytesCell004 : slice row30FramedBytes 256 64 = slice row30FramedBytesRight 256 64 := by
  have dL0 : row30FramedBytesAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [row30FramedBytesAtom000_length] <;> omega)
  have dL1 : row30FramedBytesAtom001.drop 252 = [] := List.drop_eq_nil_of_le (by rw [row30FramedBytesAtom001_length] <;> omega)
  have dR0 : row30FramedBytesAtom003.drop 256 = [] := List.drop_eq_nil_of_le (by rw [row30FramedBytesAtom003_length] <;> omega)
  have dR1 : row30FramedBytesAtom004.drop 128 = [] := List.drop_eq_nil_of_le (by rw [row30FramedBytesAtom004_length] <;> omega)
  simp only [slice, row30FramedBytes, row30FramedBytesRight, row30FramedBytesAtom002, row30FramedBytesAtom005, row30FramedBytesAtom000_length, row30FramedBytesAtom001_length, row30FramedBytesAtom002_length, row30FramedBytesAtom003_length, row30FramedBytesAtom004_length, row30FramedBytesAtom005_length, dL0, dL1, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem row30FramedBytes_eq : row30FramedBytes = row30MessageBytes := by
  rw [row30FramedBytesRight_source]
  apply eq_from_slices 5 64 _ _ (by simp only [row30FramedBytes, row30FramedBytesAtom000_length, row30FramedBytesAtom001_length, row30FramedBytesAtom002_length, row30FramedBytesAtom003_length, row30FramedBytesAtom004_length, row30FramedBytesAtom005_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [row30FramedBytesRight, row30FramedBytesAtom000_length, row30FramedBytesAtom001_length, row30FramedBytesAtom002_length, row30FramedBytesAtom003_length, row30FramedBytesAtom004_length, row30FramedBytesAtom005_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact row30FramedBytesCell000
  · exact row30FramedBytesCell001
  · exact row30FramedBytesCell002
  · exact row30FramedBytesCell003
  · exact row30FramedBytesCell004
theorem row30Model_bytes : rowBytes pinnedParsed 30 = row30MessageBytes := by
  change framed (slice proofBytes 7751 256) = _
  rw [row30Physical_read]
  unfold framed
  rw [row30Physical_length]
  unfold row30Physical
  have hdr : le32 256 = octets [0,1,0,0] := by rfl
  rw [hdr]
  with_unfolding_all exact row30FramedBytes_eq
#print axioms row30Model_bytes
end AspisRefine.Pinned
