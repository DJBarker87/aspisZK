import AspisPinnedSemanticMessage21
import AspisPinnedSemanticParse
import AspisPinnedRecordedAnswers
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
attribute [local irreducible] semanticRows
theorem frame21Model_bytes : rowBytes pinnedParsed 21 = sem21MessageBytes := by
  change (pinnedParsed.semantic[21]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem21Logical_bytes
theorem frame21Bound : sem21MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem21MessageBytes.length ≤ 3717
  simp only [sem21MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row21Carrier : SelectedTranscriptParams.Message := ⟨sem21MessageBytes,frame21Bound⟩
theorem row21Erased : LiteralTranscript.erase (pinnedInput.proof 21) = .payload row21Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 21) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (21:Nat) ≠ 0), ite_eq_left (by omega : (21:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame21Model_bytes]
  have bounded : Messages.bounded sem21MessageBytes = row21Carrier := Subtype.ext (Messages.bounded_exact _ frame21Bound)
  rw [bounded]
  rfl
def frame21ConcreteAtom000 : Bytes := octets [25,108,157,51,146,42,32,69,198,105,187,178,106,3,198,120,166,239,162,3,74,197,133,221,187,229,89,67,42,128,5,82]
theorem frame21ConcreteAtom000_length : frame21ConcreteAtom000.length = 32 := by rfl
def frame21ConcreteAtom001 : Bytes := octets [0,181]
theorem frame21ConcreteAtom001_length : frame21ConcreteAtom001.length = 2 := by rfl
def frame21ConcreteAtom002 : Bytes := octets [2,128,3,0,0,15,130,80,23,146,46,77,83,48,42,132,122,121,186,82,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,181,246,12,117,157,208,123,3,91,41,187,60,73,96,170,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,127,107,68,169,21,244,119,127,91,31,72,210,139,89,77,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,35,154,84,29,220,5,56,9,104,97,2,94,87,179,40,0,0,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom002_length : frame21ConcreteAtom002.length = 128 := by rfl
def frame21ConcreteAtom003 : Bytes := octets [0,0,0,0,0,19,161,163,19,78,151,215,105,62,113,55,61,38,161,221,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,101,113,220,2,192,198,17,110,11,121,160,9,48,144,201,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,202,52,246,61,162,215,142,92,81,109,230,61,235,246,76,85,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,154,11,119,86,50,8,182,88,179,164,242,45,51,156,199,28,0,0,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom003_length : frame21ConcreteAtom003.length = 128 := by rfl
def frame21ConcreteAtom004 : Bytes := octets [0,0,0,0,0,74,128,0,42,250,218,43,9,106,235,248,118,18,145,107,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,1,35,92,160,192,78,100,23,163,123,40,148,217,164,120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,35,97,23,90,242,133,43,13,232,173,67,190,77,48,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66,157,227,113,25,207,237,112,58,167,235,112,237,157,187,56,0,0,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom004_length : frame21ConcreteAtom004.length = 128 := by rfl
def frame21ConcreteAtom005 : Bytes := octets [0,0,0,0,0,79,172,207,15,255,152,28,116,212,22,232,3,172,252,151,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,208,61,3,9,236,42,101,68,208,25,198,69,144,6,0,68,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,243,59,250,113,75,178,73,49,118,51,90,66,20,105,190,90,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,174,24,2,75,19,113,32,25,248,108,118,87,137,203,108,58,0,0,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom005_length : frame21ConcreteAtom005.length = 128 := by rfl
def frame21ConcreteAtom006 : Bytes := octets [0,0,0,0,0,190,171,53,68,192,1,237,102,1,5,106,13,218,179,105,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,202,53,240,48,115,217,35,76,134,40,39,48,2,139,115,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,218,76,84,59,101,136,100,42,243,102,177,105,193,240,52,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,217,76,189,3,133,129,144,41,112,1,254,126,120,135,240,87,0,0,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom006_length : frame21ConcreteAtom006.length = 128 := by rfl
def frame21ConcreteAtom007 : Bytes := octets [0,0,0,0,0,84,220,63,81,129,201,41,12,222,75,242,7,156,191,152,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,82,115,27,119,215,194,2,44,160,247,25,9,143,124,219,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,165,76,129,114,64,117,110,122,7,172,118,78,118,63,147,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,178,97,175,42,142,79,28,39,15,141,227,22,167,147,31,118,0,0,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom007_length : frame21ConcreteAtom007.length = 128 := by rfl
def frame21ConcreteAtom008 : Bytes := octets [0,0,0,0,0,33,93,137,1,214,145,159,49,89,154,56,121,205,123,164,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,123,35,27,74,24,185,178,65,224,115,92,76,131,159,137,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,231,242,3,10,30,22,25,87,104,252,249,121,72,62,113,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,107,84,172,39,106,22,157,23,183,9,90,81,205,201,176,31,0,0,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom008_length : frame21ConcreteAtom008.length = 128 := by rfl
def frame21ConcreteAtom009 : Bytes := octets [0,0,0,0,0]
theorem frame21ConcreteAtom009_length : frame21ConcreteAtom009.length = 5 := by rfl
def frame21ConcreteAtom010 : Bytes := octets [25,108,157,51,146,42,32,69,198,105,187,178,106,3,198,120,166,239,162,3,74,197,133,221,187,229,89,67,42,128,5,82,0,181,2,128,3,0,0,15,130,80,23,146,46,77,83,48,42,132,122,121,186,82,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,181,246,12,117,157,208,123,3,91,41,187,60,73,96,170,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50,127,107,68,169,21,244,119,127,91,31,72,210,139,89,77,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom010_length : frame21ConcreteAtom010.length = 128 := by rfl
def frame21ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,8,35,154,84,29,220,5,56,9,104,97,2,94,87,179,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,161,163,19,78,151,215,105,62,113,55,61,38,161,221,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,101,113,220,2,192,198,17,110,11,121,160,9,48,144,201,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,202,52,246,61,162,215,142,92,81,109,230,61,235,246,76,85,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom011_length : frame21ConcreteAtom011.length = 128 := by rfl
def frame21ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,154,11,119,86,50,8,182,88,179,164,242,45,51,156,199,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,74,128,0,42,250,218,43,9,106,235,248,118,18,145,107,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,1,35,92,160,192,78,100,23,163,123,40,148,217,164,120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,35,97,23,90,242,133,43,13,232,173,67,190,77,48,35,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom012_length : frame21ConcreteAtom012.length = 128 := by rfl
def frame21ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,66,157,227,113,25,207,237,112,58,167,235,112,237,157,187,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,79,172,207,15,255,152,28,116,212,22,232,3,172,252,151,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,208,61,3,9,236,42,101,68,208,25,198,69,144,6,0,68,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,243,59,250,113,75,178,73,49,118,51,90,66,20,105,190,90,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom013_length : frame21ConcreteAtom013.length = 128 := by rfl
def frame21ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,174,24,2,75,19,113,32,25,248,108,118,87,137,203,108,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,190,171,53,68,192,1,237,102,1,5,106,13,218,179,105,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,202,53,240,48,115,217,35,76,134,40,39,48,2,139,115,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,218,76,84,59,101,136,100,42,243,102,177,105,193,240,52,65,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom014_length : frame21ConcreteAtom014.length = 128 := by rfl
def frame21ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,217,76,189,3,133,129,144,41,112,1,254,126,120,135,240,87,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,84,220,63,81,129,201,41,12,222,75,242,7,156,191,152,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,82,115,27,119,215,194,2,44,160,247,25,9,143,124,219,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,165,76,129,114,64,117,110,122,7,172,118,78,118,63,147,95,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom015_length : frame21ConcreteAtom015.length = 128 := by rfl
def frame21ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,178,97,175,42,142,79,28,39,15,141,227,22,167,147,31,118,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,93,137,1,214,145,159,49,89,154,56,121,205,123,164,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,123,35,27,74,24,185,178,65,224,115,92,76,131,159,137,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,231,242,3,10,30,22,25,87,104,252,249,121,72,62,113,20,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom016_length : frame21ConcreteAtom016.length = 128 := by rfl
def frame21ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,107,84,172,39,106,22,157,23,183,9,90,81,205,201,176,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame21ConcreteAtom017_length : frame21ConcreteAtom017.length = 39 := by rfl
def frame21Concrete : Bytes := frame21ConcreteAtom000 ++ frame21ConcreteAtom001 ++ (frame21ConcreteAtom002 ++ frame21ConcreteAtom003 ++ frame21ConcreteAtom004 ++ frame21ConcreteAtom005 ++ frame21ConcreteAtom006 ++ frame21ConcreteAtom007 ++ frame21ConcreteAtom008 ++ frame21ConcreteAtom009)
def frame21ConcreteRight : Bytes := (frame21ConcreteAtom010 ++ frame21ConcreteAtom011 ++ frame21ConcreteAtom012 ++ frame21ConcreteAtom013 ++ frame21ConcreteAtom014 ++ frame21ConcreteAtom015 ++ frame21ConcreteAtom016 ++ frame21ConcreteAtom017)
theorem frame21ConcreteRight_source : request0064 = frame21ConcreteRight := by rfl
attribute [local irreducible] frame21ConcreteAtom000 frame21ConcreteAtom001 frame21ConcreteAtom002 frame21ConcreteAtom003 frame21ConcreteAtom004 frame21ConcreteAtom005 frame21ConcreteAtom006 frame21ConcreteAtom007 frame21ConcreteAtom008 frame21ConcreteAtom009 frame21ConcreteAtom010 frame21ConcreteAtom011 frame21ConcreteAtom012 frame21ConcreteAtom013 frame21ConcreteAtom014 frame21ConcreteAtom015 frame21ConcreteAtom016 frame21ConcreteAtom017
theorem frame21ConcreteCell000 : slice frame21Concrete 0 64 = slice frame21ConcreteRight 0 64 := by
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom000, frame21ConcreteAtom001, frame21ConcreteAtom002, frame21ConcreteAtom010, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell001 : slice frame21Concrete 64 64 = slice frame21ConcreteRight 64 64 := by
  have dL0 : frame21ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom002, frame21ConcreteAtom010, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell002 : slice frame21Concrete 128 64 = slice frame21ConcreteRight 128 64 := by
  have dL0 : frame21ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom002, frame21ConcreteAtom003, frame21ConcreteAtom011, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell003 : slice frame21Concrete 192 64 = slice frame21ConcreteRight 192 64 := by
  have dL0 : frame21ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom003, frame21ConcreteAtom011, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell004 : slice frame21Concrete 256 64 = slice frame21ConcreteRight 256 64 := by
  have dL0 : frame21ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom003, frame21ConcreteAtom004, frame21ConcreteAtom012, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell005 : slice frame21Concrete 320 64 = slice frame21ConcreteRight 320 64 := by
  have dL0 : frame21ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dL3 : frame21ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom003_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom004, frame21ConcreteAtom012, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell006 : slice frame21Concrete 384 64 = slice frame21ConcreteRight 384 64 := by
  have dL0 : frame21ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dL3 : frame21ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom003_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  have dR2 : frame21ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom012_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom004, frame21ConcreteAtom005, frame21ConcreteAtom013, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell007 : slice frame21Concrete 448 64 = slice frame21ConcreteRight 448 64 := by
  have dL0 : frame21ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dL3 : frame21ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom003_length] <;> omega)
  have dL4 : frame21ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom004_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  have dR2 : frame21ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom012_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom005, frame21ConcreteAtom013, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell008 : slice frame21Concrete 512 64 = slice frame21ConcreteRight 512 64 := by
  have dL0 : frame21ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dL3 : frame21ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom003_length] <;> omega)
  have dL4 : frame21ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom004_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  have dR2 : frame21ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom012_length] <;> omega)
  have dR3 : frame21ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom013_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom005, frame21ConcreteAtom006, frame21ConcreteAtom014, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell009 : slice frame21Concrete 576 64 = slice frame21ConcreteRight 576 64 := by
  have dL0 : frame21ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dL3 : frame21ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom003_length] <;> omega)
  have dL4 : frame21ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom004_length] <;> omega)
  have dL5 : frame21ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom005_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  have dR2 : frame21ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom012_length] <;> omega)
  have dR3 : frame21ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom013_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom006, frame21ConcreteAtom014, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell010 : slice frame21Concrete 640 64 = slice frame21ConcreteRight 640 64 := by
  have dL0 : frame21ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dL3 : frame21ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom003_length] <;> omega)
  have dL4 : frame21ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom004_length] <;> omega)
  have dL5 : frame21ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom005_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  have dR2 : frame21ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom012_length] <;> omega)
  have dR3 : frame21ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom013_length] <;> omega)
  have dR4 : frame21ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom014_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom006, frame21ConcreteAtom007, frame21ConcreteAtom015, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell011 : slice frame21Concrete 704 64 = slice frame21ConcreteRight 704 64 := by
  have dL0 : frame21ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dL3 : frame21ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom003_length] <;> omega)
  have dL4 : frame21ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom004_length] <;> omega)
  have dL5 : frame21ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom005_length] <;> omega)
  have dL6 : frame21ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom006_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  have dR2 : frame21ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom012_length] <;> omega)
  have dR3 : frame21ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom013_length] <;> omega)
  have dR4 : frame21ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom014_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom007, frame21ConcreteAtom015, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell012 : slice frame21Concrete 768 64 = slice frame21ConcreteRight 768 64 := by
  have dL0 : frame21ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dL3 : frame21ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom003_length] <;> omega)
  have dL4 : frame21ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom004_length] <;> omega)
  have dL5 : frame21ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom005_length] <;> omega)
  have dL6 : frame21ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom006_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  have dR2 : frame21ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom012_length] <;> omega)
  have dR3 : frame21ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom013_length] <;> omega)
  have dR4 : frame21ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom014_length] <;> omega)
  have dR5 : frame21ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom015_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom007, frame21ConcreteAtom008, frame21ConcreteAtom016, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell013 : slice frame21Concrete 832 64 = slice frame21ConcreteRight 832 64 := by
  have dL0 : frame21ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dL3 : frame21ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom003_length] <;> omega)
  have dL4 : frame21ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom004_length] <;> omega)
  have dL5 : frame21ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom005_length] <;> omega)
  have dL6 : frame21ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom006_length] <;> omega)
  have dL7 : frame21ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom007_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  have dR2 : frame21ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom012_length] <;> omega)
  have dR3 : frame21ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom013_length] <;> omega)
  have dR4 : frame21ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom014_length] <;> omega)
  have dR5 : frame21ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom015_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom008, frame21ConcreteAtom016, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21ConcreteCell014 : slice frame21Concrete 896 64 = slice frame21ConcreteRight 896 64 := by
  have dL0 : frame21ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom000_length] <;> omega)
  have dL1 : frame21ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom001_length] <;> omega)
  have dL2 : frame21ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom002_length] <;> omega)
  have dL3 : frame21ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom003_length] <;> omega)
  have dL4 : frame21ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom004_length] <;> omega)
  have dL5 : frame21ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom005_length] <;> omega)
  have dL6 : frame21ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom006_length] <;> omega)
  have dL7 : frame21ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom007_length] <;> omega)
  have dR0 : frame21ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom010_length] <;> omega)
  have dR1 : frame21ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom011_length] <;> omega)
  have dR2 : frame21ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom012_length] <;> omega)
  have dR3 : frame21ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom013_length] <;> omega)
  have dR4 : frame21ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom014_length] <;> omega)
  have dR5 : frame21ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom015_length] <;> omega)
  have dR6 : frame21ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame21ConcreteAtom016_length] <;> omega)
  simp only [slice, frame21Concrete, frame21ConcreteRight, frame21ConcreteAtom008, frame21ConcreteAtom009, frame21ConcreteAtom017, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame21Concrete_eq : frame21Concrete = request0064 := by
  rw [frame21ConcreteRight_source]
  apply eq_from_slices 15 64 _ _ (by simp only [frame21Concrete, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame21ConcreteRight, frame21ConcreteAtom000_length, frame21ConcreteAtom001_length, frame21ConcreteAtom002_length, frame21ConcreteAtom003_length, frame21ConcreteAtom004_length, frame21ConcreteAtom005_length, frame21ConcreteAtom006_length, frame21ConcreteAtom007_length, frame21ConcreteAtom008_length, frame21ConcreteAtom009_length, frame21ConcreteAtom010_length, frame21ConcreteAtom011_length, frame21ConcreteAtom012_length, frame21ConcreteAtom013_length, frame21ConcreteAtom014_length, frame21ConcreteAtom015_length, frame21ConcreteAtom016_length, frame21ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame21ConcreteCell000
  · exact frame21ConcreteCell001
  · exact frame21ConcreteCell002
  · exact frame21ConcreteCell003
  · exact frame21ConcreteCell004
  · exact frame21ConcreteCell005
  · exact frame21ConcreteCell006
  · exact frame21ConcreteCell007
  · exact frame21ConcreteCell008
  · exact frame21ConcreteCell009
  · exact frame21ConcreteCell010
  · exact frame21ConcreteCell011
  · exact frame21ConcreteCell012
  · exact frame21ConcreteCell013
  · exact frame21ConcreteCell014
attribute [local irreducible] sem21MessageBytes
theorem frame21Address : RawTranscriptFrameBytes.absorb reply0063 21 row21Carrier.val = request0064 := by
  have stateBytes : bytes reply0063 = octets [25,108,157,51,146,42,32,69,198,105,187,178,106,3,198,120,166,239,162,3,74,197,133,221,187,229,89,67,42,128,5,82] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row21Carrier sem21MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame21Concrete_eq
#print axioms row21Erased
#print axioms frame21Address
end AspisRefine.Pinned
