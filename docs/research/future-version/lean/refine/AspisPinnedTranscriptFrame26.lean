import AspisPinnedSemanticMessage26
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
theorem frame26Model_bytes : rowBytes pinnedParsed 26 = sem26MessageBytes := by
  change (pinnedParsed.semantic[26]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem26Logical_bytes
theorem frame26Bound : sem26MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem26MessageBytes.length ≤ 3717
  simp only [sem26MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row26Carrier : SelectedTranscriptParams.Message := ⟨sem26MessageBytes,frame26Bound⟩
theorem row26Erased : LiteralTranscript.erase (pinnedInput.proof 26) = .payload row26Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 26) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (26:Nat) ≠ 0), ite_eq_left (by omega : (26:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame26Model_bytes]
  have bounded : Messages.bounded sem26MessageBytes = row26Carrier := Subtype.ext (Messages.bounded_exact _ frame26Bound)
  rw [bounded]
  rfl
def frame26ConcreteAtom000 : Bytes := octets [194,168,106,242,43,239,86,152,56,75,183,108,187,96,124,234,91,254,197,2,115,22,210,53,68,231,83,225,171,71,100,134]
theorem frame26ConcreteAtom000_length : frame26ConcreteAtom000.length = 32 := by rfl
def frame26ConcreteAtom001 : Bytes := octets [0,186]
theorem frame26ConcreteAtom001_length : frame26ConcreteAtom001.length = 2 := by rfl
def frame26ConcreteAtom002 : Bytes := octets [5,160,3,0,0,166,138,153,88,178,189,137,113,52,81,100,126,118,84,5,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,211,248,48,191,196,20,11,2,145,174,12,188,194,235,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,143,231,71,118,3,113,51,79,137,59,6,45,26,169,46,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,108,122,110,67,231,13,229,51,23,16,156,15,112,224,229,122,0,0,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom002_length : frame26ConcreteAtom002.length = 128 := by rfl
def frame26ConcreteAtom003 : Bytes := octets [0,0,0,0,0,44,133,48,81,144,140,228,59,131,22,127,73,1,103,187,82,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,157,198,45,84,179,129,198,99,242,173,118,10,70,106,109,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,113,134,32,87,224,195,86,244,86,19,126,251,114,148,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,169,168,112,14,83,42,87,45,174,121,247,53,169,245,87,48,0,0,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom003_length : frame26ConcreteAtom003.length = 128 := by rfl
def frame26ConcreteAtom004 : Bytes := octets [0,0,0,0,0,174,238,219,67,68,44,206,112,143,36,52,97,177,133,160,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,228,240,210,62,142,243,21,21,158,112,82,40,200,227,19,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,170,121,48,54,163,1,196,27,90,19,249,125,54,137,121,82,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,86,192,222,89,254,190,20,58,240,196,2,98,4,12,105,17,0,0,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom004_length : frame26ConcreteAtom004.length = 128 := by rfl
def frame26ConcreteAtom005 : Bytes := octets [0,0,0,0,0,153,244,182,59,101,184,250,12,3,34,243,51,64,37,232,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,155,26,236,76,112,78,204,3,113,225,14,47,152,161,159,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,86,226,8,48,0,236,24,120,213,168,140,53,222,45,74,90,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,254,104,55,150,144,44,101,53,96,228,20,240,126,118,70,0,0,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom005_length : frame26ConcreteAtom005.length = 128 := by rfl
def frame26ConcreteAtom006 : Bytes := octets [0,0,0,0,0,3,88,237,91,93,39,74,54,12,76,14,109,145,138,240,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,113,148,114,51,208,65,60,61,201,132,156,28,241,72,40,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,226,40,201,55,90,44,63,14,100,117,134,47,11,60,225,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,211,14,102,2,197,74,38,52,72,128,230,63,62,240,69,109,0,0,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom006_length : frame26ConcreteAtom006.length = 128 := by rfl
def frame26ConcreteAtom007 : Bytes := octets [0,0,0,0,0,152,203,246,79,210,188,229,67,123,189,28,56,130,170,255,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,8,63,25,169,43,190,87,187,157,54,126,8,10,63,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,188,37,143,43,214,237,69,117,202,160,34,126,195,27,241,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,144,152,142,69,14,104,48,65,55,183,101,116,45,226,57,96,0,0,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom007_length : frame26ConcreteAtom007.length = 128 := by rfl
def frame26ConcreteAtom008 : Bytes := octets [0,0,0,0,0,36,156,233,51,107,82,103,125,2,33,109,83,47,141,11,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,207,51,10,23,3,223,152,76,75,26,119,30,193,168,151,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,79,153,85,6,120,76,42,43,190,207,81,126,172,114,136,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,213,93,11,77,34,45,41,23,166,218,86,204,13,94,106,0,0,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom008_length : frame26ConcreteAtom008.length = 128 := by rfl
def frame26ConcreteAtom009 : Bytes := octets [0,0,0,0,0,190,184,175,81,136,193,206,15,154,86,189,33,162,152,6,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom009_length : frame26ConcreteAtom009.length = 37 := by rfl
def frame26ConcreteAtom010 : Bytes := octets [194,168,106,242,43,239,86,152,56,75,183,108,187,96,124,234,91,254,197,2,115,22,210,53,68,231,83,225,171,71,100,134,0,186,5,160,3,0,0,166,138,153,88,178,189,137,113,52,81,100,126,118,84,5,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,211,248,48,191,196,20,11,2,145,174,12,188,194,235,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,143,231,71,118,3,113,51,79,137,59,6,45,26,169,46,27,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom010_length : frame26ConcreteAtom010.length = 128 := by rfl
def frame26ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,108,122,110,67,231,13,229,51,23,16,156,15,112,224,229,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,133,48,81,144,140,228,59,131,22,127,73,1,103,187,82,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,157,198,45,84,179,129,198,99,242,173,118,10,70,106,109,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39,113,134,32,87,224,195,86,244,86,19,126,251,114,148,27,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom011_length : frame26ConcreteAtom011.length = 128 := by rfl
def frame26ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,169,168,112,14,83,42,87,45,174,121,247,53,169,245,87,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,174,238,219,67,68,44,206,112,143,36,52,97,177,133,160,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,228,240,210,62,142,243,21,21,158,112,82,40,200,227,19,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,170,121,48,54,163,1,196,27,90,19,249,125,54,137,121,82,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom012_length : frame26ConcreteAtom012.length = 128 := by rfl
def frame26ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,86,192,222,89,254,190,20,58,240,196,2,98,4,12,105,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,153,244,182,59,101,184,250,12,3,34,243,51,64,37,232,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,155,26,236,76,112,78,204,3,113,225,14,47,152,161,159,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,86,226,8,48,0,236,24,120,213,168,140,53,222,45,74,90,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom013_length : frame26ConcreteAtom013.length = 128 := by rfl
def frame26ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,100,254,104,55,150,144,44,101,53,96,228,20,240,126,118,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,88,237,91,93,39,74,54,12,76,14,109,145,138,240,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,113,148,114,51,208,65,60,61,201,132,156,28,241,72,40,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,226,40,201,55,90,44,63,14,100,117,134,47,11,60,225,3,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom014_length : frame26ConcreteAtom014.length = 128 := by rfl
def frame26ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,211,14,102,2,197,74,38,52,72,128,230,63,62,240,69,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,152,203,246,79,210,188,229,67,123,189,28,56,130,170,255,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,8,63,25,169,43,190,87,187,157,54,126,8,10,63,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,188,37,143,43,214,237,69,117,202,160,34,126,195,27,241,41,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom015_length : frame26ConcreteAtom015.length = 128 := by rfl
def frame26ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,144,152,142,69,14,104,48,65,55,183,101,116,45,226,57,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,156,233,51,107,82,103,125,2,33,109,83,47,141,11,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,207,51,10,23,3,223,152,76,75,26,119,30,193,168,151,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,79,153,85,6,120,76,42,43,190,207,81,126,172,114,136,12,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom016_length : frame26ConcreteAtom016.length = 128 := by rfl
def frame26ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,39,213,93,11,77,34,45,41,23,166,218,86,204,13,94,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,190,184,175,81,136,193,206,15,154,86,189,33,162,152,6,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame26ConcreteAtom017_length : frame26ConcreteAtom017.length = 71 := by rfl
def frame26Concrete : Bytes := frame26ConcreteAtom000 ++ frame26ConcreteAtom001 ++ (frame26ConcreteAtom002 ++ frame26ConcreteAtom003 ++ frame26ConcreteAtom004 ++ frame26ConcreteAtom005 ++ frame26ConcreteAtom006 ++ frame26ConcreteAtom007 ++ frame26ConcreteAtom008 ++ frame26ConcreteAtom009)
def frame26ConcreteRight : Bytes := (frame26ConcreteAtom010 ++ frame26ConcreteAtom011 ++ frame26ConcreteAtom012 ++ frame26ConcreteAtom013 ++ frame26ConcreteAtom014 ++ frame26ConcreteAtom015 ++ frame26ConcreteAtom016 ++ frame26ConcreteAtom017)
theorem frame26ConcreteRight_source : request0079 = frame26ConcreteRight := by rfl
attribute [local irreducible] frame26ConcreteAtom000 frame26ConcreteAtom001 frame26ConcreteAtom002 frame26ConcreteAtom003 frame26ConcreteAtom004 frame26ConcreteAtom005 frame26ConcreteAtom006 frame26ConcreteAtom007 frame26ConcreteAtom008 frame26ConcreteAtom009 frame26ConcreteAtom010 frame26ConcreteAtom011 frame26ConcreteAtom012 frame26ConcreteAtom013 frame26ConcreteAtom014 frame26ConcreteAtom015 frame26ConcreteAtom016 frame26ConcreteAtom017
theorem frame26ConcreteCell000 : slice frame26Concrete 0 64 = slice frame26ConcreteRight 0 64 := by
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom000, frame26ConcreteAtom001, frame26ConcreteAtom002, frame26ConcreteAtom010, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell001 : slice frame26Concrete 64 64 = slice frame26ConcreteRight 64 64 := by
  have dL0 : frame26ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom002, frame26ConcreteAtom010, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell002 : slice frame26Concrete 128 64 = slice frame26ConcreteRight 128 64 := by
  have dL0 : frame26ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom002, frame26ConcreteAtom003, frame26ConcreteAtom011, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell003 : slice frame26Concrete 192 64 = slice frame26ConcreteRight 192 64 := by
  have dL0 : frame26ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom003, frame26ConcreteAtom011, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell004 : slice frame26Concrete 256 64 = slice frame26ConcreteRight 256 64 := by
  have dL0 : frame26ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom003, frame26ConcreteAtom004, frame26ConcreteAtom012, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell005 : slice frame26Concrete 320 64 = slice frame26ConcreteRight 320 64 := by
  have dL0 : frame26ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom004, frame26ConcreteAtom012, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell006 : slice frame26Concrete 384 64 = slice frame26ConcreteRight 384 64 := by
  have dL0 : frame26ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  have dR2 : frame26ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom012_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom004, frame26ConcreteAtom005, frame26ConcreteAtom013, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell007 : slice frame26Concrete 448 64 = slice frame26ConcreteRight 448 64 := by
  have dL0 : frame26ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dL4 : frame26ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom004_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  have dR2 : frame26ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom012_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom005, frame26ConcreteAtom013, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell008 : slice frame26Concrete 512 64 = slice frame26ConcreteRight 512 64 := by
  have dL0 : frame26ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dL4 : frame26ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom004_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  have dR2 : frame26ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom012_length] <;> omega)
  have dR3 : frame26ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom013_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom005, frame26ConcreteAtom006, frame26ConcreteAtom014, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell009 : slice frame26Concrete 576 64 = slice frame26ConcreteRight 576 64 := by
  have dL0 : frame26ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dL4 : frame26ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom004_length] <;> omega)
  have dL5 : frame26ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom005_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  have dR2 : frame26ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom012_length] <;> omega)
  have dR3 : frame26ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom013_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom006, frame26ConcreteAtom014, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell010 : slice frame26Concrete 640 64 = slice frame26ConcreteRight 640 64 := by
  have dL0 : frame26ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dL4 : frame26ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom004_length] <;> omega)
  have dL5 : frame26ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom005_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  have dR2 : frame26ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom012_length] <;> omega)
  have dR3 : frame26ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom013_length] <;> omega)
  have dR4 : frame26ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom014_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom006, frame26ConcreteAtom007, frame26ConcreteAtom015, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell011 : slice frame26Concrete 704 64 = slice frame26ConcreteRight 704 64 := by
  have dL0 : frame26ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dL4 : frame26ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom004_length] <;> omega)
  have dL5 : frame26ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom005_length] <;> omega)
  have dL6 : frame26ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom006_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  have dR2 : frame26ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom012_length] <;> omega)
  have dR3 : frame26ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom013_length] <;> omega)
  have dR4 : frame26ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom014_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom007, frame26ConcreteAtom015, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell012 : slice frame26Concrete 768 64 = slice frame26ConcreteRight 768 64 := by
  have dL0 : frame26ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dL4 : frame26ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom004_length] <;> omega)
  have dL5 : frame26ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom005_length] <;> omega)
  have dL6 : frame26ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom006_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  have dR2 : frame26ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom012_length] <;> omega)
  have dR3 : frame26ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom013_length] <;> omega)
  have dR4 : frame26ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom014_length] <;> omega)
  have dR5 : frame26ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom015_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom007, frame26ConcreteAtom008, frame26ConcreteAtom016, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell013 : slice frame26Concrete 832 64 = slice frame26ConcreteRight 832 64 := by
  have dL0 : frame26ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dL4 : frame26ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom004_length] <;> omega)
  have dL5 : frame26ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom005_length] <;> omega)
  have dL6 : frame26ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom006_length] <;> omega)
  have dL7 : frame26ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom007_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  have dR2 : frame26ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom012_length] <;> omega)
  have dR3 : frame26ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom013_length] <;> omega)
  have dR4 : frame26ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom014_length] <;> omega)
  have dR5 : frame26ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom015_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom008, frame26ConcreteAtom016, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell014 : slice frame26Concrete 896 64 = slice frame26ConcreteRight 896 64 := by
  have dL0 : frame26ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dL4 : frame26ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom004_length] <;> omega)
  have dL5 : frame26ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom005_length] <;> omega)
  have dL6 : frame26ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom006_length] <;> omega)
  have dL7 : frame26ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom007_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  have dR2 : frame26ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom012_length] <;> omega)
  have dR3 : frame26ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom013_length] <;> omega)
  have dR4 : frame26ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom014_length] <;> omega)
  have dR5 : frame26ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom015_length] <;> omega)
  have dR6 : frame26ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom016_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom008, frame26ConcreteAtom009, frame26ConcreteAtom017, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26ConcreteCell015 : slice frame26Concrete 960 64 = slice frame26ConcreteRight 960 64 := by
  have dL0 : frame26ConcreteAtom000.drop 960 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom000_length] <;> omega)
  have dL1 : frame26ConcreteAtom001.drop 928 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom001_length] <;> omega)
  have dL2 : frame26ConcreteAtom002.drop 926 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom002_length] <;> omega)
  have dL3 : frame26ConcreteAtom003.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom003_length] <;> omega)
  have dL4 : frame26ConcreteAtom004.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom004_length] <;> omega)
  have dL5 : frame26ConcreteAtom005.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom005_length] <;> omega)
  have dL6 : frame26ConcreteAtom006.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom006_length] <;> omega)
  have dL7 : frame26ConcreteAtom007.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom007_length] <;> omega)
  have dL8 : frame26ConcreteAtom008.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom008_length] <;> omega)
  have dR0 : frame26ConcreteAtom010.drop 960 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom010_length] <;> omega)
  have dR1 : frame26ConcreteAtom011.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom011_length] <;> omega)
  have dR2 : frame26ConcreteAtom012.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom012_length] <;> omega)
  have dR3 : frame26ConcreteAtom013.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom013_length] <;> omega)
  have dR4 : frame26ConcreteAtom014.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom014_length] <;> omega)
  have dR5 : frame26ConcreteAtom015.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom015_length] <;> omega)
  have dR6 : frame26ConcreteAtom016.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame26ConcreteAtom016_length] <;> omega)
  simp only [slice, frame26Concrete, frame26ConcreteRight, frame26ConcreteAtom009, frame26ConcreteAtom017, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame26Concrete_eq : frame26Concrete = request0079 := by
  rw [frame26ConcreteRight_source]
  apply eq_from_slices 16 64 _ _ (by simp only [frame26Concrete, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame26ConcreteRight, frame26ConcreteAtom000_length, frame26ConcreteAtom001_length, frame26ConcreteAtom002_length, frame26ConcreteAtom003_length, frame26ConcreteAtom004_length, frame26ConcreteAtom005_length, frame26ConcreteAtom006_length, frame26ConcreteAtom007_length, frame26ConcreteAtom008_length, frame26ConcreteAtom009_length, frame26ConcreteAtom010_length, frame26ConcreteAtom011_length, frame26ConcreteAtom012_length, frame26ConcreteAtom013_length, frame26ConcreteAtom014_length, frame26ConcreteAtom015_length, frame26ConcreteAtom016_length, frame26ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame26ConcreteCell000
  · exact frame26ConcreteCell001
  · exact frame26ConcreteCell002
  · exact frame26ConcreteCell003
  · exact frame26ConcreteCell004
  · exact frame26ConcreteCell005
  · exact frame26ConcreteCell006
  · exact frame26ConcreteCell007
  · exact frame26ConcreteCell008
  · exact frame26ConcreteCell009
  · exact frame26ConcreteCell010
  · exact frame26ConcreteCell011
  · exact frame26ConcreteCell012
  · exact frame26ConcreteCell013
  · exact frame26ConcreteCell014
  · exact frame26ConcreteCell015
attribute [local irreducible] sem26MessageBytes
theorem frame26Address : RawTranscriptFrameBytes.absorb reply0078 26 row26Carrier.val = request0079 := by
  have stateBytes : bytes reply0078 = octets [194,168,106,242,43,239,86,152,56,75,183,108,187,96,124,234,91,254,197,2,115,22,210,53,68,231,83,225,171,71,100,134] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row26Carrier sem26MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame26Concrete_eq
#print axioms row26Erased
#print axioms frame26Address
end AspisRefine.Pinned
