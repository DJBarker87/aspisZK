import AspisPinnedSemanticMessage16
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
theorem frame16Model_bytes : rowBytes pinnedParsed 16 = sem16MessageBytes := by
  change (pinnedParsed.semantic[16]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem16Logical_bytes
theorem frame16Bound : sem16MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem16MessageBytes.length ≤ 3717
  simp only [sem16MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row16Carrier : SelectedTranscriptParams.Message := ⟨sem16MessageBytes,frame16Bound⟩
theorem row16Erased : LiteralTranscript.erase (pinnedInput.proof 16) = .payload row16Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 16) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (16:Nat) ≠ 0), ite_eq_left (by omega : (16:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame16Model_bytes]
  have bounded : Messages.bounded sem16MessageBytes = row16Carrier := Subtype.ext (Messages.bounded_exact _ frame16Bound)
  rw [bounded]
  rfl
def frame16ConcreteAtom000 : Bytes := octets [172,239,14,65,56,47,112,117,206,100,209,21,45,7,143,152,95,160,14,118,226,158,225,80,230,155,253,41,124,188,95,147]
theorem frame16ConcreteAtom000_length : frame16ConcreteAtom000.length = 32 := by rfl
def frame16ConcreteAtom001 : Bytes := octets [0,176]
theorem frame16ConcreteAtom001_length : frame16ConcreteAtom001.length = 2 := by rfl
def frame16ConcreteAtom002 : Bytes := octets [2,128,3,0,0,36,235,206,94,128,246,32,94,109,237,46,21,123,252,20,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,117,176,241,58,75,148,237,110,147,26,29,76,184,42,4,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,104,141,67,58,39,57,17,58,47,114,164,25,40,183,177,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,215,58,35,230,26,19,31,44,68,224,12,91,136,32,26,0,0,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom002_length : frame16ConcreteAtom002.length = 128 := by rfl
def frame16ConcreteAtom003 : Bytes := octets [0,0,0,0,0,102,145,41,71,181,176,243,63,194,176,163,49,60,62,156,76,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,170,20,198,22,47,131,215,28,117,74,105,24,134,39,26,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,46,229,109,114,70,31,235,32,61,216,165,83,12,62,95,113,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,213,99,44,28,79,66,24,91,156,3,143,113,195,201,112,28,0,0,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom003_length : frame16ConcreteAtom003.length = 128 := by rfl
def frame16ConcreteAtom004 : Bytes := octets [0,0,0,0,0,129,115,134,4,198,155,204,7,199,8,157,68,61,185,108,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,50,247,2,127,43,178,43,176,215,183,101,148,41,139,87,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,55,146,46,139,96,82,35,191,11,49,126,45,224,9,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,174,150,63,42,221,65,94,40,211,110,55,110,202,26,172,100,0,0,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom004_length : frame16ConcreteAtom004.length = 128 := by rfl
def frame16ConcreteAtom005 : Bytes := octets [0,0,0,0,0,108,106,248,57,36,236,204,73,230,195,95,26,167,127,243,125,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,72,133,31,138,195,122,104,34,225,13,110,85,254,183,124,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,62,48,0,214,79,238,118,170,170,63,81,83,38,34,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,1,64,100,204,110,78,82,147,116,32,101,238,111,73,31,0,0,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom005_length : frame16ConcreteAtom005.length = 128 := by rfl
def frame16ConcreteAtom006 : Bytes := octets [0,0,0,0,0,37,226,161,65,238,23,74,42,116,213,122,7,41,233,125,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,103,45,81,76,204,150,44,25,254,227,114,68,40,83,235,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,117,36,110,83,147,181,143,23,228,42,228,79,63,122,164,97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,250,106,110,189,227,189,47,119,53,15,47,189,234,77,39,0,0,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom006_length : frame16ConcreteAtom006.length = 128 := by rfl
def frame16ConcreteAtom007 : Bytes := octets [0,0,0,0,0,152,253,245,41,61,55,166,62,181,39,18,35,13,78,71,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,245,168,154,73,85,238,156,116,64,6,142,92,127,109,122,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,204,28,199,114,64,44,214,42,214,54,209,28,71,16,244,123,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,189,84,145,28,36,193,170,30,35,180,158,9,171,178,199,108,0,0,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom007_length : frame16ConcreteAtom007.length = 128 := by rfl
def frame16ConcreteAtom008 : Bytes := octets [0,0,0,0,0,247,88,128,80,111,45,69,28,11,86,30,95,100,74,250,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,231,184,82,113,217,116,22,233,36,178,73,209,143,70,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,113,99,125,144,168,165,121,69,178,131,49,122,196,171,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,120,232,63,6,176,216,2,84,38,180,104,81,210,48,20,0,0,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom008_length : frame16ConcreteAtom008.length = 128 := by rfl
def frame16ConcreteAtom009 : Bytes := octets [0,0,0,0,0]
theorem frame16ConcreteAtom009_length : frame16ConcreteAtom009.length = 5 := by rfl
def frame16ConcreteAtom010 : Bytes := octets [172,239,14,65,56,47,112,117,206,100,209,21,45,7,143,152,95,160,14,118,226,158,225,80,230,155,253,41,124,188,95,147,0,176,2,128,3,0,0,36,235,206,94,128,246,32,94,109,237,46,21,123,252,20,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,117,176,241,58,75,148,237,110,147,26,29,76,184,42,4,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,104,141,67,58,39,57,17,58,47,114,164,25,40,183,177,96,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom010_length : frame16ConcreteAtom010.length = 128 := by rfl
def frame16ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,16,215,58,35,230,26,19,31,44,68,224,12,91,136,32,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102,145,41,71,181,176,243,63,194,176,163,49,60,62,156,76,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,170,20,198,22,47,131,215,28,117,74,105,24,134,39,26,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,46,229,109,114,70,31,235,32,61,216,165,83,12,62,95,113,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom011_length : frame16ConcreteAtom011.length = 128 := by rfl
def frame16ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,213,99,44,28,79,66,24,91,156,3,143,113,195,201,112,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,115,134,4,198,155,204,7,199,8,157,68,61,185,108,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,50,247,2,127,43,178,43,176,215,183,101,148,41,139,87,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,55,146,46,139,96,82,35,191,11,49,126,45,224,9,50,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom012_length : frame16ConcreteAtom012.length = 128 := by rfl
def frame16ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,174,150,63,42,221,65,94,40,211,110,55,110,202,26,172,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,108,106,248,57,36,236,204,73,230,195,95,26,167,127,243,125,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,72,133,31,138,195,122,104,34,225,13,110,85,254,183,124,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,62,48,0,214,79,238,118,170,170,63,81,83,38,34,95,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom013_length : frame16ConcreteAtom013.length = 128 := by rfl
def frame16ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,10,1,64,100,204,110,78,82,147,116,32,101,238,111,73,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37,226,161,65,238,23,74,42,116,213,122,7,41,233,125,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,103,45,81,76,204,150,44,25,254,227,114,68,40,83,235,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,117,36,110,83,147,181,143,23,228,42,228,79,63,122,164,97,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom014_length : frame16ConcreteAtom014.length = 128 := by rfl
def frame16ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,21,250,106,110,189,227,189,47,119,53,15,47,189,234,77,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,152,253,245,41,61,55,166,62,181,39,18,35,13,78,71,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,245,168,154,73,85,238,156,116,64,6,142,92,127,109,122,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,204,28,199,114,64,44,214,42,214,54,209,28,71,16,244,123,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom015_length : frame16ConcreteAtom015.length = 128 := by rfl
def frame16ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,189,84,145,28,36,193,170,30,35,180,158,9,171,178,199,108,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,247,88,128,80,111,45,69,28,11,86,30,95,100,74,250,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,231,184,82,113,217,116,22,233,36,178,73,209,143,70,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,113,99,125,144,168,165,121,69,178,131,49,122,196,171,69,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom016_length : frame16ConcreteAtom016.length = 128 := by rfl
def frame16ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,7,120,232,63,6,176,216,2,84,38,180,104,81,210,48,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame16ConcreteAtom017_length : frame16ConcreteAtom017.length = 39 := by rfl
def frame16Concrete : Bytes := frame16ConcreteAtom000 ++ frame16ConcreteAtom001 ++ (frame16ConcreteAtom002 ++ frame16ConcreteAtom003 ++ frame16ConcreteAtom004 ++ frame16ConcreteAtom005 ++ frame16ConcreteAtom006 ++ frame16ConcreteAtom007 ++ frame16ConcreteAtom008 ++ frame16ConcreteAtom009)
def frame16ConcreteRight : Bytes := (frame16ConcreteAtom010 ++ frame16ConcreteAtom011 ++ frame16ConcreteAtom012 ++ frame16ConcreteAtom013 ++ frame16ConcreteAtom014 ++ frame16ConcreteAtom015 ++ frame16ConcreteAtom016 ++ frame16ConcreteAtom017)
theorem frame16ConcreteRight_source : request0049 = frame16ConcreteRight := by rfl
attribute [local irreducible] frame16ConcreteAtom000 frame16ConcreteAtom001 frame16ConcreteAtom002 frame16ConcreteAtom003 frame16ConcreteAtom004 frame16ConcreteAtom005 frame16ConcreteAtom006 frame16ConcreteAtom007 frame16ConcreteAtom008 frame16ConcreteAtom009 frame16ConcreteAtom010 frame16ConcreteAtom011 frame16ConcreteAtom012 frame16ConcreteAtom013 frame16ConcreteAtom014 frame16ConcreteAtom015 frame16ConcreteAtom016 frame16ConcreteAtom017
theorem frame16ConcreteCell000 : slice frame16Concrete 0 64 = slice frame16ConcreteRight 0 64 := by
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom000, frame16ConcreteAtom001, frame16ConcreteAtom002, frame16ConcreteAtom010, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell001 : slice frame16Concrete 64 64 = slice frame16ConcreteRight 64 64 := by
  have dL0 : frame16ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom002, frame16ConcreteAtom010, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell002 : slice frame16Concrete 128 64 = slice frame16ConcreteRight 128 64 := by
  have dL0 : frame16ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom002, frame16ConcreteAtom003, frame16ConcreteAtom011, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell003 : slice frame16Concrete 192 64 = slice frame16ConcreteRight 192 64 := by
  have dL0 : frame16ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom003, frame16ConcreteAtom011, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell004 : slice frame16Concrete 256 64 = slice frame16ConcreteRight 256 64 := by
  have dL0 : frame16ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom003, frame16ConcreteAtom004, frame16ConcreteAtom012, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell005 : slice frame16Concrete 320 64 = slice frame16ConcreteRight 320 64 := by
  have dL0 : frame16ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dL3 : frame16ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom003_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom004, frame16ConcreteAtom012, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell006 : slice frame16Concrete 384 64 = slice frame16ConcreteRight 384 64 := by
  have dL0 : frame16ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dL3 : frame16ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom003_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  have dR2 : frame16ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom012_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom004, frame16ConcreteAtom005, frame16ConcreteAtom013, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell007 : slice frame16Concrete 448 64 = slice frame16ConcreteRight 448 64 := by
  have dL0 : frame16ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dL3 : frame16ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom003_length] <;> omega)
  have dL4 : frame16ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom004_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  have dR2 : frame16ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom012_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom005, frame16ConcreteAtom013, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell008 : slice frame16Concrete 512 64 = slice frame16ConcreteRight 512 64 := by
  have dL0 : frame16ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dL3 : frame16ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom003_length] <;> omega)
  have dL4 : frame16ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom004_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  have dR2 : frame16ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom012_length] <;> omega)
  have dR3 : frame16ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom013_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom005, frame16ConcreteAtom006, frame16ConcreteAtom014, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell009 : slice frame16Concrete 576 64 = slice frame16ConcreteRight 576 64 := by
  have dL0 : frame16ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dL3 : frame16ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom003_length] <;> omega)
  have dL4 : frame16ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom004_length] <;> omega)
  have dL5 : frame16ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom005_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  have dR2 : frame16ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom012_length] <;> omega)
  have dR3 : frame16ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom013_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom006, frame16ConcreteAtom014, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell010 : slice frame16Concrete 640 64 = slice frame16ConcreteRight 640 64 := by
  have dL0 : frame16ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dL3 : frame16ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom003_length] <;> omega)
  have dL4 : frame16ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom004_length] <;> omega)
  have dL5 : frame16ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom005_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  have dR2 : frame16ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom012_length] <;> omega)
  have dR3 : frame16ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom013_length] <;> omega)
  have dR4 : frame16ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom014_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom006, frame16ConcreteAtom007, frame16ConcreteAtom015, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell011 : slice frame16Concrete 704 64 = slice frame16ConcreteRight 704 64 := by
  have dL0 : frame16ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dL3 : frame16ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom003_length] <;> omega)
  have dL4 : frame16ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom004_length] <;> omega)
  have dL5 : frame16ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom005_length] <;> omega)
  have dL6 : frame16ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom006_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  have dR2 : frame16ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom012_length] <;> omega)
  have dR3 : frame16ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom013_length] <;> omega)
  have dR4 : frame16ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom014_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom007, frame16ConcreteAtom015, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell012 : slice frame16Concrete 768 64 = slice frame16ConcreteRight 768 64 := by
  have dL0 : frame16ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dL3 : frame16ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom003_length] <;> omega)
  have dL4 : frame16ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom004_length] <;> omega)
  have dL5 : frame16ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom005_length] <;> omega)
  have dL6 : frame16ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom006_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  have dR2 : frame16ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom012_length] <;> omega)
  have dR3 : frame16ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom013_length] <;> omega)
  have dR4 : frame16ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom014_length] <;> omega)
  have dR5 : frame16ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom015_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom007, frame16ConcreteAtom008, frame16ConcreteAtom016, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell013 : slice frame16Concrete 832 64 = slice frame16ConcreteRight 832 64 := by
  have dL0 : frame16ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dL3 : frame16ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom003_length] <;> omega)
  have dL4 : frame16ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom004_length] <;> omega)
  have dL5 : frame16ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom005_length] <;> omega)
  have dL6 : frame16ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom006_length] <;> omega)
  have dL7 : frame16ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom007_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  have dR2 : frame16ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom012_length] <;> omega)
  have dR3 : frame16ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom013_length] <;> omega)
  have dR4 : frame16ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom014_length] <;> omega)
  have dR5 : frame16ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom015_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom008, frame16ConcreteAtom016, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16ConcreteCell014 : slice frame16Concrete 896 64 = slice frame16ConcreteRight 896 64 := by
  have dL0 : frame16ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom000_length] <;> omega)
  have dL1 : frame16ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom001_length] <;> omega)
  have dL2 : frame16ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom002_length] <;> omega)
  have dL3 : frame16ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom003_length] <;> omega)
  have dL4 : frame16ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom004_length] <;> omega)
  have dL5 : frame16ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom005_length] <;> omega)
  have dL6 : frame16ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom006_length] <;> omega)
  have dL7 : frame16ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom007_length] <;> omega)
  have dR0 : frame16ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom010_length] <;> omega)
  have dR1 : frame16ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom011_length] <;> omega)
  have dR2 : frame16ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom012_length] <;> omega)
  have dR3 : frame16ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom013_length] <;> omega)
  have dR4 : frame16ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom014_length] <;> omega)
  have dR5 : frame16ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom015_length] <;> omega)
  have dR6 : frame16ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame16ConcreteAtom016_length] <;> omega)
  simp only [slice, frame16Concrete, frame16ConcreteRight, frame16ConcreteAtom008, frame16ConcreteAtom009, frame16ConcreteAtom017, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame16Concrete_eq : frame16Concrete = request0049 := by
  rw [frame16ConcreteRight_source]
  apply eq_from_slices 15 64 _ _ (by simp only [frame16Concrete, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame16ConcreteRight, frame16ConcreteAtom000_length, frame16ConcreteAtom001_length, frame16ConcreteAtom002_length, frame16ConcreteAtom003_length, frame16ConcreteAtom004_length, frame16ConcreteAtom005_length, frame16ConcreteAtom006_length, frame16ConcreteAtom007_length, frame16ConcreteAtom008_length, frame16ConcreteAtom009_length, frame16ConcreteAtom010_length, frame16ConcreteAtom011_length, frame16ConcreteAtom012_length, frame16ConcreteAtom013_length, frame16ConcreteAtom014_length, frame16ConcreteAtom015_length, frame16ConcreteAtom016_length, frame16ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame16ConcreteCell000
  · exact frame16ConcreteCell001
  · exact frame16ConcreteCell002
  · exact frame16ConcreteCell003
  · exact frame16ConcreteCell004
  · exact frame16ConcreteCell005
  · exact frame16ConcreteCell006
  · exact frame16ConcreteCell007
  · exact frame16ConcreteCell008
  · exact frame16ConcreteCell009
  · exact frame16ConcreteCell010
  · exact frame16ConcreteCell011
  · exact frame16ConcreteCell012
  · exact frame16ConcreteCell013
  · exact frame16ConcreteCell014
attribute [local irreducible] sem16MessageBytes
theorem frame16Address : RawTranscriptFrameBytes.absorb reply0048 16 row16Carrier.val = request0049 := by
  have stateBytes : bytes reply0048 = octets [172,239,14,65,56,47,112,117,206,100,209,21,45,7,143,152,95,160,14,118,226,158,225,80,230,155,253,41,124,188,95,147] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row16Carrier sem16MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame16Concrete_eq
#print axioms row16Erased
#print axioms frame16Address
end AspisRefine.Pinned
