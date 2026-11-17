import AspisPinnedSemanticMessage24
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
theorem frame24Model_bytes : rowBytes pinnedParsed 24 = sem24MessageBytes := by
  change (pinnedParsed.semantic[24]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem24Logical_bytes
theorem frame24Bound : sem24MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem24MessageBytes.length ≤ 3717
  simp only [sem24MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row24Carrier : SelectedTranscriptParams.Message := ⟨sem24MessageBytes,frame24Bound⟩
theorem row24Erased : LiteralTranscript.erase (pinnedInput.proof 24) = .payload row24Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 24) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (24:Nat) ≠ 0), ite_eq_left (by omega : (24:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame24Model_bytes]
  have bounded : Messages.bounded sem24MessageBytes = row24Carrier := Subtype.ext (Messages.bounded_exact _ frame24Bound)
  rw [bounded]
  rfl
def frame24ConcreteAtom000 : Bytes := octets [19,69,28,170,88,145,30,186,144,91,71,196,231,11,2,190,24,187,101,98,53,92,249,240,22,204,121,108,101,19,88,25]
theorem frame24ConcreteAtom000_length : frame24ConcreteAtom000.length = 32 := by rfl
def frame24ConcreteAtom001 : Bytes := octets [0,184]
theorem frame24ConcreteAtom001_length : frame24ConcreteAtom001.length = 2 := by rfl
def frame24ConcreteAtom002 : Bytes := octets [2,128,3,0,0,85,105,210,71,70,146,241,36,70,155,56,102,24,44,49,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,153,66,76,60,239,94,120,84,125,85,79,108,16,216,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,140,159,9,105,202,111,97,33,84,181,14,103,247,192,90,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,174,206,38,14,24,142,98,126,216,31,90,232,69,114,72,0,0,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom002_length : frame24ConcreteAtom002.length = 128 := by rfl
def frame24ConcreteAtom003 : Bytes := octets [0,0,0,0,0,118,225,178,82,225,27,106,27,23,70,34,67,107,97,204,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,89,131,80,127,119,77,108,43,114,164,19,174,35,50,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,67,116,62,121,34,127,156,42,219,185,140,85,97,142,47,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,144,3,203,68,91,214,15,26,36,94,198,33,220,145,204,61,0,0,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom003_length : frame24ConcreteAtom003.length = 128 := by rfl
def frame24ConcreteAtom004 : Bytes := octets [0,0,0,0,0,204,75,19,43,57,206,157,53,40,145,124,25,86,169,41,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,223,193,251,30,88,31,46,1,0,92,23,100,58,208,36,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,215,25,176,28,6,70,251,3,239,127,21,84,133,62,36,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,87,184,25,106,74,26,112,125,247,255,162,45,50,209,111,28,0,0,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom004_length : frame24ConcreteAtom004.length = 128 := by rfl
def frame24ConcreteAtom005 : Bytes := octets [0,0,0,0,0,160,105,15,117,182,107,183,52,241,154,245,50,235,49,146,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,69,31,137,82,46,57,157,114,35,0,117,16,58,23,173,120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,119,28,232,8,227,77,23,112,22,236,113,38,153,171,25,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,241,36,44,68,23,199,5,26,54,122,122,52,63,152,225,62,0,0,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom005_length : frame24ConcreteAtom005.length = 128 := by rfl
def frame24ConcreteAtom006 : Bytes := octets [0,0,0,0,0,253,50,161,110,103,223,241,109,16,43,226,118,210,115,98,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,196,162,116,15,191,175,251,13,187,50,53,90,63,209,104,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,232,249,48,80,186,30,90,39,0,225,104,19,224,51,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,172,190,81,48,69,175,214,19,114,55,140,102,16,224,27,41,0,0,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom006_length : frame24ConcreteAtom006.length = 128 := by rfl
def frame24ConcreteAtom007 : Bytes := octets [0,0,0,0,0,56,61,169,109,252,227,181,88,95,172,39,103,33,47,209,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,219,36,88,86,245,101,27,72,3,214,9,96,253,231,167,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,89,140,103,253,156,177,126,155,252,5,123,86,188,148,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,144,94,107,132,103,62,115,224,221,225,123,138,95,155,45,0,0,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom007_length : frame24ConcreteAtom007.length = 128 := by rfl
def frame24ConcreteAtom008 : Bytes := octets [0,0,0,0,0,241,146,50,81,10,13,153,16,188,39,19,79,114,200,77,76,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,76,92,37,118,24,70,29,36,179,56,65,251,92,158,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,180,3,224,124,45,49,4,95,98,129,254,38,41,225,39,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,229,67,189,15,188,230,180,15,9,33,179,6,82,55,174,25,0,0,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom008_length : frame24ConcreteAtom008.length = 128 := by rfl
def frame24ConcreteAtom009 : Bytes := octets [0,0,0,0,0]
theorem frame24ConcreteAtom009_length : frame24ConcreteAtom009.length = 5 := by rfl
def frame24ConcreteAtom010 : Bytes := octets [19,69,28,170,88,145,30,186,144,91,71,196,231,11,2,190,24,187,101,98,53,92,249,240,22,204,121,108,101,19,88,25,0,184,2,128,3,0,0,85,105,210,71,70,146,241,36,70,155,56,102,24,44,49,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,153,66,76,60,239,94,120,84,125,85,79,108,16,216,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,140,159,9,105,202,111,97,33,84,181,14,103,247,192,90,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom010_length : frame24ConcreteAtom010.length = 128 := by rfl
def frame24ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,38,174,206,38,14,24,142,98,126,216,31,90,232,69,114,72,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,118,225,178,82,225,27,106,27,23,70,34,67,107,97,204,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70,89,131,80,127,119,77,108,43,114,164,19,174,35,50,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,67,116,62,121,34,127,156,42,219,185,140,85,97,142,47,61,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom011_length : frame24ConcreteAtom011.length = 128 := by rfl
def frame24ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,144,3,203,68,91,214,15,26,36,94,198,33,220,145,204,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,204,75,19,43,57,206,157,53,40,145,124,25,86,169,41,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,223,193,251,30,88,31,46,1,0,92,23,100,58,208,36,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,215,25,176,28,6,70,251,3,239,127,21,84,133,62,36,52,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom012_length : frame24ConcreteAtom012.length = 128 := by rfl
def frame24ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,87,184,25,106,74,26,112,125,247,255,162,45,50,209,111,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,160,105,15,117,182,107,183,52,241,154,245,50,235,49,146,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,69,31,137,82,46,57,157,114,35,0,117,16,58,23,173,120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,119,28,232,8,227,77,23,112,22,236,113,38,153,171,25,71,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom013_length : frame24ConcreteAtom013.length = 128 := by rfl
def frame24ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,241,36,44,68,23,199,5,26,54,122,122,52,63,152,225,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,253,50,161,110,103,223,241,109,16,43,226,118,210,115,98,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,196,162,116,15,191,175,251,13,187,50,53,90,63,209,104,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,232,249,48,80,186,30,90,39,0,225,104,19,224,51,64,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom014_length : frame24ConcreteAtom014.length = 128 := by rfl
def frame24ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,172,190,81,48,69,175,214,19,114,55,140,102,16,224,27,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,61,169,109,252,227,181,88,95,172,39,103,33,47,209,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,219,36,88,86,245,101,27,72,3,214,9,96,253,231,167,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,65,89,140,103,253,156,177,126,155,252,5,123,86,188,148,0,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom015_length : frame24ConcreteAtom015.length = 128 := by rfl
def frame24ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,11,144,94,107,132,103,62,115,224,221,225,123,138,95,155,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,241,146,50,81,10,13,153,16,188,39,19,79,114,200,77,76,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,76,92,37,118,24,70,29,36,179,56,65,251,92,158,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,180,3,224,124,45,49,4,95,98,129,254,38,41,225,39,13,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom016_length : frame24ConcreteAtom016.length = 128 := by rfl
def frame24ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,229,67,189,15,188,230,180,15,9,33,179,6,82,55,174,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame24ConcreteAtom017_length : frame24ConcreteAtom017.length = 39 := by rfl
def frame24Concrete : Bytes := frame24ConcreteAtom000 ++ frame24ConcreteAtom001 ++ (frame24ConcreteAtom002 ++ frame24ConcreteAtom003 ++ frame24ConcreteAtom004 ++ frame24ConcreteAtom005 ++ frame24ConcreteAtom006 ++ frame24ConcreteAtom007 ++ frame24ConcreteAtom008 ++ frame24ConcreteAtom009)
def frame24ConcreteRight : Bytes := (frame24ConcreteAtom010 ++ frame24ConcreteAtom011 ++ frame24ConcreteAtom012 ++ frame24ConcreteAtom013 ++ frame24ConcreteAtom014 ++ frame24ConcreteAtom015 ++ frame24ConcreteAtom016 ++ frame24ConcreteAtom017)
theorem frame24ConcreteRight_source : request0073 = frame24ConcreteRight := by rfl
attribute [local irreducible] frame24ConcreteAtom000 frame24ConcreteAtom001 frame24ConcreteAtom002 frame24ConcreteAtom003 frame24ConcreteAtom004 frame24ConcreteAtom005 frame24ConcreteAtom006 frame24ConcreteAtom007 frame24ConcreteAtom008 frame24ConcreteAtom009 frame24ConcreteAtom010 frame24ConcreteAtom011 frame24ConcreteAtom012 frame24ConcreteAtom013 frame24ConcreteAtom014 frame24ConcreteAtom015 frame24ConcreteAtom016 frame24ConcreteAtom017
theorem frame24ConcreteCell000 : slice frame24Concrete 0 64 = slice frame24ConcreteRight 0 64 := by
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom000, frame24ConcreteAtom001, frame24ConcreteAtom002, frame24ConcreteAtom010, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell001 : slice frame24Concrete 64 64 = slice frame24ConcreteRight 64 64 := by
  have dL0 : frame24ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom002, frame24ConcreteAtom010, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell002 : slice frame24Concrete 128 64 = slice frame24ConcreteRight 128 64 := by
  have dL0 : frame24ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom002, frame24ConcreteAtom003, frame24ConcreteAtom011, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell003 : slice frame24Concrete 192 64 = slice frame24ConcreteRight 192 64 := by
  have dL0 : frame24ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom003, frame24ConcreteAtom011, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell004 : slice frame24Concrete 256 64 = slice frame24ConcreteRight 256 64 := by
  have dL0 : frame24ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom003, frame24ConcreteAtom004, frame24ConcreteAtom012, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell005 : slice frame24Concrete 320 64 = slice frame24ConcreteRight 320 64 := by
  have dL0 : frame24ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dL3 : frame24ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom003_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom004, frame24ConcreteAtom012, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell006 : slice frame24Concrete 384 64 = slice frame24ConcreteRight 384 64 := by
  have dL0 : frame24ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dL3 : frame24ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom003_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  have dR2 : frame24ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom012_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom004, frame24ConcreteAtom005, frame24ConcreteAtom013, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell007 : slice frame24Concrete 448 64 = slice frame24ConcreteRight 448 64 := by
  have dL0 : frame24ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dL3 : frame24ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom003_length] <;> omega)
  have dL4 : frame24ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom004_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  have dR2 : frame24ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom012_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom005, frame24ConcreteAtom013, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell008 : slice frame24Concrete 512 64 = slice frame24ConcreteRight 512 64 := by
  have dL0 : frame24ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dL3 : frame24ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom003_length] <;> omega)
  have dL4 : frame24ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom004_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  have dR2 : frame24ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom012_length] <;> omega)
  have dR3 : frame24ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom013_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom005, frame24ConcreteAtom006, frame24ConcreteAtom014, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell009 : slice frame24Concrete 576 64 = slice frame24ConcreteRight 576 64 := by
  have dL0 : frame24ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dL3 : frame24ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom003_length] <;> omega)
  have dL4 : frame24ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom004_length] <;> omega)
  have dL5 : frame24ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom005_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  have dR2 : frame24ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom012_length] <;> omega)
  have dR3 : frame24ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom013_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom006, frame24ConcreteAtom014, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell010 : slice frame24Concrete 640 64 = slice frame24ConcreteRight 640 64 := by
  have dL0 : frame24ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dL3 : frame24ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom003_length] <;> omega)
  have dL4 : frame24ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom004_length] <;> omega)
  have dL5 : frame24ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom005_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  have dR2 : frame24ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom012_length] <;> omega)
  have dR3 : frame24ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom013_length] <;> omega)
  have dR4 : frame24ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom014_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom006, frame24ConcreteAtom007, frame24ConcreteAtom015, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell011 : slice frame24Concrete 704 64 = slice frame24ConcreteRight 704 64 := by
  have dL0 : frame24ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dL3 : frame24ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom003_length] <;> omega)
  have dL4 : frame24ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom004_length] <;> omega)
  have dL5 : frame24ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom005_length] <;> omega)
  have dL6 : frame24ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom006_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  have dR2 : frame24ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom012_length] <;> omega)
  have dR3 : frame24ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom013_length] <;> omega)
  have dR4 : frame24ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom014_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom007, frame24ConcreteAtom015, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell012 : slice frame24Concrete 768 64 = slice frame24ConcreteRight 768 64 := by
  have dL0 : frame24ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dL3 : frame24ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom003_length] <;> omega)
  have dL4 : frame24ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom004_length] <;> omega)
  have dL5 : frame24ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom005_length] <;> omega)
  have dL6 : frame24ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom006_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  have dR2 : frame24ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom012_length] <;> omega)
  have dR3 : frame24ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom013_length] <;> omega)
  have dR4 : frame24ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom014_length] <;> omega)
  have dR5 : frame24ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom015_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom007, frame24ConcreteAtom008, frame24ConcreteAtom016, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell013 : slice frame24Concrete 832 64 = slice frame24ConcreteRight 832 64 := by
  have dL0 : frame24ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dL3 : frame24ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom003_length] <;> omega)
  have dL4 : frame24ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom004_length] <;> omega)
  have dL5 : frame24ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom005_length] <;> omega)
  have dL6 : frame24ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom006_length] <;> omega)
  have dL7 : frame24ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom007_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  have dR2 : frame24ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom012_length] <;> omega)
  have dR3 : frame24ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom013_length] <;> omega)
  have dR4 : frame24ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom014_length] <;> omega)
  have dR5 : frame24ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom015_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom008, frame24ConcreteAtom016, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24ConcreteCell014 : slice frame24Concrete 896 64 = slice frame24ConcreteRight 896 64 := by
  have dL0 : frame24ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom000_length] <;> omega)
  have dL1 : frame24ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom001_length] <;> omega)
  have dL2 : frame24ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom002_length] <;> omega)
  have dL3 : frame24ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom003_length] <;> omega)
  have dL4 : frame24ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom004_length] <;> omega)
  have dL5 : frame24ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom005_length] <;> omega)
  have dL6 : frame24ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom006_length] <;> omega)
  have dL7 : frame24ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom007_length] <;> omega)
  have dR0 : frame24ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom010_length] <;> omega)
  have dR1 : frame24ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom011_length] <;> omega)
  have dR2 : frame24ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom012_length] <;> omega)
  have dR3 : frame24ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom013_length] <;> omega)
  have dR4 : frame24ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom014_length] <;> omega)
  have dR5 : frame24ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom015_length] <;> omega)
  have dR6 : frame24ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame24ConcreteAtom016_length] <;> omega)
  simp only [slice, frame24Concrete, frame24ConcreteRight, frame24ConcreteAtom008, frame24ConcreteAtom009, frame24ConcreteAtom017, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame24Concrete_eq : frame24Concrete = request0073 := by
  rw [frame24ConcreteRight_source]
  apply eq_from_slices 15 64 _ _ (by simp only [frame24Concrete, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame24ConcreteRight, frame24ConcreteAtom000_length, frame24ConcreteAtom001_length, frame24ConcreteAtom002_length, frame24ConcreteAtom003_length, frame24ConcreteAtom004_length, frame24ConcreteAtom005_length, frame24ConcreteAtom006_length, frame24ConcreteAtom007_length, frame24ConcreteAtom008_length, frame24ConcreteAtom009_length, frame24ConcreteAtom010_length, frame24ConcreteAtom011_length, frame24ConcreteAtom012_length, frame24ConcreteAtom013_length, frame24ConcreteAtom014_length, frame24ConcreteAtom015_length, frame24ConcreteAtom016_length, frame24ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame24ConcreteCell000
  · exact frame24ConcreteCell001
  · exact frame24ConcreteCell002
  · exact frame24ConcreteCell003
  · exact frame24ConcreteCell004
  · exact frame24ConcreteCell005
  · exact frame24ConcreteCell006
  · exact frame24ConcreteCell007
  · exact frame24ConcreteCell008
  · exact frame24ConcreteCell009
  · exact frame24ConcreteCell010
  · exact frame24ConcreteCell011
  · exact frame24ConcreteCell012
  · exact frame24ConcreteCell013
  · exact frame24ConcreteCell014
attribute [local irreducible] sem24MessageBytes
theorem frame24Address : RawTranscriptFrameBytes.absorb reply0072 24 row24Carrier.val = request0073 := by
  have stateBytes : bytes reply0072 = octets [19,69,28,170,88,145,30,186,144,91,71,196,231,11,2,190,24,187,101,98,53,92,249,240,22,204,121,108,101,19,88,25] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row24Carrier sem24MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame24Concrete_eq
#print axioms row24Erased
#print axioms frame24Address
end AspisRefine.Pinned
