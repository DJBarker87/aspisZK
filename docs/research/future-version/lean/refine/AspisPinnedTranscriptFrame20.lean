import AspisPinnedSemanticMessage20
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
theorem frame20Model_bytes : rowBytes pinnedParsed 20 = sem20MessageBytes := by
  change (pinnedParsed.semantic[20]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem20Logical_bytes
theorem frame20Bound : sem20MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem20MessageBytes.length ≤ 3717
  simp only [sem20MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row20Carrier : SelectedTranscriptParams.Message := ⟨sem20MessageBytes,frame20Bound⟩
theorem row20Erased : LiteralTranscript.erase (pinnedInput.proof 20) = .payload row20Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 20) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (20:Nat) ≠ 0), ite_eq_left (by omega : (20:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame20Model_bytes]
  have bounded : Messages.bounded sem20MessageBytes = row20Carrier := Subtype.ext (Messages.bounded_exact _ frame20Bound)
  rw [bounded]
  rfl
def frame20ConcreteAtom000 : Bytes := octets [14,32,156,185,147,61,181,110,57,88,203,81,232,32,37,120,0,202,242,219,70,147,26,72,190,52,100,96,246,10,241,163]
theorem frame20ConcreteAtom000_length : frame20ConcreteAtom000.length = 32 := by rfl
def frame20ConcreteAtom001 : Bytes := octets [0,180]
theorem frame20ConcreteAtom001_length : frame20ConcreteAtom001.length = 2 := by rfl
def frame20ConcreteAtom002 : Bytes := octets [2,128,3,0,0,41,150,141,68,88,182,49,25,43,159,145,85,39,21,46,103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,19,93,90,102,59,0,90,51,166,117,45,59,121,100,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,237,217,49,70,241,246,110,69,106,241,82,210,158,55,117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,92,155,21,253,110,93,55,89,17,251,109,128,150,84,110,0,0,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom002_length : frame20ConcreteAtom002.length = 128 := by rfl
def frame20ConcreteAtom003 : Bytes := octets [0,0,0,0,0,57,43,92,11,24,22,201,120,23,210,201,117,206,73,35,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,250,174,213,106,73,108,18,111,207,189,57,87,63,147,174,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,86,129,130,40,93,34,17,64,201,98,55,59,85,152,42,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,141,178,221,10,221,58,66,119,190,203,197,11,7,91,212,10,0,0,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom003_length : frame20ConcreteAtom003.length = 128 := by rfl
def frame20ConcreteAtom004 : Bytes := octets [0,0,0,0,0,80,112,235,45,170,148,213,51,182,22,217,42,177,237,216,75,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49,46,127,92,190,44,80,93,10,200,205,79,240,208,26,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,136,184,73,120,220,18,66,92,6,168,116,159,207,91,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,218,70,144,53,185,89,48,9,51,194,184,115,10,224,167,125,0,0,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom004_length : frame20ConcreteAtom004.length = 128 := by rfl
def frame20ConcreteAtom005 : Bytes := octets [0,0,0,0,0,219,148,145,30,74,214,250,2,209,131,229,65,103,134,35,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,54,152,134,37,237,144,76,60,193,46,161,88,81,200,6,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,2,73,97,56,57,101,3,31,47,189,84,62,75,38,121,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,212,69,218,21,152,17,109,17,50,47,115,92,146,34,193,15,0,0,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom005_length : frame20ConcreteAtom005.length = 128 := by rfl
def frame20ConcreteAtom006 : Bytes := octets [0,0,0,0,0,223,29,227,111,132,140,70,8,123,19,220,30,62,26,102,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,235,208,117,132,56,9,85,114,105,125,20,40,123,171,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,113,255,152,63,116,243,80,20,153,16,149,39,130,122,195,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,134,58,128,64,116,101,168,37,133,95,0,57,27,207,12,109,0,0,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom006_length : frame20ConcreteAtom006.length = 128 := by rfl
def frame20ConcreteAtom007 : Bytes := octets [0,0,0,0,0,63,213,26,6,160,123,21,77,246,60,71,74,22,131,105,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,134,160,124,113,7,83,73,41,10,241,44,88,237,86,201,87,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,135,77,60,87,87,82,224,117,186,34,141,99,130,101,109,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,112,162,89,186,210,218,81,32,86,86,2,209,210,121,33,0,0,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom007_length : frame20ConcreteAtom007.length = 128 := by rfl
def frame20ConcreteAtom008 : Bytes := octets [0,0,0,0,0,68,39,30,66,231,160,82,12,34,236,232,109,151,28,33,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,150,79,191,1,123,75,118,80,23,51,156,70,99,4,91,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,161,18,50,43,159,211,136,39,247,135,30,35,255,219,53,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,1,202,2,55,177,45,20,185,102,123,119,103,52,6,119,0,0,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom008_length : frame20ConcreteAtom008.length = 128 := by rfl
def frame20ConcreteAtom009 : Bytes := octets [0,0,0,0,0]
theorem frame20ConcreteAtom009_length : frame20ConcreteAtom009.length = 5 := by rfl
def frame20ConcreteAtom010 : Bytes := octets [14,32,156,185,147,61,181,110,57,88,203,81,232,32,37,120,0,202,242,219,70,147,26,72,190,52,100,96,246,10,241,163,0,180,2,128,3,0,0,41,150,141,68,88,182,49,25,43,159,145,85,39,21,46,103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,19,93,90,102,59,0,90,51,166,117,45,59,121,100,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,237,217,49,70,241,246,110,69,106,241,82,210,158,55,117,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom010_length : frame20ConcreteAtom010.length = 128 := by rfl
def frame20ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,4,92,155,21,253,110,93,55,89,17,251,109,128,150,84,110,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,43,92,11,24,22,201,120,23,210,201,117,206,73,35,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,250,174,213,106,73,108,18,111,207,189,57,87,63,147,174,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,86,129,130,40,93,34,17,64,201,98,55,59,85,152,42,22,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom011_length : frame20ConcreteAtom011.length = 128 := by rfl
def frame20ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,141,178,221,10,221,58,66,119,190,203,197,11,7,91,212,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,112,235,45,170,148,213,51,182,22,217,42,177,237,216,75,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49,46,127,92,190,44,80,93,10,200,205,79,240,208,26,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,136,184,73,120,220,18,66,92,6,168,116,159,207,91,29,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom012_length : frame20ConcreteAtom012.length = 128 := by rfl
def frame20ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,218,70,144,53,185,89,48,9,51,194,184,115,10,224,167,125,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,219,148,145,30,74,214,250,2,209,131,229,65,103,134,35,63,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,54,152,134,37,237,144,76,60,193,46,161,88,81,200,6,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,2,73,97,56,57,101,3,31,47,189,84,62,75,38,121,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom013_length : frame20ConcreteAtom013.length = 128 := by rfl
def frame20ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,212,69,218,21,152,17,109,17,50,47,115,92,146,34,193,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,223,29,227,111,132,140,70,8,123,19,220,30,62,26,102,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,100,235,208,117,132,56,9,85,114,105,125,20,40,123,171,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,113,255,152,63,116,243,80,20,153,16,149,39,130,122,195,29,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom014_length : frame20ConcreteAtom014.length = 128 := by rfl
def frame20ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,134,58,128,64,116,101,168,37,133,95,0,57,27,207,12,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,213,26,6,160,123,21,77,246,60,71,74,22,131,105,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,134,160,124,113,7,83,73,41,10,241,44,88,237,86,201,87,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,135,77,60,87,87,82,224,117,186,34,141,99,130,101,109,94,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom015_length : frame20ConcreteAtom015.length = 128 := by rfl
def frame20ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,28,112,162,89,186,210,218,81,32,86,86,2,209,210,121,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,68,39,30,66,231,160,82,12,34,236,232,109,151,28,33,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,150,79,191,1,123,75,118,80,23,51,156,70,99,4,91,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,161,18,50,43,159,211,136,39,247,135,30,35,255,219,53,28,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom016_length : frame20ConcreteAtom016.length = 128 := by rfl
def frame20ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,137,1,202,2,55,177,45,20,185,102,123,119,103,52,6,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame20ConcreteAtom017_length : frame20ConcreteAtom017.length = 39 := by rfl
def frame20Concrete : Bytes := frame20ConcreteAtom000 ++ frame20ConcreteAtom001 ++ (frame20ConcreteAtom002 ++ frame20ConcreteAtom003 ++ frame20ConcreteAtom004 ++ frame20ConcreteAtom005 ++ frame20ConcreteAtom006 ++ frame20ConcreteAtom007 ++ frame20ConcreteAtom008 ++ frame20ConcreteAtom009)
def frame20ConcreteRight : Bytes := (frame20ConcreteAtom010 ++ frame20ConcreteAtom011 ++ frame20ConcreteAtom012 ++ frame20ConcreteAtom013 ++ frame20ConcreteAtom014 ++ frame20ConcreteAtom015 ++ frame20ConcreteAtom016 ++ frame20ConcreteAtom017)
theorem frame20ConcreteRight_source : request0061 = frame20ConcreteRight := by rfl
attribute [local irreducible] frame20ConcreteAtom000 frame20ConcreteAtom001 frame20ConcreteAtom002 frame20ConcreteAtom003 frame20ConcreteAtom004 frame20ConcreteAtom005 frame20ConcreteAtom006 frame20ConcreteAtom007 frame20ConcreteAtom008 frame20ConcreteAtom009 frame20ConcreteAtom010 frame20ConcreteAtom011 frame20ConcreteAtom012 frame20ConcreteAtom013 frame20ConcreteAtom014 frame20ConcreteAtom015 frame20ConcreteAtom016 frame20ConcreteAtom017
theorem frame20ConcreteCell000 : slice frame20Concrete 0 64 = slice frame20ConcreteRight 0 64 := by
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom000, frame20ConcreteAtom001, frame20ConcreteAtom002, frame20ConcreteAtom010, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell001 : slice frame20Concrete 64 64 = slice frame20ConcreteRight 64 64 := by
  have dL0 : frame20ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom002, frame20ConcreteAtom010, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell002 : slice frame20Concrete 128 64 = slice frame20ConcreteRight 128 64 := by
  have dL0 : frame20ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom002, frame20ConcreteAtom003, frame20ConcreteAtom011, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell003 : slice frame20Concrete 192 64 = slice frame20ConcreteRight 192 64 := by
  have dL0 : frame20ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom003, frame20ConcreteAtom011, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell004 : slice frame20Concrete 256 64 = slice frame20ConcreteRight 256 64 := by
  have dL0 : frame20ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom003, frame20ConcreteAtom004, frame20ConcreteAtom012, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell005 : slice frame20Concrete 320 64 = slice frame20ConcreteRight 320 64 := by
  have dL0 : frame20ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dL3 : frame20ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom003_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom004, frame20ConcreteAtom012, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell006 : slice frame20Concrete 384 64 = slice frame20ConcreteRight 384 64 := by
  have dL0 : frame20ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dL3 : frame20ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom003_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  have dR2 : frame20ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom012_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom004, frame20ConcreteAtom005, frame20ConcreteAtom013, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell007 : slice frame20Concrete 448 64 = slice frame20ConcreteRight 448 64 := by
  have dL0 : frame20ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dL3 : frame20ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom003_length] <;> omega)
  have dL4 : frame20ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom004_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  have dR2 : frame20ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom012_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom005, frame20ConcreteAtom013, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell008 : slice frame20Concrete 512 64 = slice frame20ConcreteRight 512 64 := by
  have dL0 : frame20ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dL3 : frame20ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom003_length] <;> omega)
  have dL4 : frame20ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom004_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  have dR2 : frame20ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom012_length] <;> omega)
  have dR3 : frame20ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom013_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom005, frame20ConcreteAtom006, frame20ConcreteAtom014, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell009 : slice frame20Concrete 576 64 = slice frame20ConcreteRight 576 64 := by
  have dL0 : frame20ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dL3 : frame20ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom003_length] <;> omega)
  have dL4 : frame20ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom004_length] <;> omega)
  have dL5 : frame20ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom005_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  have dR2 : frame20ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom012_length] <;> omega)
  have dR3 : frame20ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom013_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom006, frame20ConcreteAtom014, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell010 : slice frame20Concrete 640 64 = slice frame20ConcreteRight 640 64 := by
  have dL0 : frame20ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dL3 : frame20ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom003_length] <;> omega)
  have dL4 : frame20ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom004_length] <;> omega)
  have dL5 : frame20ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom005_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  have dR2 : frame20ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom012_length] <;> omega)
  have dR3 : frame20ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom013_length] <;> omega)
  have dR4 : frame20ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom014_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom006, frame20ConcreteAtom007, frame20ConcreteAtom015, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell011 : slice frame20Concrete 704 64 = slice frame20ConcreteRight 704 64 := by
  have dL0 : frame20ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dL3 : frame20ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom003_length] <;> omega)
  have dL4 : frame20ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom004_length] <;> omega)
  have dL5 : frame20ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom005_length] <;> omega)
  have dL6 : frame20ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom006_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  have dR2 : frame20ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom012_length] <;> omega)
  have dR3 : frame20ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom013_length] <;> omega)
  have dR4 : frame20ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom014_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom007, frame20ConcreteAtom015, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell012 : slice frame20Concrete 768 64 = slice frame20ConcreteRight 768 64 := by
  have dL0 : frame20ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dL3 : frame20ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom003_length] <;> omega)
  have dL4 : frame20ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom004_length] <;> omega)
  have dL5 : frame20ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom005_length] <;> omega)
  have dL6 : frame20ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom006_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  have dR2 : frame20ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom012_length] <;> omega)
  have dR3 : frame20ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom013_length] <;> omega)
  have dR4 : frame20ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom014_length] <;> omega)
  have dR5 : frame20ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom015_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom007, frame20ConcreteAtom008, frame20ConcreteAtom016, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell013 : slice frame20Concrete 832 64 = slice frame20ConcreteRight 832 64 := by
  have dL0 : frame20ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dL3 : frame20ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom003_length] <;> omega)
  have dL4 : frame20ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom004_length] <;> omega)
  have dL5 : frame20ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom005_length] <;> omega)
  have dL6 : frame20ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom006_length] <;> omega)
  have dL7 : frame20ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom007_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  have dR2 : frame20ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom012_length] <;> omega)
  have dR3 : frame20ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom013_length] <;> omega)
  have dR4 : frame20ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom014_length] <;> omega)
  have dR5 : frame20ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom015_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom008, frame20ConcreteAtom016, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20ConcreteCell014 : slice frame20Concrete 896 64 = slice frame20ConcreteRight 896 64 := by
  have dL0 : frame20ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom000_length] <;> omega)
  have dL1 : frame20ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom001_length] <;> omega)
  have dL2 : frame20ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom002_length] <;> omega)
  have dL3 : frame20ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom003_length] <;> omega)
  have dL4 : frame20ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom004_length] <;> omega)
  have dL5 : frame20ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom005_length] <;> omega)
  have dL6 : frame20ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom006_length] <;> omega)
  have dL7 : frame20ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom007_length] <;> omega)
  have dR0 : frame20ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom010_length] <;> omega)
  have dR1 : frame20ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom011_length] <;> omega)
  have dR2 : frame20ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom012_length] <;> omega)
  have dR3 : frame20ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom013_length] <;> omega)
  have dR4 : frame20ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom014_length] <;> omega)
  have dR5 : frame20ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom015_length] <;> omega)
  have dR6 : frame20ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame20ConcreteAtom016_length] <;> omega)
  simp only [slice, frame20Concrete, frame20ConcreteRight, frame20ConcreteAtom008, frame20ConcreteAtom009, frame20ConcreteAtom017, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame20Concrete_eq : frame20Concrete = request0061 := by
  rw [frame20ConcreteRight_source]
  apply eq_from_slices 15 64 _ _ (by simp only [frame20Concrete, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame20ConcreteRight, frame20ConcreteAtom000_length, frame20ConcreteAtom001_length, frame20ConcreteAtom002_length, frame20ConcreteAtom003_length, frame20ConcreteAtom004_length, frame20ConcreteAtom005_length, frame20ConcreteAtom006_length, frame20ConcreteAtom007_length, frame20ConcreteAtom008_length, frame20ConcreteAtom009_length, frame20ConcreteAtom010_length, frame20ConcreteAtom011_length, frame20ConcreteAtom012_length, frame20ConcreteAtom013_length, frame20ConcreteAtom014_length, frame20ConcreteAtom015_length, frame20ConcreteAtom016_length, frame20ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame20ConcreteCell000
  · exact frame20ConcreteCell001
  · exact frame20ConcreteCell002
  · exact frame20ConcreteCell003
  · exact frame20ConcreteCell004
  · exact frame20ConcreteCell005
  · exact frame20ConcreteCell006
  · exact frame20ConcreteCell007
  · exact frame20ConcreteCell008
  · exact frame20ConcreteCell009
  · exact frame20ConcreteCell010
  · exact frame20ConcreteCell011
  · exact frame20ConcreteCell012
  · exact frame20ConcreteCell013
  · exact frame20ConcreteCell014
attribute [local irreducible] sem20MessageBytes
theorem frame20Address : RawTranscriptFrameBytes.absorb reply0060 20 row20Carrier.val = request0061 := by
  have stateBytes : bytes reply0060 = octets [14,32,156,185,147,61,181,110,57,88,203,81,232,32,37,120,0,202,242,219,70,147,26,72,190,52,100,96,246,10,241,163] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row20Carrier sem20MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame20Concrete_eq
#print axioms row20Erased
#print axioms frame20Address
end AspisRefine.Pinned
