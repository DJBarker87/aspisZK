import AspisPinnedSemanticMessage22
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
theorem frame22Model_bytes : rowBytes pinnedParsed 22 = sem22MessageBytes := by
  change (pinnedParsed.semantic[22]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem22Logical_bytes
theorem frame22Bound : sem22MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem22MessageBytes.length ≤ 3717
  simp only [sem22MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row22Carrier : SelectedTranscriptParams.Message := ⟨sem22MessageBytes,frame22Bound⟩
theorem row22Erased : LiteralTranscript.erase (pinnedInput.proof 22) = .payload row22Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 22) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (22:Nat) ≠ 0), ite_eq_left (by omega : (22:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame22Model_bytes]
  have bounded : Messages.bounded sem22MessageBytes = row22Carrier := Subtype.ext (Messages.bounded_exact _ frame22Bound)
  rw [bounded]
  rfl
def frame22ConcreteAtom000 : Bytes := octets [165,115,221,60,115,213,144,31,218,210,150,206,167,26,110,199,247,63,164,130,163,64,166,15,123,160,201,185,165,228,96,131]
theorem frame22ConcreteAtom000_length : frame22ConcreteAtom000.length = 32 := by rfl
def frame22ConcreteAtom001 : Bytes := octets [0,182]
theorem frame22ConcreteAtom001_length : frame22ConcreteAtom001.length = 2 := by rfl
def frame22ConcreteAtom002 : Bytes := octets [2,128,3,0,0,54,9,231,14,24,144,179,60,127,168,221,49,173,2,1,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,216,236,191,61,198,229,198,89,206,214,245,53,183,18,218,112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,174,174,76,66,156,246,187,127,255,186,191,10,151,34,250,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,168,63,38,123,156,57,134,60,221,103,199,12,226,235,106,95,0,0,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom002_length : frame22ConcreteAtom002.length = 128 := by rfl
def frame22ConcreteAtom003 : Bytes := octets [0,0,0,0,0,16,210,134,21,117,26,115,26,221,95,67,108,29,201,81,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,232,66,52,62,223,249,242,96,183,52,27,26,98,60,64,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,187,158,91,102,94,83,69,21,153,173,242,122,58,148,149,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,175,142,94,34,7,74,217,69,7,160,216,33,233,91,216,43,0,0,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom003_length : frame22ConcreteAtom003.length = 128 := by rfl
def frame22ConcreteAtom004 : Bytes := octets [0,0,0,0,0,14,152,76,64,187,253,210,32,75,27,230,114,78,152,83,117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,157,25,45,59,34,226,148,100,72,44,45,19,119,63,66,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,51,206,189,99,253,108,191,0,115,175,89,113,181,253,217,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,77,33,64,51,157,73,125,3,83,112,73,105,42,240,221,21,0,0,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom004_length : frame22ConcreteAtom004.length = 128 := by rfl
def frame22ConcreteAtom005 : Bytes := octets [0,0,0,0,0,170,38,143,25,255,226,229,9,47,179,170,46,129,241,17,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,218,88,96,124,156,2,120,118,164,44,97,64,163,244,195,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,221,178,93,38,12,136,67,99,225,180,174,85,117,111,122,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,200,7,98,97,4,5,92,66,10,36,96,69,10,162,67,0,0,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom005_length : frame22ConcreteAtom005.length = 128 := by rfl
def frame22ConcreteAtom006 : Bytes := octets [0,0,0,0,0,179,3,189,17,185,21,217,61,30,193,208,74,203,242,69,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,115,127,138,97,156,51,173,64,168,79,198,121,100,97,228,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,231,28,186,126,252,60,95,118,57,85,191,103,71,177,232,115,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,184,208,110,76,102,218,5,99,198,26,90,117,78,196,147,89,0,0,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom006_length : frame22ConcreteAtom006.length = 128 := by rfl
def frame22ConcreteAtom007 : Bytes := octets [0,0,0,0,0,46,72,235,15,51,222,122,66,64,113,92,100,156,204,9,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,238,62,241,20,17,59,49,87,62,93,188,70,233,83,103,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,153,87,95,106,87,181,107,149,130,129,67,234,155,119,44,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,239,181,108,119,41,110,193,93,134,223,177,89,192,221,69,109,0,0,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom007_length : frame22ConcreteAtom007.length = 128 := by rfl
def frame22ConcreteAtom008 : Bytes := octets [0,0,0,0,0,79,119,58,77,249,177,236,114,152,232,77,19,89,244,16,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,143,115,0,245,32,13,31,13,84,68,38,86,103,10,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,114,126,98,108,145,75,73,109,90,215,197,50,128,148,76,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,171,164,70,96,195,28,8,5,27,156,99,77,207,140,146,113,0,0,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom008_length : frame22ConcreteAtom008.length = 128 := by rfl
def frame22ConcreteAtom009 : Bytes := octets [0,0,0,0,0]
theorem frame22ConcreteAtom009_length : frame22ConcreteAtom009.length = 5 := by rfl
def frame22ConcreteAtom010 : Bytes := octets [165,115,221,60,115,213,144,31,218,210,150,206,167,26,110,199,247,63,164,130,163,64,166,15,123,160,201,185,165,228,96,131,0,182,2,128,3,0,0,54,9,231,14,24,144,179,60,127,168,221,49,173,2,1,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,216,236,191,61,198,229,198,89,206,214,245,53,183,18,218,112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,174,174,76,66,156,246,187,127,255,186,191,10,151,34,250,62,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom010_length : frame22ConcreteAtom010.length = 128 := by rfl
def frame22ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,168,63,38,123,156,57,134,60,221,103,199,12,226,235,106,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,210,134,21,117,26,115,26,221,95,67,108,29,201,81,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,232,66,52,62,223,249,242,96,183,52,27,26,98,60,64,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,187,158,91,102,94,83,69,21,153,173,242,122,58,148,149,95,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom011_length : frame22ConcreteAtom011.length = 128 := by rfl
def frame22ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,175,142,94,34,7,74,217,69,7,160,216,33,233,91,216,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,152,76,64,187,253,210,32,75,27,230,114,78,152,83,117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,157,25,45,59,34,226,148,100,72,44,45,19,119,63,66,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,51,206,189,99,253,108,191,0,115,175,89,113,181,253,217,99,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom012_length : frame22ConcreteAtom012.length = 128 := by rfl
def frame22ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,77,33,64,51,157,73,125,3,83,112,73,105,42,240,221,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,170,38,143,25,255,226,229,9,47,179,170,46,129,241,17,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,218,88,96,124,156,2,120,118,164,44,97,64,163,244,195,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,221,178,93,38,12,136,67,99,225,180,174,85,117,111,122,29,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom013_length : frame22ConcreteAtom013.length = 128 := by rfl
def frame22ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,33,200,7,98,97,4,5,92,66,10,36,96,69,10,162,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,179,3,189,17,185,21,217,61,30,193,208,74,203,242,69,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,115,127,138,97,156,51,173,64,168,79,198,121,100,97,228,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,231,28,186,126,252,60,95,118,57,85,191,103,71,177,232,115,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom014_length : frame22ConcreteAtom014.length = 128 := by rfl
def frame22ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,184,208,110,76,102,218,5,99,198,26,90,117,78,196,147,89,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,46,72,235,15,51,222,122,66,64,113,92,100,156,204,9,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,238,62,241,20,17,59,49,87,62,93,188,70,233,83,103,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,19,153,87,95,106,87,181,107,149,130,129,67,234,155,119,44,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom015_length : frame22ConcreteAtom015.length = 128 := by rfl
def frame22ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,239,181,108,119,41,110,193,93,134,223,177,89,192,221,69,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,79,119,58,77,249,177,236,114,152,232,77,19,89,244,16,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,143,115,0,245,32,13,31,13,84,68,38,86,103,10,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,114,126,98,108,145,75,73,109,90,215,197,50,128,148,76,50,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom016_length : frame22ConcreteAtom016.length = 128 := by rfl
def frame22ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,171,164,70,96,195,28,8,5,27,156,99,77,207,140,146,113,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame22ConcreteAtom017_length : frame22ConcreteAtom017.length = 39 := by rfl
def frame22Concrete : Bytes := frame22ConcreteAtom000 ++ frame22ConcreteAtom001 ++ (frame22ConcreteAtom002 ++ frame22ConcreteAtom003 ++ frame22ConcreteAtom004 ++ frame22ConcreteAtom005 ++ frame22ConcreteAtom006 ++ frame22ConcreteAtom007 ++ frame22ConcreteAtom008 ++ frame22ConcreteAtom009)
def frame22ConcreteRight : Bytes := (frame22ConcreteAtom010 ++ frame22ConcreteAtom011 ++ frame22ConcreteAtom012 ++ frame22ConcreteAtom013 ++ frame22ConcreteAtom014 ++ frame22ConcreteAtom015 ++ frame22ConcreteAtom016 ++ frame22ConcreteAtom017)
theorem frame22ConcreteRight_source : request0067 = frame22ConcreteRight := by rfl
attribute [local irreducible] frame22ConcreteAtom000 frame22ConcreteAtom001 frame22ConcreteAtom002 frame22ConcreteAtom003 frame22ConcreteAtom004 frame22ConcreteAtom005 frame22ConcreteAtom006 frame22ConcreteAtom007 frame22ConcreteAtom008 frame22ConcreteAtom009 frame22ConcreteAtom010 frame22ConcreteAtom011 frame22ConcreteAtom012 frame22ConcreteAtom013 frame22ConcreteAtom014 frame22ConcreteAtom015 frame22ConcreteAtom016 frame22ConcreteAtom017
theorem frame22ConcreteCell000 : slice frame22Concrete 0 64 = slice frame22ConcreteRight 0 64 := by
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom000, frame22ConcreteAtom001, frame22ConcreteAtom002, frame22ConcreteAtom010, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell001 : slice frame22Concrete 64 64 = slice frame22ConcreteRight 64 64 := by
  have dL0 : frame22ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom002, frame22ConcreteAtom010, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell002 : slice frame22Concrete 128 64 = slice frame22ConcreteRight 128 64 := by
  have dL0 : frame22ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom002, frame22ConcreteAtom003, frame22ConcreteAtom011, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell003 : slice frame22Concrete 192 64 = slice frame22ConcreteRight 192 64 := by
  have dL0 : frame22ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom003, frame22ConcreteAtom011, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell004 : slice frame22Concrete 256 64 = slice frame22ConcreteRight 256 64 := by
  have dL0 : frame22ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom003, frame22ConcreteAtom004, frame22ConcreteAtom012, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell005 : slice frame22Concrete 320 64 = slice frame22ConcreteRight 320 64 := by
  have dL0 : frame22ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dL3 : frame22ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom003_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom004, frame22ConcreteAtom012, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell006 : slice frame22Concrete 384 64 = slice frame22ConcreteRight 384 64 := by
  have dL0 : frame22ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dL3 : frame22ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom003_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  have dR2 : frame22ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom012_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom004, frame22ConcreteAtom005, frame22ConcreteAtom013, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell007 : slice frame22Concrete 448 64 = slice frame22ConcreteRight 448 64 := by
  have dL0 : frame22ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dL3 : frame22ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom003_length] <;> omega)
  have dL4 : frame22ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom004_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  have dR2 : frame22ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom012_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom005, frame22ConcreteAtom013, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell008 : slice frame22Concrete 512 64 = slice frame22ConcreteRight 512 64 := by
  have dL0 : frame22ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dL3 : frame22ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom003_length] <;> omega)
  have dL4 : frame22ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom004_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  have dR2 : frame22ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom012_length] <;> omega)
  have dR3 : frame22ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom013_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom005, frame22ConcreteAtom006, frame22ConcreteAtom014, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell009 : slice frame22Concrete 576 64 = slice frame22ConcreteRight 576 64 := by
  have dL0 : frame22ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dL3 : frame22ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom003_length] <;> omega)
  have dL4 : frame22ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom004_length] <;> omega)
  have dL5 : frame22ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom005_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  have dR2 : frame22ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom012_length] <;> omega)
  have dR3 : frame22ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom013_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom006, frame22ConcreteAtom014, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell010 : slice frame22Concrete 640 64 = slice frame22ConcreteRight 640 64 := by
  have dL0 : frame22ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dL3 : frame22ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom003_length] <;> omega)
  have dL4 : frame22ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom004_length] <;> omega)
  have dL5 : frame22ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom005_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  have dR2 : frame22ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom012_length] <;> omega)
  have dR3 : frame22ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom013_length] <;> omega)
  have dR4 : frame22ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom014_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom006, frame22ConcreteAtom007, frame22ConcreteAtom015, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell011 : slice frame22Concrete 704 64 = slice frame22ConcreteRight 704 64 := by
  have dL0 : frame22ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dL3 : frame22ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom003_length] <;> omega)
  have dL4 : frame22ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom004_length] <;> omega)
  have dL5 : frame22ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom005_length] <;> omega)
  have dL6 : frame22ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom006_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  have dR2 : frame22ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom012_length] <;> omega)
  have dR3 : frame22ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom013_length] <;> omega)
  have dR4 : frame22ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom014_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom007, frame22ConcreteAtom015, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell012 : slice frame22Concrete 768 64 = slice frame22ConcreteRight 768 64 := by
  have dL0 : frame22ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dL3 : frame22ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom003_length] <;> omega)
  have dL4 : frame22ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom004_length] <;> omega)
  have dL5 : frame22ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom005_length] <;> omega)
  have dL6 : frame22ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom006_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  have dR2 : frame22ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom012_length] <;> omega)
  have dR3 : frame22ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom013_length] <;> omega)
  have dR4 : frame22ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom014_length] <;> omega)
  have dR5 : frame22ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom015_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom007, frame22ConcreteAtom008, frame22ConcreteAtom016, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell013 : slice frame22Concrete 832 64 = slice frame22ConcreteRight 832 64 := by
  have dL0 : frame22ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dL3 : frame22ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom003_length] <;> omega)
  have dL4 : frame22ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom004_length] <;> omega)
  have dL5 : frame22ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom005_length] <;> omega)
  have dL6 : frame22ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom006_length] <;> omega)
  have dL7 : frame22ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom007_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  have dR2 : frame22ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom012_length] <;> omega)
  have dR3 : frame22ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom013_length] <;> omega)
  have dR4 : frame22ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom014_length] <;> omega)
  have dR5 : frame22ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom015_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom008, frame22ConcreteAtom016, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22ConcreteCell014 : slice frame22Concrete 896 64 = slice frame22ConcreteRight 896 64 := by
  have dL0 : frame22ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom000_length] <;> omega)
  have dL1 : frame22ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom001_length] <;> omega)
  have dL2 : frame22ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom002_length] <;> omega)
  have dL3 : frame22ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom003_length] <;> omega)
  have dL4 : frame22ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom004_length] <;> omega)
  have dL5 : frame22ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom005_length] <;> omega)
  have dL6 : frame22ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom006_length] <;> omega)
  have dL7 : frame22ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom007_length] <;> omega)
  have dR0 : frame22ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom010_length] <;> omega)
  have dR1 : frame22ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom011_length] <;> omega)
  have dR2 : frame22ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom012_length] <;> omega)
  have dR3 : frame22ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom013_length] <;> omega)
  have dR4 : frame22ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom014_length] <;> omega)
  have dR5 : frame22ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom015_length] <;> omega)
  have dR6 : frame22ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame22ConcreteAtom016_length] <;> omega)
  simp only [slice, frame22Concrete, frame22ConcreteRight, frame22ConcreteAtom008, frame22ConcreteAtom009, frame22ConcreteAtom017, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame22Concrete_eq : frame22Concrete = request0067 := by
  rw [frame22ConcreteRight_source]
  apply eq_from_slices 15 64 _ _ (by simp only [frame22Concrete, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame22ConcreteRight, frame22ConcreteAtom000_length, frame22ConcreteAtom001_length, frame22ConcreteAtom002_length, frame22ConcreteAtom003_length, frame22ConcreteAtom004_length, frame22ConcreteAtom005_length, frame22ConcreteAtom006_length, frame22ConcreteAtom007_length, frame22ConcreteAtom008_length, frame22ConcreteAtom009_length, frame22ConcreteAtom010_length, frame22ConcreteAtom011_length, frame22ConcreteAtom012_length, frame22ConcreteAtom013_length, frame22ConcreteAtom014_length, frame22ConcreteAtom015_length, frame22ConcreteAtom016_length, frame22ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame22ConcreteCell000
  · exact frame22ConcreteCell001
  · exact frame22ConcreteCell002
  · exact frame22ConcreteCell003
  · exact frame22ConcreteCell004
  · exact frame22ConcreteCell005
  · exact frame22ConcreteCell006
  · exact frame22ConcreteCell007
  · exact frame22ConcreteCell008
  · exact frame22ConcreteCell009
  · exact frame22ConcreteCell010
  · exact frame22ConcreteCell011
  · exact frame22ConcreteCell012
  · exact frame22ConcreteCell013
  · exact frame22ConcreteCell014
attribute [local irreducible] sem22MessageBytes
theorem frame22Address : RawTranscriptFrameBytes.absorb reply0066 22 row22Carrier.val = request0067 := by
  have stateBytes : bytes reply0066 = octets [165,115,221,60,115,213,144,31,218,210,150,206,167,26,110,199,247,63,164,130,163,64,166,15,123,160,201,185,165,228,96,131] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row22Carrier sem22MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame22Concrete_eq
#print axioms row22Erased
#print axioms frame22Address
end AspisRefine.Pinned
