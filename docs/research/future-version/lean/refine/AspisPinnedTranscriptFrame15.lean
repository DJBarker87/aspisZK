import AspisPinnedSemanticMessage15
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
theorem frame15Model_bytes : rowBytes pinnedParsed 15 = sem15MessageBytes := by
  change (pinnedParsed.semantic[15]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem15Logical_bytes
theorem frame15Bound : sem15MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem15MessageBytes.length ≤ 3717
  simp only [sem15MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row15Carrier : SelectedTranscriptParams.Message := ⟨sem15MessageBytes,frame15Bound⟩
theorem row15Erased : LiteralTranscript.erase (pinnedInput.proof 15) = .payload row15Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 15) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (15:Nat) ≠ 0), ite_eq_left (by omega : (15:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame15Model_bytes]
  have bounded : Messages.bounded sem15MessageBytes = row15Carrier := Subtype.ext (Messages.bounded_exact _ frame15Bound)
  rw [bounded]
  rfl
def frame15ConcreteAtom000 : Bytes := octets [130,103,206,95,237,166,113,76,167,128,183,51,251,110,118,238,101,82,170,88,208,15,235,188,252,158,120,25,166,254,151,158]
theorem frame15ConcreteAtom000_length : frame15ConcreteAtom000.length = 32 := by rfl
def frame15ConcreteAtom001 : Bytes := octets [0,175]
theorem frame15ConcreteAtom001_length : frame15ConcreteAtom001.length = 2 := by rfl
def frame15ConcreteAtom002 : Bytes := octets [2,128,3,0,0,206,180,107,99,241,135,209,68,104,209,194,81,171,21,99,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,168,138,250,23,89,40,97,119,22,236,76,29,19,168,175,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,87,103,105,232,72,236,75,64,139,0,63,224,156,146,78,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,172,46,136,108,194,56,47,53,54,254,50,63,164,17,96,15,0,0,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom002_length : frame15ConcreteAtom002.length = 128 := by rfl
def frame15ConcreteAtom003 : Bytes := octets [0,0,0,0,0,43,65,186,88,23,144,183,101,25,83,243,54,175,162,127,97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,101,177,27,88,189,229,57,61,193,206,236,10,39,55,210,114,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,162,63,61,93,185,220,43,101,207,174,229,0,248,205,169,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,24,232,114,143,6,47,69,148,156,164,78,15,110,159,13,0,0,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom003_length : frame15ConcreteAtom003.length = 128 := by rfl
def frame15ConcreteAtom004 : Bytes := octets [0,0,0,0,0,248,153,178,87,220,55,93,108,86,58,239,122,37,151,132,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,226,59,249,112,218,25,190,88,208,163,129,53,99,214,77,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,159,101,122,33,161,115,178,71,248,178,217,33,11,206,56,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,203,244,35,120,132,168,21,98,68,116,22,83,78,61,107,0,0,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom004_length : frame15ConcreteAtom004.length = 128 := by rfl
def frame15ConcreteAtom005 : Bytes := octets [0,0,0,0,0,48,164,60,5,97,138,70,22,91,201,27,55,11,92,205,81,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,159,181,253,70,236,115,182,111,133,117,117,76,220,129,158,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,113,2,91,97,228,197,25,79,251,98,176,40,8,192,130,79,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,66,249,24,95,28,156,116,73,251,159,100,120,98,38,231,3,0,0,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom005_length : frame15ConcreteAtom005.length = 128 := by rfl
def frame15ConcreteAtom006 : Bytes := octets [0,0,0,0,0,71,219,235,102,50,249,131,79,29,113,214,39,164,65,144,89,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,221,16,44,135,108,126,4,24,143,4,25,236,198,196,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,222,37,214,109,76,130,108,7,18,42,181,79,146,92,198,68,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,199,62,44,47,127,238,26,109,100,227,134,86,207,65,128,82,0,0,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom006_length : frame15ConcreteAtom006.length = 128 := by rfl
def frame15ConcreteAtom007 : Bytes := octets [0,0,0,0,0,218,3,189,37,164,27,52,101,39,212,254,46,238,79,148,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,204,188,87,15,41,205,199,96,119,142,65,105,3,203,158,75,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,208,72,98,2,250,191,101,127,179,121,50,48,140,136,151,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,250,122,45,51,76,175,50,14,158,165,243,7,161,202,100,48,0,0,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom007_length : frame15ConcreteAtom007.length = 128 := by rfl
def frame15ConcreteAtom008 : Bytes := octets [0,0,0,0,0,160,2,151,117,168,140,246,85,250,106,65,81,88,64,131,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,124,59,207,29,85,202,6,125,134,47,198,78,179,162,42,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,231,17,13,90,87,104,95,66,146,24,148,5,157,28,93,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,220,206,162,17,227,212,77,96,158,217,79,91,38,176,125,59,0,0,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom008_length : frame15ConcreteAtom008.length = 128 := by rfl
def frame15ConcreteAtom009 : Bytes := octets [0,0,0,0,0]
theorem frame15ConcreteAtom009_length : frame15ConcreteAtom009.length = 5 := by rfl
def frame15ConcreteAtom010 : Bytes := octets [130,103,206,95,237,166,113,76,167,128,183,51,251,110,118,238,101,82,170,88,208,15,235,188,252,158,120,25,166,254,151,158,0,175,2,128,3,0,0,206,180,107,99,241,135,209,68,104,209,194,81,171,21,99,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,168,138,250,23,89,40,97,119,22,236,76,29,19,168,175,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,87,103,105,232,72,236,75,64,139,0,63,224,156,146,78,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom010_length : frame15ConcreteAtom010.length = 128 := by rfl
def frame15ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,172,46,136,108,194,56,47,53,54,254,50,63,164,17,96,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,65,186,88,23,144,183,101,25,83,243,54,175,162,127,97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,101,177,27,88,189,229,57,61,193,206,236,10,39,55,210,114,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,162,63,61,93,185,220,43,101,207,174,229,0,248,205,169,100,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom011_length : frame15ConcreteAtom011.length = 128 := by rfl
def frame15ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,64,24,232,114,143,6,47,69,148,156,164,78,15,110,159,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,248,153,178,87,220,55,93,108,86,58,239,122,37,151,132,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,226,59,249,112,218,25,190,88,208,163,129,53,99,214,77,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,159,101,122,33,161,115,178,71,248,178,217,33,11,206,56,69,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom012_length : frame15ConcreteAtom012.length = 128 := by rfl
def frame15ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,3,203,244,35,120,132,168,21,98,68,116,22,83,78,61,107,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,164,60,5,97,138,70,22,91,201,27,55,11,92,205,81,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,159,181,253,70,236,115,182,111,133,117,117,76,220,129,158,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,113,2,91,97,228,197,25,79,251,98,176,40,8,192,130,79,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom013_length : frame15ConcreteAtom013.length = 128 := by rfl
def frame15ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,66,249,24,95,28,156,116,73,251,159,100,120,98,38,231,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71,219,235,102,50,249,131,79,29,113,214,39,164,65,144,89,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,221,16,44,135,108,126,4,24,143,4,25,236,198,196,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,222,37,214,109,76,130,108,7,18,42,181,79,146,92,198,68,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom014_length : frame15ConcreteAtom014.length = 128 := by rfl
def frame15ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,199,62,44,47,127,238,26,109,100,227,134,86,207,65,128,82,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,218,3,189,37,164,27,52,101,39,212,254,46,238,79,148,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,204,188,87,15,41,205,199,96,119,142,65,105,3,203,158,75,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,208,72,98,2,250,191,101,127,179,121,50,48,140,136,151,34,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom015_length : frame15ConcreteAtom015.length = 128 := by rfl
def frame15ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,250,122,45,51,76,175,50,14,158,165,243,7,161,202,100,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,160,2,151,117,168,140,246,85,250,106,65,81,88,64,131,49,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,124,59,207,29,85,202,6,125,134,47,198,78,179,162,42,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,231,17,13,90,87,104,95,66,146,24,148,5,157,28,93,6,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom016_length : frame15ConcreteAtom016.length = 128 := by rfl
def frame15ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,220,206,162,17,227,212,77,96,158,217,79,91,38,176,125,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame15ConcreteAtom017_length : frame15ConcreteAtom017.length = 39 := by rfl
def frame15Concrete : Bytes := frame15ConcreteAtom000 ++ frame15ConcreteAtom001 ++ (frame15ConcreteAtom002 ++ frame15ConcreteAtom003 ++ frame15ConcreteAtom004 ++ frame15ConcreteAtom005 ++ frame15ConcreteAtom006 ++ frame15ConcreteAtom007 ++ frame15ConcreteAtom008 ++ frame15ConcreteAtom009)
def frame15ConcreteRight : Bytes := (frame15ConcreteAtom010 ++ frame15ConcreteAtom011 ++ frame15ConcreteAtom012 ++ frame15ConcreteAtom013 ++ frame15ConcreteAtom014 ++ frame15ConcreteAtom015 ++ frame15ConcreteAtom016 ++ frame15ConcreteAtom017)
theorem frame15ConcreteRight_source : request0046 = frame15ConcreteRight := by rfl
attribute [local irreducible] frame15ConcreteAtom000 frame15ConcreteAtom001 frame15ConcreteAtom002 frame15ConcreteAtom003 frame15ConcreteAtom004 frame15ConcreteAtom005 frame15ConcreteAtom006 frame15ConcreteAtom007 frame15ConcreteAtom008 frame15ConcreteAtom009 frame15ConcreteAtom010 frame15ConcreteAtom011 frame15ConcreteAtom012 frame15ConcreteAtom013 frame15ConcreteAtom014 frame15ConcreteAtom015 frame15ConcreteAtom016 frame15ConcreteAtom017
theorem frame15ConcreteCell000 : slice frame15Concrete 0 64 = slice frame15ConcreteRight 0 64 := by
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom000, frame15ConcreteAtom001, frame15ConcreteAtom002, frame15ConcreteAtom010, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell001 : slice frame15Concrete 64 64 = slice frame15ConcreteRight 64 64 := by
  have dL0 : frame15ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom002, frame15ConcreteAtom010, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell002 : slice frame15Concrete 128 64 = slice frame15ConcreteRight 128 64 := by
  have dL0 : frame15ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom002, frame15ConcreteAtom003, frame15ConcreteAtom011, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell003 : slice frame15Concrete 192 64 = slice frame15ConcreteRight 192 64 := by
  have dL0 : frame15ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom003, frame15ConcreteAtom011, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell004 : slice frame15Concrete 256 64 = slice frame15ConcreteRight 256 64 := by
  have dL0 : frame15ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom003, frame15ConcreteAtom004, frame15ConcreteAtom012, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell005 : slice frame15Concrete 320 64 = slice frame15ConcreteRight 320 64 := by
  have dL0 : frame15ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dL3 : frame15ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom003_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom004, frame15ConcreteAtom012, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell006 : slice frame15Concrete 384 64 = slice frame15ConcreteRight 384 64 := by
  have dL0 : frame15ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dL3 : frame15ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom003_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  have dR2 : frame15ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom012_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom004, frame15ConcreteAtom005, frame15ConcreteAtom013, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell007 : slice frame15Concrete 448 64 = slice frame15ConcreteRight 448 64 := by
  have dL0 : frame15ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dL3 : frame15ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom003_length] <;> omega)
  have dL4 : frame15ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom004_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  have dR2 : frame15ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom012_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom005, frame15ConcreteAtom013, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell008 : slice frame15Concrete 512 64 = slice frame15ConcreteRight 512 64 := by
  have dL0 : frame15ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dL3 : frame15ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom003_length] <;> omega)
  have dL4 : frame15ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom004_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  have dR2 : frame15ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom012_length] <;> omega)
  have dR3 : frame15ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom013_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom005, frame15ConcreteAtom006, frame15ConcreteAtom014, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell009 : slice frame15Concrete 576 64 = slice frame15ConcreteRight 576 64 := by
  have dL0 : frame15ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dL3 : frame15ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom003_length] <;> omega)
  have dL4 : frame15ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom004_length] <;> omega)
  have dL5 : frame15ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom005_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  have dR2 : frame15ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom012_length] <;> omega)
  have dR3 : frame15ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom013_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom006, frame15ConcreteAtom014, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell010 : slice frame15Concrete 640 64 = slice frame15ConcreteRight 640 64 := by
  have dL0 : frame15ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dL3 : frame15ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom003_length] <;> omega)
  have dL4 : frame15ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom004_length] <;> omega)
  have dL5 : frame15ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom005_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  have dR2 : frame15ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom012_length] <;> omega)
  have dR3 : frame15ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom013_length] <;> omega)
  have dR4 : frame15ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom014_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom006, frame15ConcreteAtom007, frame15ConcreteAtom015, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell011 : slice frame15Concrete 704 64 = slice frame15ConcreteRight 704 64 := by
  have dL0 : frame15ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dL3 : frame15ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom003_length] <;> omega)
  have dL4 : frame15ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom004_length] <;> omega)
  have dL5 : frame15ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom005_length] <;> omega)
  have dL6 : frame15ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom006_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  have dR2 : frame15ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom012_length] <;> omega)
  have dR3 : frame15ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom013_length] <;> omega)
  have dR4 : frame15ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom014_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom007, frame15ConcreteAtom015, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell012 : slice frame15Concrete 768 64 = slice frame15ConcreteRight 768 64 := by
  have dL0 : frame15ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dL3 : frame15ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom003_length] <;> omega)
  have dL4 : frame15ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom004_length] <;> omega)
  have dL5 : frame15ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom005_length] <;> omega)
  have dL6 : frame15ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom006_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  have dR2 : frame15ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom012_length] <;> omega)
  have dR3 : frame15ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom013_length] <;> omega)
  have dR4 : frame15ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom014_length] <;> omega)
  have dR5 : frame15ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom015_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom007, frame15ConcreteAtom008, frame15ConcreteAtom016, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell013 : slice frame15Concrete 832 64 = slice frame15ConcreteRight 832 64 := by
  have dL0 : frame15ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dL3 : frame15ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom003_length] <;> omega)
  have dL4 : frame15ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom004_length] <;> omega)
  have dL5 : frame15ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom005_length] <;> omega)
  have dL6 : frame15ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom006_length] <;> omega)
  have dL7 : frame15ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom007_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  have dR2 : frame15ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom012_length] <;> omega)
  have dR3 : frame15ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom013_length] <;> omega)
  have dR4 : frame15ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom014_length] <;> omega)
  have dR5 : frame15ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom015_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom008, frame15ConcreteAtom016, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15ConcreteCell014 : slice frame15Concrete 896 64 = slice frame15ConcreteRight 896 64 := by
  have dL0 : frame15ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom000_length] <;> omega)
  have dL1 : frame15ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom001_length] <;> omega)
  have dL2 : frame15ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom002_length] <;> omega)
  have dL3 : frame15ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom003_length] <;> omega)
  have dL4 : frame15ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom004_length] <;> omega)
  have dL5 : frame15ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom005_length] <;> omega)
  have dL6 : frame15ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom006_length] <;> omega)
  have dL7 : frame15ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom007_length] <;> omega)
  have dR0 : frame15ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom010_length] <;> omega)
  have dR1 : frame15ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom011_length] <;> omega)
  have dR2 : frame15ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom012_length] <;> omega)
  have dR3 : frame15ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom013_length] <;> omega)
  have dR4 : frame15ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom014_length] <;> omega)
  have dR5 : frame15ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom015_length] <;> omega)
  have dR6 : frame15ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame15ConcreteAtom016_length] <;> omega)
  simp only [slice, frame15Concrete, frame15ConcreteRight, frame15ConcreteAtom008, frame15ConcreteAtom009, frame15ConcreteAtom017, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame15Concrete_eq : frame15Concrete = request0046 := by
  rw [frame15ConcreteRight_source]
  apply eq_from_slices 15 64 _ _ (by simp only [frame15Concrete, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame15ConcreteRight, frame15ConcreteAtom000_length, frame15ConcreteAtom001_length, frame15ConcreteAtom002_length, frame15ConcreteAtom003_length, frame15ConcreteAtom004_length, frame15ConcreteAtom005_length, frame15ConcreteAtom006_length, frame15ConcreteAtom007_length, frame15ConcreteAtom008_length, frame15ConcreteAtom009_length, frame15ConcreteAtom010_length, frame15ConcreteAtom011_length, frame15ConcreteAtom012_length, frame15ConcreteAtom013_length, frame15ConcreteAtom014_length, frame15ConcreteAtom015_length, frame15ConcreteAtom016_length, frame15ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame15ConcreteCell000
  · exact frame15ConcreteCell001
  · exact frame15ConcreteCell002
  · exact frame15ConcreteCell003
  · exact frame15ConcreteCell004
  · exact frame15ConcreteCell005
  · exact frame15ConcreteCell006
  · exact frame15ConcreteCell007
  · exact frame15ConcreteCell008
  · exact frame15ConcreteCell009
  · exact frame15ConcreteCell010
  · exact frame15ConcreteCell011
  · exact frame15ConcreteCell012
  · exact frame15ConcreteCell013
  · exact frame15ConcreteCell014
attribute [local irreducible] sem15MessageBytes
theorem frame15Address : RawTranscriptFrameBytes.absorb reply0045 15 row15Carrier.val = request0046 := by
  have stateBytes : bytes reply0045 = octets [130,103,206,95,237,166,113,76,167,128,183,51,251,110,118,238,101,82,170,88,208,15,235,188,252,158,120,25,166,254,151,158] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row15Carrier sem15MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame15Concrete_eq
#print axioms row15Erased
#print axioms frame15Address
end AspisRefine.Pinned
