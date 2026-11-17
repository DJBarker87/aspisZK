import AspisPinnedSemanticMessage17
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
theorem frame17Model_bytes : rowBytes pinnedParsed 17 = sem17MessageBytes := by
  change (pinnedParsed.semantic[17]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem17Logical_bytes
theorem frame17Bound : sem17MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem17MessageBytes.length ≤ 3717
  simp only [sem17MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row17Carrier : SelectedTranscriptParams.Message := ⟨sem17MessageBytes,frame17Bound⟩
theorem row17Erased : LiteralTranscript.erase (pinnedInput.proof 17) = .payload row17Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 17) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (17:Nat) ≠ 0), ite_eq_left (by omega : (17:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame17Model_bytes]
  have bounded : Messages.bounded sem17MessageBytes = row17Carrier := Subtype.ext (Messages.bounded_exact _ frame17Bound)
  rw [bounded]
  rfl
def frame17ConcreteAtom000 : Bytes := octets [211,31,127,222,124,196,33,155,198,44,104,210,20,230,166,64,152,146,107,164,123,37,129,107,100,88,42,144,193,121,254,99]
theorem frame17ConcreteAtom000_length : frame17ConcreteAtom000.length = 32 := by rfl
def frame17ConcreteAtom001 : Bytes := octets [0,177]
theorem frame17ConcreteAtom001_length : frame17ConcreteAtom001.length = 2 := by rfl
def frame17ConcreteAtom002 : Bytes := octets [2,128,3,0,0,129,6,30,121,68,19,237,1,76,131,115,120,189,135,39,127,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,91,130,213,127,118,187,101,116,185,97,170,55,224,223,193,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131,219,154,99,117,208,103,56,176,146,240,25,143,249,198,93,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,183,54,46,99,247,61,29,115,101,59,237,111,179,74,152,56,0,0,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom002_length : frame17ConcreteAtom002.length = 128 := by rfl
def frame17ConcreteAtom003 : Bytes := octets [0,0,0,0,0,221,196,7,8,115,141,50,32,141,103,197,22,45,41,170,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,172,132,95,47,131,18,29,71,127,108,221,108,39,149,247,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,252,172,79,113,31,21,92,127,241,60,88,94,241,206,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,152,108,47,149,8,73,89,121,199,250,85,119,119,214,46,0,0,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom003_length : frame17ConcreteAtom003.length = 128 := by rfl
def frame17ConcreteAtom004 : Bytes := octets [0,0,0,0,0,229,227,7,9,94,189,212,54,245,114,54,52,171,50,244,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,233,139,247,89,255,135,225,11,174,219,170,11,161,19,202,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,160,107,48,113,200,115,35,178,145,121,85,248,204,89,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,241,28,33,155,19,28,60,43,119,171,51,229,8,215,70,0,0,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom004_length : frame17ConcreteAtom004.length = 128 := by rfl
def frame17ConcreteAtom005 : Bytes := octets [0,0,0,0,0,236,61,118,72,37,202,118,44,27,169,206,14,220,53,225,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,217,61,193,89,253,0,15,115,76,181,28,114,76,227,1,76,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,78,107,27,153,241,80,8,149,100,112,28,74,46,137,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,113,240,29,56,131,179,203,5,14,240,70,76,199,94,58,28,0,0,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom005_length : frame17ConcreteAtom005.length = 128 := by rfl
def frame17ConcreteAtom006 : Bytes := octets [0,0,0,0,0,95,35,205,117,0,38,137,113,71,201,217,66,48,151,195,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,124,3,56,78,114,127,79,30,199,59,77,209,71,198,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,85,129,158,123,95,98,158,101,77,110,221,49,120,244,69,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,234,117,195,8,180,161,82,106,194,148,191,30,197,137,52,66,0,0,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom006_length : frame17ConcreteAtom006.length = 128 := by rfl
def frame17ConcreteAtom007 : Bytes := octets [0,0,0,0,0,30,77,41,66,138,11,220,12,30,35,57,109,147,232,143,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,231,79,126,31,148,33,133,74,78,89,71,0,219,103,151,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,140,74,244,126,160,203,146,76,0,217,149,9,224,48,117,88,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,63,7,188,120,139,168,232,27,172,216,176,92,169,73,60,53,0,0,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom007_length : frame17ConcreteAtom007.length = 128 := by rfl
def frame17ConcreteAtom008 : Bytes := octets [0,0,0,0,0,198,232,196,0,133,191,54,34,4,46,218,45,77,37,186,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,235,207,63,4,3,115,51,12,28,102,58,108,135,211,100,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,101,191,252,53,146,194,128,113,106,112,134,105,77,176,115,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,159,159,77,14,23,204,120,105,85,114,160,47,129,30,209,29,0,0,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom008_length : frame17ConcreteAtom008.length = 128 := by rfl
def frame17ConcreteAtom009 : Bytes := octets [0,0,0,0,0]
theorem frame17ConcreteAtom009_length : frame17ConcreteAtom009.length = 5 := by rfl
def frame17ConcreteAtom010 : Bytes := octets [211,31,127,222,124,196,33,155,198,44,104,210,20,230,166,64,152,146,107,164,123,37,129,107,100,88,42,144,193,121,254,99,0,177,2,128,3,0,0,129,6,30,121,68,19,237,1,76,131,115,120,189,135,39,127,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,91,130,213,127,118,187,101,116,185,97,170,55,224,223,193,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131,219,154,99,117,208,103,56,176,146,240,25,143,249,198,93,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom010_length : frame17ConcreteAtom010.length = 128 := by rfl
def frame17ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,183,54,46,99,247,61,29,115,101,59,237,111,179,74,152,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,221,196,7,8,115,141,50,32,141,103,197,22,45,41,170,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,172,132,95,47,131,18,29,71,127,108,221,108,39,149,247,27,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,252,172,79,113,31,21,92,127,241,60,88,94,241,206,4,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom011_length : frame17ConcreteAtom011.length = 128 := by rfl
def frame17ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,10,152,108,47,149,8,73,89,121,199,250,85,119,119,214,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,229,227,7,9,94,189,212,54,245,114,54,52,171,50,244,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,233,139,247,89,255,135,225,11,174,219,170,11,161,19,202,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,160,107,48,113,200,115,35,178,145,121,85,248,204,89,52,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom012_length : frame17ConcreteAtom012.length = 128 := by rfl
def frame17ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,30,241,28,33,155,19,28,60,43,119,171,51,229,8,215,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,236,61,118,72,37,202,118,44,27,169,206,14,220,53,225,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,217,61,193,89,253,0,15,115,76,181,28,114,76,227,1,76,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,78,107,27,153,241,80,8,149,100,112,28,74,46,137,91,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom013_length : frame17ConcreteAtom013.length = 128 := by rfl
def frame17ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,113,240,29,56,131,179,203,5,14,240,70,76,199,94,58,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,95,35,205,117,0,38,137,113,71,201,217,66,48,151,195,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,124,3,56,78,114,127,79,30,199,59,77,209,71,198,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,85,129,158,123,95,98,158,101,77,110,221,49,120,244,69,69,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom014_length : frame17ConcreteAtom014.length = 128 := by rfl
def frame17ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,234,117,195,8,180,161,82,106,194,148,191,30,197,137,52,66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,77,41,66,138,11,220,12,30,35,57,109,147,232,143,31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,231,79,126,31,148,33,133,74,78,89,71,0,219,103,151,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,140,74,244,126,160,203,146,76,0,217,149,9,224,48,117,88,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom015_length : frame17ConcreteAtom015.length = 128 := by rfl
def frame17ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,63,7,188,120,139,168,232,27,172,216,176,92,169,73,60,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,198,232,196,0,133,191,54,34,4,46,218,45,77,37,186,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,235,207,63,4,3,115,51,12,28,102,58,108,135,211,100,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,101,191,252,53,146,194,128,113,106,112,134,105,77,176,115,73,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom016_length : frame17ConcreteAtom016.length = 128 := by rfl
def frame17ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,159,159,77,14,23,204,120,105,85,114,160,47,129,30,209,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame17ConcreteAtom017_length : frame17ConcreteAtom017.length = 39 := by rfl
def frame17Concrete : Bytes := frame17ConcreteAtom000 ++ frame17ConcreteAtom001 ++ (frame17ConcreteAtom002 ++ frame17ConcreteAtom003 ++ frame17ConcreteAtom004 ++ frame17ConcreteAtom005 ++ frame17ConcreteAtom006 ++ frame17ConcreteAtom007 ++ frame17ConcreteAtom008 ++ frame17ConcreteAtom009)
def frame17ConcreteRight : Bytes := (frame17ConcreteAtom010 ++ frame17ConcreteAtom011 ++ frame17ConcreteAtom012 ++ frame17ConcreteAtom013 ++ frame17ConcreteAtom014 ++ frame17ConcreteAtom015 ++ frame17ConcreteAtom016 ++ frame17ConcreteAtom017)
theorem frame17ConcreteRight_source : request0052 = frame17ConcreteRight := by rfl
attribute [local irreducible] frame17ConcreteAtom000 frame17ConcreteAtom001 frame17ConcreteAtom002 frame17ConcreteAtom003 frame17ConcreteAtom004 frame17ConcreteAtom005 frame17ConcreteAtom006 frame17ConcreteAtom007 frame17ConcreteAtom008 frame17ConcreteAtom009 frame17ConcreteAtom010 frame17ConcreteAtom011 frame17ConcreteAtom012 frame17ConcreteAtom013 frame17ConcreteAtom014 frame17ConcreteAtom015 frame17ConcreteAtom016 frame17ConcreteAtom017
theorem frame17ConcreteCell000 : slice frame17Concrete 0 64 = slice frame17ConcreteRight 0 64 := by
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom000, frame17ConcreteAtom001, frame17ConcreteAtom002, frame17ConcreteAtom010, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell001 : slice frame17Concrete 64 64 = slice frame17ConcreteRight 64 64 := by
  have dL0 : frame17ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom002, frame17ConcreteAtom010, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell002 : slice frame17Concrete 128 64 = slice frame17ConcreteRight 128 64 := by
  have dL0 : frame17ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom002, frame17ConcreteAtom003, frame17ConcreteAtom011, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell003 : slice frame17Concrete 192 64 = slice frame17ConcreteRight 192 64 := by
  have dL0 : frame17ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom003, frame17ConcreteAtom011, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell004 : slice frame17Concrete 256 64 = slice frame17ConcreteRight 256 64 := by
  have dL0 : frame17ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom003, frame17ConcreteAtom004, frame17ConcreteAtom012, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell005 : slice frame17Concrete 320 64 = slice frame17ConcreteRight 320 64 := by
  have dL0 : frame17ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dL3 : frame17ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom003_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom004, frame17ConcreteAtom012, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell006 : slice frame17Concrete 384 64 = slice frame17ConcreteRight 384 64 := by
  have dL0 : frame17ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dL3 : frame17ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom003_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  have dR2 : frame17ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom012_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom004, frame17ConcreteAtom005, frame17ConcreteAtom013, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell007 : slice frame17Concrete 448 64 = slice frame17ConcreteRight 448 64 := by
  have dL0 : frame17ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dL3 : frame17ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom003_length] <;> omega)
  have dL4 : frame17ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom004_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  have dR2 : frame17ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom012_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom005, frame17ConcreteAtom013, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell008 : slice frame17Concrete 512 64 = slice frame17ConcreteRight 512 64 := by
  have dL0 : frame17ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dL3 : frame17ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom003_length] <;> omega)
  have dL4 : frame17ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom004_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  have dR2 : frame17ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom012_length] <;> omega)
  have dR3 : frame17ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom013_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom005, frame17ConcreteAtom006, frame17ConcreteAtom014, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell009 : slice frame17Concrete 576 64 = slice frame17ConcreteRight 576 64 := by
  have dL0 : frame17ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dL3 : frame17ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom003_length] <;> omega)
  have dL4 : frame17ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom004_length] <;> omega)
  have dL5 : frame17ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom005_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  have dR2 : frame17ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom012_length] <;> omega)
  have dR3 : frame17ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom013_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom006, frame17ConcreteAtom014, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell010 : slice frame17Concrete 640 64 = slice frame17ConcreteRight 640 64 := by
  have dL0 : frame17ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dL3 : frame17ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom003_length] <;> omega)
  have dL4 : frame17ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom004_length] <;> omega)
  have dL5 : frame17ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom005_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  have dR2 : frame17ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom012_length] <;> omega)
  have dR3 : frame17ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom013_length] <;> omega)
  have dR4 : frame17ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom014_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom006, frame17ConcreteAtom007, frame17ConcreteAtom015, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell011 : slice frame17Concrete 704 64 = slice frame17ConcreteRight 704 64 := by
  have dL0 : frame17ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dL3 : frame17ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom003_length] <;> omega)
  have dL4 : frame17ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom004_length] <;> omega)
  have dL5 : frame17ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom005_length] <;> omega)
  have dL6 : frame17ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom006_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  have dR2 : frame17ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom012_length] <;> omega)
  have dR3 : frame17ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom013_length] <;> omega)
  have dR4 : frame17ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom014_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom007, frame17ConcreteAtom015, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell012 : slice frame17Concrete 768 64 = slice frame17ConcreteRight 768 64 := by
  have dL0 : frame17ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dL3 : frame17ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom003_length] <;> omega)
  have dL4 : frame17ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom004_length] <;> omega)
  have dL5 : frame17ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom005_length] <;> omega)
  have dL6 : frame17ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom006_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  have dR2 : frame17ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom012_length] <;> omega)
  have dR3 : frame17ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom013_length] <;> omega)
  have dR4 : frame17ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom014_length] <;> omega)
  have dR5 : frame17ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom015_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom007, frame17ConcreteAtom008, frame17ConcreteAtom016, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell013 : slice frame17Concrete 832 64 = slice frame17ConcreteRight 832 64 := by
  have dL0 : frame17ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dL3 : frame17ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom003_length] <;> omega)
  have dL4 : frame17ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom004_length] <;> omega)
  have dL5 : frame17ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom005_length] <;> omega)
  have dL6 : frame17ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom006_length] <;> omega)
  have dL7 : frame17ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom007_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  have dR2 : frame17ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom012_length] <;> omega)
  have dR3 : frame17ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom013_length] <;> omega)
  have dR4 : frame17ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom014_length] <;> omega)
  have dR5 : frame17ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom015_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom008, frame17ConcreteAtom016, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17ConcreteCell014 : slice frame17Concrete 896 64 = slice frame17ConcreteRight 896 64 := by
  have dL0 : frame17ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom000_length] <;> omega)
  have dL1 : frame17ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom001_length] <;> omega)
  have dL2 : frame17ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom002_length] <;> omega)
  have dL3 : frame17ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom003_length] <;> omega)
  have dL4 : frame17ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom004_length] <;> omega)
  have dL5 : frame17ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom005_length] <;> omega)
  have dL6 : frame17ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom006_length] <;> omega)
  have dL7 : frame17ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom007_length] <;> omega)
  have dR0 : frame17ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom010_length] <;> omega)
  have dR1 : frame17ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom011_length] <;> omega)
  have dR2 : frame17ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom012_length] <;> omega)
  have dR3 : frame17ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom013_length] <;> omega)
  have dR4 : frame17ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom014_length] <;> omega)
  have dR5 : frame17ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom015_length] <;> omega)
  have dR6 : frame17ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame17ConcreteAtom016_length] <;> omega)
  simp only [slice, frame17Concrete, frame17ConcreteRight, frame17ConcreteAtom008, frame17ConcreteAtom009, frame17ConcreteAtom017, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame17Concrete_eq : frame17Concrete = request0052 := by
  rw [frame17ConcreteRight_source]
  apply eq_from_slices 15 64 _ _ (by simp only [frame17Concrete, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame17ConcreteRight, frame17ConcreteAtom000_length, frame17ConcreteAtom001_length, frame17ConcreteAtom002_length, frame17ConcreteAtom003_length, frame17ConcreteAtom004_length, frame17ConcreteAtom005_length, frame17ConcreteAtom006_length, frame17ConcreteAtom007_length, frame17ConcreteAtom008_length, frame17ConcreteAtom009_length, frame17ConcreteAtom010_length, frame17ConcreteAtom011_length, frame17ConcreteAtom012_length, frame17ConcreteAtom013_length, frame17ConcreteAtom014_length, frame17ConcreteAtom015_length, frame17ConcreteAtom016_length, frame17ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame17ConcreteCell000
  · exact frame17ConcreteCell001
  · exact frame17ConcreteCell002
  · exact frame17ConcreteCell003
  · exact frame17ConcreteCell004
  · exact frame17ConcreteCell005
  · exact frame17ConcreteCell006
  · exact frame17ConcreteCell007
  · exact frame17ConcreteCell008
  · exact frame17ConcreteCell009
  · exact frame17ConcreteCell010
  · exact frame17ConcreteCell011
  · exact frame17ConcreteCell012
  · exact frame17ConcreteCell013
  · exact frame17ConcreteCell014
attribute [local irreducible] sem17MessageBytes
theorem frame17Address : RawTranscriptFrameBytes.absorb reply0051 17 row17Carrier.val = request0052 := by
  have stateBytes : bytes reply0051 = octets [211,31,127,222,124,196,33,155,198,44,104,210,20,230,166,64,152,146,107,164,123,37,129,107,100,88,42,144,193,121,254,99] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row17Carrier sem17MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame17Concrete_eq
#print axioms row17Erased
#print axioms frame17Address
end AspisRefine.Pinned
