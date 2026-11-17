import AspisPinnedSemanticMessage19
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
theorem frame19Model_bytes : rowBytes pinnedParsed 19 = sem19MessageBytes := by
  change (pinnedParsed.semantic[19]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem19Logical_bytes
theorem frame19Bound : sem19MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem19MessageBytes.length ≤ 3717
  simp only [sem19MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row19Carrier : SelectedTranscriptParams.Message := ⟨sem19MessageBytes,frame19Bound⟩
theorem row19Erased : LiteralTranscript.erase (pinnedInput.proof 19) = .payload row19Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 19) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (19:Nat) ≠ 0), ite_eq_left (by omega : (19:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame19Model_bytes]
  have bounded : Messages.bounded sem19MessageBytes = row19Carrier := Subtype.ext (Messages.bounded_exact _ frame19Bound)
  rw [bounded]
  rfl
def frame19ConcreteAtom000 : Bytes := octets [46,94,223,103,7,32,156,173,114,162,104,244,86,73,167,229,116,152,237,88,139,162,160,128,117,97,176,5,155,76,121,172]
theorem frame19ConcreteAtom000_length : frame19ConcreteAtom000.length = 32 := by rfl
def frame19ConcreteAtom001 : Bytes := octets [0,179]
theorem frame19ConcreteAtom001_length : frame19ConcreteAtom001.length = 2 := by rfl
def frame19ConcreteAtom002 : Bytes := octets [2,128,3,0,0,117,45,198,26,245,240,194,107,234,180,177,68,15,162,36,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,190,186,171,42,147,133,130,110,228,190,201,63,62,66,121,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,24,104,124,110,220,224,31,206,82,169,46,22,230,109,116,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,251,57,52,111,44,100,90,103,112,206,11,180,5,67,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom002_length : frame19ConcreteAtom002.length = 128 := by rfl
def frame19ConcreteAtom003 : Bytes := octets [0,0,0,0,0,146,103,157,88,23,62,43,4,177,203,200,111,138,215,17,116,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,241,35,229,106,107,32,91,15,251,66,43,50,22,211,185,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,253,144,117,91,28,243,76,54,225,83,135,41,117,33,175,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,156,183,222,24,177,222,128,79,185,37,163,55,125,111,204,54,0,0,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom003_length : frame19ConcreteAtom003.length = 128 := by rfl
def frame19ConcreteAtom004 : Bytes := octets [0,0,0,0,0,210,103,21,51,153,35,49,53,220,158,105,120,126,186,82,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,112,155,122,74,92,56,254,46,107,228,29,15,204,82,178,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,38,132,117,215,246,165,126,238,253,247,107,199,29,189,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,45,52,52,253,213,161,80,91,4,1,109,34,135,70,22,0,0,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom004_length : frame19ConcreteAtom004.length = 128 := by rfl
def frame19ConcreteAtom005 : Bytes := octets [0,0,0,0,0,237,110,124,95,3,53,59,120,213,176,141,83,39,251,175,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102,35,27,45,140,228,117,78,12,147,240,26,0,195,242,88,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,146,178,219,79,241,4,181,106,173,34,204,19,93,145,203,85,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,237,53,53,79,152,222,225,84,164,88,92,106,220,194,28,43,0,0,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom005_length : frame19ConcreteAtom005.length = 128 := by rfl
def frame19ConcreteAtom006 : Bytes := octets [0,0,0,0,0,49,105,196,58,129,165,30,3,23,237,216,45,111,133,207,117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,139,66,46,221,137,110,71,177,105,129,15,139,185,48,120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,187,146,191,121,113,211,80,98,184,97,58,33,57,114,243,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,99,37,221,11,160,209,223,31,40,0,237,32,153,126,170,12,0,0,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom006_length : frame19ConcreteAtom006.length = 128 := by rfl
def frame19ConcreteAtom007 : Bytes := octets [0,0,0,0,0,169,219,159,40,167,72,166,26,167,25,252,71,37,242,213,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,215,228,145,51,66,157,184,116,116,28,97,51,114,96,121,113,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,175,52,239,61,82,31,144,65,90,36,180,111,142,45,48,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,178,86,115,107,167,235,15,57,59,182,107,35,101,145,169,121,0,0,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom007_length : frame19ConcreteAtom007.length = 128 := by rfl
def frame19ConcreteAtom008 : Bytes := octets [0,0,0,0,0,80,86,211,54,240,248,238,108,217,14,49,124,80,179,105,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,99,212,12,27,20,87,115,234,241,205,121,9,60,100,83,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,31,32,108,22,34,211,64,91,254,18,125,173,224,7,87,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,89,132,65,5,18,0,126,88,11,166,140,36,230,234,6,64,0,0,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom008_length : frame19ConcreteAtom008.length = 128 := by rfl
def frame19ConcreteAtom009 : Bytes := octets [0,0,0,0,0]
theorem frame19ConcreteAtom009_length : frame19ConcreteAtom009.length = 5 := by rfl
def frame19ConcreteAtom010 : Bytes := octets [46,94,223,103,7,32,156,173,114,162,104,244,86,73,167,229,116,152,237,88,139,162,160,128,117,97,176,5,155,76,121,172,0,179,2,128,3,0,0,117,45,198,26,245,240,194,107,234,180,177,68,15,162,36,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,190,186,171,42,147,133,130,110,228,190,201,63,62,66,121,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,24,104,124,110,220,224,31,206,82,169,46,22,230,109,116,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom010_length : frame19ConcreteAtom010.length = 128 := by rfl
def frame19ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,38,251,57,52,111,44,100,90,103,112,206,11,180,5,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,146,103,157,88,23,62,43,4,177,203,200,111,138,215,17,116,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,241,35,229,106,107,32,91,15,251,66,43,50,22,211,185,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,253,144,117,91,28,243,76,54,225,83,135,41,117,33,175,73,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom011_length : frame19ConcreteAtom011.length = 128 := by rfl
def frame19ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,156,183,222,24,177,222,128,79,185,37,163,55,125,111,204,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,210,103,21,51,153,35,49,53,220,158,105,120,126,186,82,111,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,112,155,122,74,92,56,254,46,107,228,29,15,204,82,178,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8,38,132,117,215,246,165,126,238,253,247,107,199,29,189,47,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom012_length : frame19ConcreteAtom012.length = 128 := by rfl
def frame19ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,192,45,52,52,253,213,161,80,91,4,1,109,34,135,70,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,237,110,124,95,3,53,59,120,213,176,141,83,39,251,175,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102,35,27,45,140,228,117,78,12,147,240,26,0,195,242,88,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,146,178,219,79,241,4,181,106,173,34,204,19,93,145,203,85,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom013_length : frame19ConcreteAtom013.length = 128 := by rfl
def frame19ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,237,53,53,79,152,222,225,84,164,88,92,106,220,194,28,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,49,105,196,58,129,165,30,3,23,237,216,45,111,133,207,117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,139,66,46,221,137,110,71,177,105,129,15,139,185,48,120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,187,146,191,121,113,211,80,98,184,97,58,33,57,114,243,92,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom014_length : frame19ConcreteAtom014.length = 128 := by rfl
def frame19ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,99,37,221,11,160,209,223,31,40,0,237,32,153,126,170,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,169,219,159,40,167,72,166,26,167,25,252,71,37,242,213,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,215,228,145,51,66,157,184,116,116,28,97,51,114,96,121,113,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,175,52,239,61,82,31,144,65,90,36,180,111,142,45,48,12,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom015_length : frame19ConcreteAtom015.length = 128 := by rfl
def frame19ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,178,86,115,107,167,235,15,57,59,182,107,35,101,145,169,121,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,80,86,211,54,240,248,238,108,217,14,49,124,80,179,105,33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,99,212,12,27,20,87,115,234,241,205,121,9,60,100,83,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26,31,32,108,22,34,211,64,91,254,18,125,173,224,7,87,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom016_length : frame19ConcreteAtom016.length = 128 := by rfl
def frame19ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,89,132,65,5,18,0,126,88,11,166,140,36,230,234,6,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame19ConcreteAtom017_length : frame19ConcreteAtom017.length = 39 := by rfl
def frame19Concrete : Bytes := frame19ConcreteAtom000 ++ frame19ConcreteAtom001 ++ (frame19ConcreteAtom002 ++ frame19ConcreteAtom003 ++ frame19ConcreteAtom004 ++ frame19ConcreteAtom005 ++ frame19ConcreteAtom006 ++ frame19ConcreteAtom007 ++ frame19ConcreteAtom008 ++ frame19ConcreteAtom009)
def frame19ConcreteRight : Bytes := (frame19ConcreteAtom010 ++ frame19ConcreteAtom011 ++ frame19ConcreteAtom012 ++ frame19ConcreteAtom013 ++ frame19ConcreteAtom014 ++ frame19ConcreteAtom015 ++ frame19ConcreteAtom016 ++ frame19ConcreteAtom017)
theorem frame19ConcreteRight_source : request0058 = frame19ConcreteRight := by rfl
attribute [local irreducible] frame19ConcreteAtom000 frame19ConcreteAtom001 frame19ConcreteAtom002 frame19ConcreteAtom003 frame19ConcreteAtom004 frame19ConcreteAtom005 frame19ConcreteAtom006 frame19ConcreteAtom007 frame19ConcreteAtom008 frame19ConcreteAtom009 frame19ConcreteAtom010 frame19ConcreteAtom011 frame19ConcreteAtom012 frame19ConcreteAtom013 frame19ConcreteAtom014 frame19ConcreteAtom015 frame19ConcreteAtom016 frame19ConcreteAtom017
theorem frame19ConcreteCell000 : slice frame19Concrete 0 64 = slice frame19ConcreteRight 0 64 := by
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom000, frame19ConcreteAtom001, frame19ConcreteAtom002, frame19ConcreteAtom010, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell001 : slice frame19Concrete 64 64 = slice frame19ConcreteRight 64 64 := by
  have dL0 : frame19ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom002, frame19ConcreteAtom010, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell002 : slice frame19Concrete 128 64 = slice frame19ConcreteRight 128 64 := by
  have dL0 : frame19ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom002, frame19ConcreteAtom003, frame19ConcreteAtom011, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell003 : slice frame19Concrete 192 64 = slice frame19ConcreteRight 192 64 := by
  have dL0 : frame19ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom003, frame19ConcreteAtom011, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell004 : slice frame19Concrete 256 64 = slice frame19ConcreteRight 256 64 := by
  have dL0 : frame19ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom003, frame19ConcreteAtom004, frame19ConcreteAtom012, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell005 : slice frame19Concrete 320 64 = slice frame19ConcreteRight 320 64 := by
  have dL0 : frame19ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dL3 : frame19ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom003_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom004, frame19ConcreteAtom012, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell006 : slice frame19Concrete 384 64 = slice frame19ConcreteRight 384 64 := by
  have dL0 : frame19ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dL3 : frame19ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom003_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  have dR2 : frame19ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom012_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom004, frame19ConcreteAtom005, frame19ConcreteAtom013, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell007 : slice frame19Concrete 448 64 = slice frame19ConcreteRight 448 64 := by
  have dL0 : frame19ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dL3 : frame19ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom003_length] <;> omega)
  have dL4 : frame19ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom004_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  have dR2 : frame19ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom012_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom005, frame19ConcreteAtom013, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell008 : slice frame19Concrete 512 64 = slice frame19ConcreteRight 512 64 := by
  have dL0 : frame19ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dL3 : frame19ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom003_length] <;> omega)
  have dL4 : frame19ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom004_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  have dR2 : frame19ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom012_length] <;> omega)
  have dR3 : frame19ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom013_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom005, frame19ConcreteAtom006, frame19ConcreteAtom014, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell009 : slice frame19Concrete 576 64 = slice frame19ConcreteRight 576 64 := by
  have dL0 : frame19ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dL3 : frame19ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom003_length] <;> omega)
  have dL4 : frame19ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom004_length] <;> omega)
  have dL5 : frame19ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom005_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  have dR2 : frame19ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom012_length] <;> omega)
  have dR3 : frame19ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom013_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom006, frame19ConcreteAtom014, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell010 : slice frame19Concrete 640 64 = slice frame19ConcreteRight 640 64 := by
  have dL0 : frame19ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dL3 : frame19ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom003_length] <;> omega)
  have dL4 : frame19ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom004_length] <;> omega)
  have dL5 : frame19ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom005_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  have dR2 : frame19ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom012_length] <;> omega)
  have dR3 : frame19ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom013_length] <;> omega)
  have dR4 : frame19ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom014_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom006, frame19ConcreteAtom007, frame19ConcreteAtom015, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell011 : slice frame19Concrete 704 64 = slice frame19ConcreteRight 704 64 := by
  have dL0 : frame19ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dL3 : frame19ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom003_length] <;> omega)
  have dL4 : frame19ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom004_length] <;> omega)
  have dL5 : frame19ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom005_length] <;> omega)
  have dL6 : frame19ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom006_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  have dR2 : frame19ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom012_length] <;> omega)
  have dR3 : frame19ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom013_length] <;> omega)
  have dR4 : frame19ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom014_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom007, frame19ConcreteAtom015, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell012 : slice frame19Concrete 768 64 = slice frame19ConcreteRight 768 64 := by
  have dL0 : frame19ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dL3 : frame19ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom003_length] <;> omega)
  have dL4 : frame19ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom004_length] <;> omega)
  have dL5 : frame19ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom005_length] <;> omega)
  have dL6 : frame19ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom006_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  have dR2 : frame19ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom012_length] <;> omega)
  have dR3 : frame19ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom013_length] <;> omega)
  have dR4 : frame19ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom014_length] <;> omega)
  have dR5 : frame19ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom015_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom007, frame19ConcreteAtom008, frame19ConcreteAtom016, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell013 : slice frame19Concrete 832 64 = slice frame19ConcreteRight 832 64 := by
  have dL0 : frame19ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dL3 : frame19ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom003_length] <;> omega)
  have dL4 : frame19ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom004_length] <;> omega)
  have dL5 : frame19ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom005_length] <;> omega)
  have dL6 : frame19ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom006_length] <;> omega)
  have dL7 : frame19ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom007_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  have dR2 : frame19ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom012_length] <;> omega)
  have dR3 : frame19ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom013_length] <;> omega)
  have dR4 : frame19ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom014_length] <;> omega)
  have dR5 : frame19ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom015_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom008, frame19ConcreteAtom016, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19ConcreteCell014 : slice frame19Concrete 896 64 = slice frame19ConcreteRight 896 64 := by
  have dL0 : frame19ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom000_length] <;> omega)
  have dL1 : frame19ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom001_length] <;> omega)
  have dL2 : frame19ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom002_length] <;> omega)
  have dL3 : frame19ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom003_length] <;> omega)
  have dL4 : frame19ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom004_length] <;> omega)
  have dL5 : frame19ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom005_length] <;> omega)
  have dL6 : frame19ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom006_length] <;> omega)
  have dL7 : frame19ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom007_length] <;> omega)
  have dR0 : frame19ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom010_length] <;> omega)
  have dR1 : frame19ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom011_length] <;> omega)
  have dR2 : frame19ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom012_length] <;> omega)
  have dR3 : frame19ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom013_length] <;> omega)
  have dR4 : frame19ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom014_length] <;> omega)
  have dR5 : frame19ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom015_length] <;> omega)
  have dR6 : frame19ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame19ConcreteAtom016_length] <;> omega)
  simp only [slice, frame19Concrete, frame19ConcreteRight, frame19ConcreteAtom008, frame19ConcreteAtom009, frame19ConcreteAtom017, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame19Concrete_eq : frame19Concrete = request0058 := by
  rw [frame19ConcreteRight_source]
  apply eq_from_slices 15 64 _ _ (by simp only [frame19Concrete, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame19ConcreteRight, frame19ConcreteAtom000_length, frame19ConcreteAtom001_length, frame19ConcreteAtom002_length, frame19ConcreteAtom003_length, frame19ConcreteAtom004_length, frame19ConcreteAtom005_length, frame19ConcreteAtom006_length, frame19ConcreteAtom007_length, frame19ConcreteAtom008_length, frame19ConcreteAtom009_length, frame19ConcreteAtom010_length, frame19ConcreteAtom011_length, frame19ConcreteAtom012_length, frame19ConcreteAtom013_length, frame19ConcreteAtom014_length, frame19ConcreteAtom015_length, frame19ConcreteAtom016_length, frame19ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame19ConcreteCell000
  · exact frame19ConcreteCell001
  · exact frame19ConcreteCell002
  · exact frame19ConcreteCell003
  · exact frame19ConcreteCell004
  · exact frame19ConcreteCell005
  · exact frame19ConcreteCell006
  · exact frame19ConcreteCell007
  · exact frame19ConcreteCell008
  · exact frame19ConcreteCell009
  · exact frame19ConcreteCell010
  · exact frame19ConcreteCell011
  · exact frame19ConcreteCell012
  · exact frame19ConcreteCell013
  · exact frame19ConcreteCell014
attribute [local irreducible] sem19MessageBytes
theorem frame19Address : RawTranscriptFrameBytes.absorb reply0057 19 row19Carrier.val = request0058 := by
  have stateBytes : bytes reply0057 = octets [46,94,223,103,7,32,156,173,114,162,104,244,86,73,167,229,116,152,237,88,139,162,160,128,117,97,176,5,155,76,121,172] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row19Carrier sem19MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame19Concrete_eq
#print axioms row19Erased
#print axioms frame19Address
end AspisRefine.Pinned
