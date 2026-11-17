import AspisPinnedOpeningMessage27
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
theorem frame27Model_bytes : rowBytes pinnedParsed 27 = row27MessageBytes := row27Model_bytes
theorem frame27Bound : row27MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change row27MessageBytes.length ≤ 3717
  simp only [row27MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row27Carrier : SelectedTranscriptParams.Message := ⟨row27MessageBytes,frame27Bound⟩
theorem row27Erased : LiteralTranscript.erase (pinnedInput.proof 27) = .payload row27Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 27) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (27:Nat) ≠ 0), ite_eq_left (by omega : (27:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame27Model_bytes]
  have bounded : Messages.bounded row27MessageBytes = row27Carrier := Subtype.ext (Messages.bounded_exact _ frame27Bound)
  rw [bounded]
  rfl
def frame27ConcreteAtom000 : Bytes := octets [188,201,93,146,134,16,33,137,197,14,6,41,201,191,56,234,231,167,87,142,254,50,125,53,51,169,130,190,98,215,138,28]
theorem frame27ConcreteAtom000_length : frame27ConcreteAtom000.length = 32 := by rfl
def frame27ConcreteAtom001 : Bytes := octets [0,187]
theorem frame27ConcreteAtom001_length : frame27ConcreteAtom001.length = 2 := by rfl
def frame27ConcreteAtom002 : Bytes := octets [160,3,0,0,203,121,139,47,253,20,130,55,228,115,156,73,176,156,14,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,94,5,198,127,185,254,184,48,191,148,55,18,8,71,18,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,229,62,156,20,78,150,198,75,192,254,169,26,140,64,68,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,196,227,45,19,152,82,254,42,180,153,73,41,19,207,163,108,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom002_length : frame27ConcreteAtom002.length = 128 := by rfl
def frame27ConcreteAtom003 : Bytes := octets [0,0,0,0,104,101,92,93,251,30,234,94,5,189,110,109,91,148,184,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,18,199,15,31,12,159,114,121,40,153,6,61,66,135,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,112,161,2,45,191,118,35,198,79,238,17,57,211,26,77,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,253,160,102,54,183,85,245,0,238,12,209,44,237,240,37,108,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom003_length : frame27ConcreteAtom003.length = 128 := by rfl
def frame27ConcreteAtom004 : Bytes := octets [0,0,0,0,14,207,109,104,158,212,17,62,102,109,167,27,223,25,31,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,194,9,46,139,149,70,99,67,255,113,31,177,39,12,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,45,94,94,202,172,171,116,7,8,195,52,192,32,147,121,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,164,0,54,137,77,3,11,98,223,181,109,139,5,235,12,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom004_length : frame27ConcreteAtom004.length = 128 := by rfl
def frame27ConcreteAtom005 : Bytes := octets [0,0,0,0,24,48,95,53,151,200,112,114,255,95,65,126,222,160,48,121,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,145,122,170,63,233,162,235,124,112,195,195,41,133,235,104,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,175,23,130,48,45,48,255,26,187,169,72,39,91,139,248,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,132,108,87,35,218,127,187,37,134,1,163,97,101,52,87,125,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom005_length : frame27ConcreteAtom005.length = 128 := by rfl
def frame27ConcreteAtom006 : Bytes := octets [0,0,0,0,214,81,115,31,8,95,55,118,22,246,216,0,9,188,38,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,227,86,51,9,214,92,48,18,84,84,205,24,32,157,178,105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,190,205,118,59,131,46,255,32,253,59,220,11,170,22,235,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,118,123,96,127,192,108,89,21,29,226,60,6,68,197,134,70,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom006_length : frame27ConcreteAtom006.length = 128 := by rfl
def frame27ConcreteAtom007 : Bytes := octets [0,0,0,0,31,88,2,63,141,121,208,122,169,183,189,66,28,164,238,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,94,211,61,26,4,116,196,33,246,144,115,27,60,44,156,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,47,10,86,220,42,127,0,73,248,249,58,116,153,97,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,180,27,113,120,63,103,29,231,246,1,15,195,198,157,54,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom007_length : frame27ConcreteAtom007.length = 128 := by rfl
def frame27ConcreteAtom008 : Bytes := octets [0,0,0,0,97,144,80,72,33,54,191,89,143,0,105,63,28,228,120,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,189,92,135,125,59,17,214,20,103,44,215,92,129,11,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,181,63,27,48,168,22,59,37,101,179,175,13,195,148,217,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,185,148,164,27,244,46,255,90,155,245,50,55,232,147,108,92,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom008_length : frame27ConcreteAtom008.length = 128 := by rfl
def frame27ConcreteAtom009 : Bytes := octets [0,0,0,0,99,209,9,47,172,166,70,123,70,56,35,6,168,62,69,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom009_length : frame27ConcreteAtom009.length = 36 := by rfl
def frame27ConcreteAtom010 : Bytes := octets [188,201,93,146,134,16,33,137,197,14,6,41,201,191,56,234,231,167,87,142,254,50,125,53,51,169,130,190,98,215,138,28,0,187,160,3,0,0,203,121,139,47,253,20,130,55,228,115,156,73,176,156,14,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,94,5,198,127,185,254,184,48,191,148,55,18,8,71,18,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,229,62,156,20,78,150,198,75,192,254,169,26,140,64,68,58,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom010_length : frame27ConcreteAtom010.length = 128 := by rfl
def frame27ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,196,227,45,19,152,82,254,42,180,153,73,41,19,207,163,108,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,104,101,92,93,251,30,234,94,5,189,110,109,91,148,184,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,18,199,15,31,12,159,114,121,40,153,6,61,66,135,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,112,161,2,45,191,118,35,198,79,238,17,57,211,26,77,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom011_length : frame27ConcreteAtom011.length = 128 := by rfl
def frame27ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,253,160,102,54,183,85,245,0,238,12,209,44,237,240,37,108,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14,207,109,104,158,212,17,62,102,109,167,27,223,25,31,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,194,9,46,139,149,70,99,67,255,113,31,177,39,12,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,45,94,94,202,172,171,116,7,8,195,52,192,32,147,121,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom012_length : frame27ConcreteAtom012.length = 128 := by rfl
def frame27ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,30,164,0,54,137,77,3,11,98,223,181,109,139,5,235,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,48,95,53,151,200,112,114,255,95,65,126,222,160,48,121,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,145,122,170,63,233,162,235,124,112,195,195,41,133,235,104,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,175,23,130,48,45,48,255,26,187,169,72,39,91,139,248,7,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom013_length : frame27ConcreteAtom013.length = 128 := by rfl
def frame27ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,132,108,87,35,218,127,187,37,134,1,163,97,101,52,87,125,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,214,81,115,31,8,95,55,118,22,246,216,0,9,188,38,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,227,86,51,9,214,92,48,18,84,84,205,24,32,157,178,105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,190,205,118,59,131,46,255,32,253,59,220,11,170,22,235,109,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom014_length : frame27ConcreteAtom014.length = 128 := by rfl
def frame27ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,118,123,96,127,192,108,89,21,29,226,60,6,68,197,134,70,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31,88,2,63,141,121,208,122,169,183,189,66,28,164,238,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,94,211,61,26,4,116,196,33,246,144,115,27,60,44,156,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,61,47,10,86,220,42,127,0,73,248,249,58,116,153,97,5,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom015_length : frame27ConcreteAtom015.length = 128 := by rfl
def frame27ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,25,180,27,113,120,63,103,29,231,246,1,15,195,198,157,54,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,97,144,80,72,33,54,191,89,143,0,105,63,28,228,120,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,189,92,135,125,59,17,214,20,103,44,215,92,129,11,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,181,63,27,48,168,22,59,37,101,179,175,13,195,148,217,40,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom016_length : frame27ConcreteAtom016.length = 128 := by rfl
def frame27ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,185,148,164,27,244,46,255,90,155,245,50,55,232,147,108,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,99,209,9,47,172,166,70,123,70,56,35,6,168,62,69,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame27ConcreteAtom017_length : frame27ConcreteAtom017.length = 70 := by rfl
def frame27Concrete : Bytes := frame27ConcreteAtom000 ++ frame27ConcreteAtom001 ++ (frame27ConcreteAtom002 ++ frame27ConcreteAtom003 ++ frame27ConcreteAtom004 ++ frame27ConcreteAtom005 ++ frame27ConcreteAtom006 ++ frame27ConcreteAtom007 ++ frame27ConcreteAtom008 ++ frame27ConcreteAtom009)
def frame27ConcreteRight : Bytes := (frame27ConcreteAtom010 ++ frame27ConcreteAtom011 ++ frame27ConcreteAtom012 ++ frame27ConcreteAtom013 ++ frame27ConcreteAtom014 ++ frame27ConcreteAtom015 ++ frame27ConcreteAtom016 ++ frame27ConcreteAtom017)
theorem frame27ConcreteRight_source : request0083 = frame27ConcreteRight := by rfl
attribute [local irreducible] frame27ConcreteAtom000 frame27ConcreteAtom001 frame27ConcreteAtom002 frame27ConcreteAtom003 frame27ConcreteAtom004 frame27ConcreteAtom005 frame27ConcreteAtom006 frame27ConcreteAtom007 frame27ConcreteAtom008 frame27ConcreteAtom009 frame27ConcreteAtom010 frame27ConcreteAtom011 frame27ConcreteAtom012 frame27ConcreteAtom013 frame27ConcreteAtom014 frame27ConcreteAtom015 frame27ConcreteAtom016 frame27ConcreteAtom017
theorem frame27ConcreteCell000 : slice frame27Concrete 0 64 = slice frame27ConcreteRight 0 64 := by
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom000, frame27ConcreteAtom001, frame27ConcreteAtom002, frame27ConcreteAtom010, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell001 : slice frame27Concrete 64 64 = slice frame27ConcreteRight 64 64 := by
  have dL0 : frame27ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom002, frame27ConcreteAtom010, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell002 : slice frame27Concrete 128 64 = slice frame27ConcreteRight 128 64 := by
  have dL0 : frame27ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom002, frame27ConcreteAtom003, frame27ConcreteAtom011, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell003 : slice frame27Concrete 192 64 = slice frame27ConcreteRight 192 64 := by
  have dL0 : frame27ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom003, frame27ConcreteAtom011, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell004 : slice frame27Concrete 256 64 = slice frame27ConcreteRight 256 64 := by
  have dL0 : frame27ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom003, frame27ConcreteAtom004, frame27ConcreteAtom012, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell005 : slice frame27Concrete 320 64 = slice frame27ConcreteRight 320 64 := by
  have dL0 : frame27ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom004, frame27ConcreteAtom012, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell006 : slice frame27Concrete 384 64 = slice frame27ConcreteRight 384 64 := by
  have dL0 : frame27ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  have dR2 : frame27ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom012_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom004, frame27ConcreteAtom005, frame27ConcreteAtom013, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell007 : slice frame27Concrete 448 64 = slice frame27ConcreteRight 448 64 := by
  have dL0 : frame27ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dL4 : frame27ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom004_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  have dR2 : frame27ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom012_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom005, frame27ConcreteAtom013, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell008 : slice frame27Concrete 512 64 = slice frame27ConcreteRight 512 64 := by
  have dL0 : frame27ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dL4 : frame27ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom004_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  have dR2 : frame27ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom012_length] <;> omega)
  have dR3 : frame27ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom013_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom005, frame27ConcreteAtom006, frame27ConcreteAtom014, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell009 : slice frame27Concrete 576 64 = slice frame27ConcreteRight 576 64 := by
  have dL0 : frame27ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dL4 : frame27ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom004_length] <;> omega)
  have dL5 : frame27ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom005_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  have dR2 : frame27ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom012_length] <;> omega)
  have dR3 : frame27ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom013_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom006, frame27ConcreteAtom014, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell010 : slice frame27Concrete 640 64 = slice frame27ConcreteRight 640 64 := by
  have dL0 : frame27ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dL4 : frame27ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom004_length] <;> omega)
  have dL5 : frame27ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom005_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  have dR2 : frame27ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom012_length] <;> omega)
  have dR3 : frame27ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom013_length] <;> omega)
  have dR4 : frame27ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom014_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom006, frame27ConcreteAtom007, frame27ConcreteAtom015, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell011 : slice frame27Concrete 704 64 = slice frame27ConcreteRight 704 64 := by
  have dL0 : frame27ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dL4 : frame27ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom004_length] <;> omega)
  have dL5 : frame27ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom005_length] <;> omega)
  have dL6 : frame27ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom006_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  have dR2 : frame27ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom012_length] <;> omega)
  have dR3 : frame27ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom013_length] <;> omega)
  have dR4 : frame27ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom014_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom007, frame27ConcreteAtom015, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell012 : slice frame27Concrete 768 64 = slice frame27ConcreteRight 768 64 := by
  have dL0 : frame27ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dL4 : frame27ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom004_length] <;> omega)
  have dL5 : frame27ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom005_length] <;> omega)
  have dL6 : frame27ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom006_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  have dR2 : frame27ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom012_length] <;> omega)
  have dR3 : frame27ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom013_length] <;> omega)
  have dR4 : frame27ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom014_length] <;> omega)
  have dR5 : frame27ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom015_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom007, frame27ConcreteAtom008, frame27ConcreteAtom016, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell013 : slice frame27Concrete 832 64 = slice frame27ConcreteRight 832 64 := by
  have dL0 : frame27ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dL4 : frame27ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom004_length] <;> omega)
  have dL5 : frame27ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom005_length] <;> omega)
  have dL6 : frame27ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom006_length] <;> omega)
  have dL7 : frame27ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom007_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  have dR2 : frame27ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom012_length] <;> omega)
  have dR3 : frame27ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom013_length] <;> omega)
  have dR4 : frame27ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom014_length] <;> omega)
  have dR5 : frame27ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom015_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom008, frame27ConcreteAtom016, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell014 : slice frame27Concrete 896 64 = slice frame27ConcreteRight 896 64 := by
  have dL0 : frame27ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dL4 : frame27ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom004_length] <;> omega)
  have dL5 : frame27ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom005_length] <;> omega)
  have dL6 : frame27ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom006_length] <;> omega)
  have dL7 : frame27ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom007_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  have dR2 : frame27ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom012_length] <;> omega)
  have dR3 : frame27ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom013_length] <;> omega)
  have dR4 : frame27ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom014_length] <;> omega)
  have dR5 : frame27ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom015_length] <;> omega)
  have dR6 : frame27ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom016_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom008, frame27ConcreteAtom009, frame27ConcreteAtom017, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27ConcreteCell015 : slice frame27Concrete 960 64 = slice frame27ConcreteRight 960 64 := by
  have dL0 : frame27ConcreteAtom000.drop 960 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom000_length] <;> omega)
  have dL1 : frame27ConcreteAtom001.drop 928 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom001_length] <;> omega)
  have dL2 : frame27ConcreteAtom002.drop 926 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom002_length] <;> omega)
  have dL3 : frame27ConcreteAtom003.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom003_length] <;> omega)
  have dL4 : frame27ConcreteAtom004.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom004_length] <;> omega)
  have dL5 : frame27ConcreteAtom005.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom005_length] <;> omega)
  have dL6 : frame27ConcreteAtom006.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom006_length] <;> omega)
  have dL7 : frame27ConcreteAtom007.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom007_length] <;> omega)
  have dL8 : frame27ConcreteAtom008.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom008_length] <;> omega)
  have dR0 : frame27ConcreteAtom010.drop 960 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom010_length] <;> omega)
  have dR1 : frame27ConcreteAtom011.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom011_length] <;> omega)
  have dR2 : frame27ConcreteAtom012.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom012_length] <;> omega)
  have dR3 : frame27ConcreteAtom013.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom013_length] <;> omega)
  have dR4 : frame27ConcreteAtom014.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom014_length] <;> omega)
  have dR5 : frame27ConcreteAtom015.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom015_length] <;> omega)
  have dR6 : frame27ConcreteAtom016.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame27ConcreteAtom016_length] <;> omega)
  simp only [slice, frame27Concrete, frame27ConcreteRight, frame27ConcreteAtom009, frame27ConcreteAtom017, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame27Concrete_eq : frame27Concrete = request0083 := by
  rw [frame27ConcreteRight_source]
  apply eq_from_slices 16 64 _ _ (by simp only [frame27Concrete, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame27ConcreteRight, frame27ConcreteAtom000_length, frame27ConcreteAtom001_length, frame27ConcreteAtom002_length, frame27ConcreteAtom003_length, frame27ConcreteAtom004_length, frame27ConcreteAtom005_length, frame27ConcreteAtom006_length, frame27ConcreteAtom007_length, frame27ConcreteAtom008_length, frame27ConcreteAtom009_length, frame27ConcreteAtom010_length, frame27ConcreteAtom011_length, frame27ConcreteAtom012_length, frame27ConcreteAtom013_length, frame27ConcreteAtom014_length, frame27ConcreteAtom015_length, frame27ConcreteAtom016_length, frame27ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame27ConcreteCell000
  · exact frame27ConcreteCell001
  · exact frame27ConcreteCell002
  · exact frame27ConcreteCell003
  · exact frame27ConcreteCell004
  · exact frame27ConcreteCell005
  · exact frame27ConcreteCell006
  · exact frame27ConcreteCell007
  · exact frame27ConcreteCell008
  · exact frame27ConcreteCell009
  · exact frame27ConcreteCell010
  · exact frame27ConcreteCell011
  · exact frame27ConcreteCell012
  · exact frame27ConcreteCell013
  · exact frame27ConcreteCell014
  · exact frame27ConcreteCell015
attribute [local irreducible] row27MessageBytes
theorem frame27Address : RawTranscriptFrameBytes.absorb reply0082 27 row27Carrier.val = request0083 := by
  have stateBytes : bytes reply0082 = octets [188,201,93,146,134,16,33,137,197,14,6,41,201,191,56,234,231,167,87,142,254,50,125,53,51,169,130,190,98,215,138,28] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row27Carrier row27MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame27Concrete_eq
#print axioms row27Erased
#print axioms frame27Address
end AspisRefine.Pinned
