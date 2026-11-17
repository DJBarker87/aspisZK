import AspisPinnedSemanticMessage23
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
theorem frame23Model_bytes : rowBytes pinnedParsed 23 = sem23MessageBytes := by
  change (pinnedParsed.semantic[23]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem23Logical_bytes
theorem frame23Bound : sem23MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem23MessageBytes.length ≤ 3717
  simp only [sem23MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row23Carrier : SelectedTranscriptParams.Message := ⟨sem23MessageBytes,frame23Bound⟩
theorem row23Erased : LiteralTranscript.erase (pinnedInput.proof 23) = .payload row23Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 23) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (23:Nat) ≠ 0), ite_eq_left (by omega : (23:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame23Model_bytes]
  have bounded : Messages.bounded sem23MessageBytes = row23Carrier := Subtype.ext (Messages.bounded_exact _ frame23Bound)
  rw [bounded]
  rfl
def frame23ConcreteAtom000 : Bytes := octets [41,154,223,171,233,138,221,106,155,35,9,111,49,2,153,254,111,182,177,237,139,134,100,61,228,141,169,168,0,236,184,198]
theorem frame23ConcreteAtom000_length : frame23ConcreteAtom000.length = 32 := by rfl
def frame23ConcreteAtom001 : Bytes := octets [0,183]
theorem frame23ConcreteAtom001_length : frame23ConcreteAtom001.length = 2 := by rfl
def frame23ConcreteAtom002 : Bytes := octets [2,128,3,0,0,211,185,192,16,26,20,226,61,5,31,61,9,43,52,181,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,129,106,22,83,71,242,53,125,173,155,77,149,41,220,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,146,252,226,4,72,12,138,73,193,53,129,112,177,245,222,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,238,77,188,20,151,51,230,89,207,107,191,66,232,63,81,86,0,0,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom002_length : frame23ConcreteAtom002.length = 128 := by rfl
def frame23ConcreteAtom003 : Bytes := octets [0,0,0,0,0,77,160,29,37,235,42,240,103,129,92,76,106,184,91,19,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,174,250,29,241,104,10,44,210,132,121,13,19,80,189,116,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,94,122,229,119,196,95,60,20,162,155,23,65,67,47,149,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,130,121,78,30,113,218,7,51,106,224,37,113,130,63,137,86,0,0,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom003_length : frame23ConcreteAtom003.length = 128 := by rfl
def frame23ConcreteAtom004 : Bytes := octets [0,0,0,0,0,121,156,81,94,84,0,74,86,250,181,76,40,103,129,253,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,158,23,97,212,160,254,116,114,121,22,83,122,11,95,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,244,213,82,11,170,23,185,85,99,218,110,89,138,14,33,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,121,232,4,91,228,7,229,2,85,228,168,80,142,149,174,11,0,0,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom004_length : frame23ConcreteAtom004.length = 128 := by rfl
def frame23ConcreteAtom005 : Bytes := octets [0,0,0,0,0,207,122,40,103,32,24,1,75,252,163,98,10,183,198,176,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,159,107,57,25,176,82,104,206,216,221,42,205,91,78,117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,103,213,149,91,108,194,97,102,119,243,184,57,107,197,67,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,114,43,54,127,233,77,77,104,152,28,95,140,138,121,77,0,0,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom005_length : frame23ConcreteAtom005.length = 128 := by rfl
def frame23ConcreteAtom006 : Bytes := octets [0,0,0,0,0,238,38,17,120,191,33,58,59,165,44,100,61,231,82,135,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,181,96,190,38,95,20,191,112,52,126,123,43,30,186,28,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,199,98,70,41,22,183,197,116,15,225,173,54,105,97,68,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,233,203,111,11,57,160,189,47,147,178,221,39,100,153,242,88,0,0,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom006_length : frame23ConcreteAtom006.length = 128 := by rfl
def frame23ConcreteAtom007 : Bytes := octets [0,0,0,0,0,179,219,87,1,233,17,198,66,253,62,61,41,233,76,81,103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,121,188,47,115,118,140,108,228,6,0,88,41,125,58,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,230,153,249,118,75,220,169,108,187,22,93,8,127,234,238,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,141,156,123,184,117,44,52,244,229,211,90,101,159,253,51,0,0,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom007_length : frame23ConcreteAtom007.length = 128 := by rfl
def frame23ConcreteAtom008 : Bytes := octets [0,0,0,0,0,156,197,238,22,239,187,1,30,103,117,154,47,160,34,245,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,7,29,50,116,2,116,116,77,46,78,41,112,195,41,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,187,202,98,125,90,189,104,118,255,15,126,18,41,79,110,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,246,223,227,61,116,45,159,105,181,193,50,71,227,93,234,119,0,0,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom008_length : frame23ConcreteAtom008.length = 128 := by rfl
def frame23ConcreteAtom009 : Bytes := octets [0,0,0,0,0]
theorem frame23ConcreteAtom009_length : frame23ConcreteAtom009.length = 5 := by rfl
def frame23ConcreteAtom010 : Bytes := octets [41,154,223,171,233,138,221,106,155,35,9,111,49,2,153,254,111,182,177,237,139,134,100,61,228,141,169,168,0,236,184,198,0,183,2,128,3,0,0,211,185,192,16,26,20,226,61,5,31,61,9,43,52,181,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,129,106,22,83,71,242,53,125,173,155,77,149,41,220,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,146,252,226,4,72,12,138,73,193,53,129,112,177,245,222,109,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom010_length : frame23ConcreteAtom010.length = 128 := by rfl
def frame23ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,238,77,188,20,151,51,230,89,207,107,191,66,232,63,81,86,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,77,160,29,37,235,42,240,103,129,92,76,106,184,91,19,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,44,174,250,29,241,104,10,44,210,132,121,13,19,80,189,116,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,94,122,229,119,196,95,60,20,162,155,23,65,67,47,149,42,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom011_length : frame23ConcreteAtom011.length = 128 := by rfl
def frame23ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,130,121,78,30,113,218,7,51,106,224,37,113,130,63,137,86,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,121,156,81,94,84,0,74,86,250,181,76,40,103,129,253,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,29,158,23,97,212,160,254,116,114,121,22,83,122,11,95,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,244,213,82,11,170,23,185,85,99,218,110,89,138,14,33,15,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom012_length : frame23ConcreteAtom012.length = 128 := by rfl
def frame23ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,121,232,4,91,228,7,229,2,85,228,168,80,142,149,174,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,207,122,40,103,32,24,1,75,252,163,98,10,183,198,176,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,58,159,107,57,25,176,82,104,206,216,221,42,205,91,78,117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,103,213,149,91,108,194,97,102,119,243,184,57,107,197,67,57,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom013_length : frame23ConcreteAtom013.length = 128 := by rfl
def frame23ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,2,114,43,54,127,233,77,77,104,152,28,95,140,138,121,77,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,238,38,17,120,191,33,58,59,165,44,100,61,231,82,135,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,181,96,190,38,95,20,191,112,52,126,123,43,30,186,28,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,199,98,70,41,22,183,197,116,15,225,173,54,105,97,68,122,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom014_length : frame23ConcreteAtom014.length = 128 := by rfl
def frame23ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,233,203,111,11,57,160,189,47,147,178,221,39,100,153,242,88,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,179,219,87,1,233,17,198,66,253,62,61,41,233,76,81,103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,121,188,47,115,118,140,108,228,6,0,88,41,125,58,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,230,153,249,118,75,220,169,108,187,22,93,8,127,234,238,21,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom015_length : frame23ConcreteAtom015.length = 128 := by rfl
def frame23ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,96,141,156,123,184,117,44,52,244,229,211,90,101,159,253,51,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,156,197,238,22,239,187,1,30,103,117,154,47,160,34,245,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30,7,29,50,116,2,116,116,77,46,78,41,112,195,41,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,187,202,98,125,90,189,104,118,255,15,126,18,41,79,110,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom016_length : frame23ConcreteAtom016.length = 128 := by rfl
def frame23ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,246,223,227,61,116,45,159,105,181,193,50,71,227,93,234,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame23ConcreteAtom017_length : frame23ConcreteAtom017.length = 39 := by rfl
def frame23Concrete : Bytes := frame23ConcreteAtom000 ++ frame23ConcreteAtom001 ++ (frame23ConcreteAtom002 ++ frame23ConcreteAtom003 ++ frame23ConcreteAtom004 ++ frame23ConcreteAtom005 ++ frame23ConcreteAtom006 ++ frame23ConcreteAtom007 ++ frame23ConcreteAtom008 ++ frame23ConcreteAtom009)
def frame23ConcreteRight : Bytes := (frame23ConcreteAtom010 ++ frame23ConcreteAtom011 ++ frame23ConcreteAtom012 ++ frame23ConcreteAtom013 ++ frame23ConcreteAtom014 ++ frame23ConcreteAtom015 ++ frame23ConcreteAtom016 ++ frame23ConcreteAtom017)
theorem frame23ConcreteRight_source : request0070 = frame23ConcreteRight := by rfl
attribute [local irreducible] frame23ConcreteAtom000 frame23ConcreteAtom001 frame23ConcreteAtom002 frame23ConcreteAtom003 frame23ConcreteAtom004 frame23ConcreteAtom005 frame23ConcreteAtom006 frame23ConcreteAtom007 frame23ConcreteAtom008 frame23ConcreteAtom009 frame23ConcreteAtom010 frame23ConcreteAtom011 frame23ConcreteAtom012 frame23ConcreteAtom013 frame23ConcreteAtom014 frame23ConcreteAtom015 frame23ConcreteAtom016 frame23ConcreteAtom017
theorem frame23ConcreteCell000 : slice frame23Concrete 0 64 = slice frame23ConcreteRight 0 64 := by
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom000, frame23ConcreteAtom001, frame23ConcreteAtom002, frame23ConcreteAtom010, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell001 : slice frame23Concrete 64 64 = slice frame23ConcreteRight 64 64 := by
  have dL0 : frame23ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom002, frame23ConcreteAtom010, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell002 : slice frame23Concrete 128 64 = slice frame23ConcreteRight 128 64 := by
  have dL0 : frame23ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom002, frame23ConcreteAtom003, frame23ConcreteAtom011, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell003 : slice frame23Concrete 192 64 = slice frame23ConcreteRight 192 64 := by
  have dL0 : frame23ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom003, frame23ConcreteAtom011, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell004 : slice frame23Concrete 256 64 = slice frame23ConcreteRight 256 64 := by
  have dL0 : frame23ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom003, frame23ConcreteAtom004, frame23ConcreteAtom012, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell005 : slice frame23Concrete 320 64 = slice frame23ConcreteRight 320 64 := by
  have dL0 : frame23ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dL3 : frame23ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom003_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom004, frame23ConcreteAtom012, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell006 : slice frame23Concrete 384 64 = slice frame23ConcreteRight 384 64 := by
  have dL0 : frame23ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dL3 : frame23ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom003_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  have dR2 : frame23ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom012_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom004, frame23ConcreteAtom005, frame23ConcreteAtom013, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell007 : slice frame23Concrete 448 64 = slice frame23ConcreteRight 448 64 := by
  have dL0 : frame23ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dL3 : frame23ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom003_length] <;> omega)
  have dL4 : frame23ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom004_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  have dR2 : frame23ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom012_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom005, frame23ConcreteAtom013, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell008 : slice frame23Concrete 512 64 = slice frame23ConcreteRight 512 64 := by
  have dL0 : frame23ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dL3 : frame23ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom003_length] <;> omega)
  have dL4 : frame23ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom004_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  have dR2 : frame23ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom012_length] <;> omega)
  have dR3 : frame23ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom013_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom005, frame23ConcreteAtom006, frame23ConcreteAtom014, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell009 : slice frame23Concrete 576 64 = slice frame23ConcreteRight 576 64 := by
  have dL0 : frame23ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dL3 : frame23ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom003_length] <;> omega)
  have dL4 : frame23ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom004_length] <;> omega)
  have dL5 : frame23ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom005_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  have dR2 : frame23ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom012_length] <;> omega)
  have dR3 : frame23ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom013_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom006, frame23ConcreteAtom014, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell010 : slice frame23Concrete 640 64 = slice frame23ConcreteRight 640 64 := by
  have dL0 : frame23ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dL3 : frame23ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom003_length] <;> omega)
  have dL4 : frame23ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom004_length] <;> omega)
  have dL5 : frame23ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom005_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  have dR2 : frame23ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom012_length] <;> omega)
  have dR3 : frame23ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom013_length] <;> omega)
  have dR4 : frame23ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom014_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom006, frame23ConcreteAtom007, frame23ConcreteAtom015, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell011 : slice frame23Concrete 704 64 = slice frame23ConcreteRight 704 64 := by
  have dL0 : frame23ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dL3 : frame23ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom003_length] <;> omega)
  have dL4 : frame23ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom004_length] <;> omega)
  have dL5 : frame23ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom005_length] <;> omega)
  have dL6 : frame23ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom006_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  have dR2 : frame23ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom012_length] <;> omega)
  have dR3 : frame23ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom013_length] <;> omega)
  have dR4 : frame23ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom014_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom007, frame23ConcreteAtom015, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell012 : slice frame23Concrete 768 64 = slice frame23ConcreteRight 768 64 := by
  have dL0 : frame23ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dL3 : frame23ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom003_length] <;> omega)
  have dL4 : frame23ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom004_length] <;> omega)
  have dL5 : frame23ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom005_length] <;> omega)
  have dL6 : frame23ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom006_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  have dR2 : frame23ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom012_length] <;> omega)
  have dR3 : frame23ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom013_length] <;> omega)
  have dR4 : frame23ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom014_length] <;> omega)
  have dR5 : frame23ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom015_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom007, frame23ConcreteAtom008, frame23ConcreteAtom016, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell013 : slice frame23Concrete 832 64 = slice frame23ConcreteRight 832 64 := by
  have dL0 : frame23ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dL3 : frame23ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom003_length] <;> omega)
  have dL4 : frame23ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom004_length] <;> omega)
  have dL5 : frame23ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom005_length] <;> omega)
  have dL6 : frame23ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom006_length] <;> omega)
  have dL7 : frame23ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom007_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  have dR2 : frame23ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom012_length] <;> omega)
  have dR3 : frame23ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom013_length] <;> omega)
  have dR4 : frame23ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom014_length] <;> omega)
  have dR5 : frame23ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom015_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom008, frame23ConcreteAtom016, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23ConcreteCell014 : slice frame23Concrete 896 64 = slice frame23ConcreteRight 896 64 := by
  have dL0 : frame23ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom000_length] <;> omega)
  have dL1 : frame23ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom001_length] <;> omega)
  have dL2 : frame23ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom002_length] <;> omega)
  have dL3 : frame23ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom003_length] <;> omega)
  have dL4 : frame23ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom004_length] <;> omega)
  have dL5 : frame23ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom005_length] <;> omega)
  have dL6 : frame23ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom006_length] <;> omega)
  have dL7 : frame23ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom007_length] <;> omega)
  have dR0 : frame23ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom010_length] <;> omega)
  have dR1 : frame23ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom011_length] <;> omega)
  have dR2 : frame23ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom012_length] <;> omega)
  have dR3 : frame23ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom013_length] <;> omega)
  have dR4 : frame23ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom014_length] <;> omega)
  have dR5 : frame23ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom015_length] <;> omega)
  have dR6 : frame23ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame23ConcreteAtom016_length] <;> omega)
  simp only [slice, frame23Concrete, frame23ConcreteRight, frame23ConcreteAtom008, frame23ConcreteAtom009, frame23ConcreteAtom017, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame23Concrete_eq : frame23Concrete = request0070 := by
  rw [frame23ConcreteRight_source]
  apply eq_from_slices 15 64 _ _ (by simp only [frame23Concrete, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame23ConcreteRight, frame23ConcreteAtom000_length, frame23ConcreteAtom001_length, frame23ConcreteAtom002_length, frame23ConcreteAtom003_length, frame23ConcreteAtom004_length, frame23ConcreteAtom005_length, frame23ConcreteAtom006_length, frame23ConcreteAtom007_length, frame23ConcreteAtom008_length, frame23ConcreteAtom009_length, frame23ConcreteAtom010_length, frame23ConcreteAtom011_length, frame23ConcreteAtom012_length, frame23ConcreteAtom013_length, frame23ConcreteAtom014_length, frame23ConcreteAtom015_length, frame23ConcreteAtom016_length, frame23ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame23ConcreteCell000
  · exact frame23ConcreteCell001
  · exact frame23ConcreteCell002
  · exact frame23ConcreteCell003
  · exact frame23ConcreteCell004
  · exact frame23ConcreteCell005
  · exact frame23ConcreteCell006
  · exact frame23ConcreteCell007
  · exact frame23ConcreteCell008
  · exact frame23ConcreteCell009
  · exact frame23ConcreteCell010
  · exact frame23ConcreteCell011
  · exact frame23ConcreteCell012
  · exact frame23ConcreteCell013
  · exact frame23ConcreteCell014
attribute [local irreducible] sem23MessageBytes
theorem frame23Address : RawTranscriptFrameBytes.absorb reply0069 23 row23Carrier.val = request0070 := by
  have stateBytes : bytes reply0069 = octets [41,154,223,171,233,138,221,106,155,35,9,111,49,2,153,254,111,182,177,237,139,134,100,61,228,141,169,168,0,236,184,198] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row23Carrier sem23MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame23Concrete_eq
#print axioms row23Erased
#print axioms frame23Address
end AspisRefine.Pinned
