import AspisPinnedSemanticMessage18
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
theorem frame18Model_bytes : rowBytes pinnedParsed 18 = sem18MessageBytes := by
  change (pinnedParsed.semantic[18]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem18Logical_bytes
theorem frame18Bound : sem18MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem18MessageBytes.length ≤ 3717
  simp only [sem18MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row18Carrier : SelectedTranscriptParams.Message := ⟨sem18MessageBytes,frame18Bound⟩
theorem row18Erased : LiteralTranscript.erase (pinnedInput.proof 18) = .payload row18Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 18) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (18:Nat) ≠ 0), ite_eq_left (by omega : (18:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame18Model_bytes]
  have bounded : Messages.bounded sem18MessageBytes = row18Carrier := Subtype.ext (Messages.bounded_exact _ frame18Bound)
  rw [bounded]
  rfl
def frame18ConcreteAtom000 : Bytes := octets [77,195,65,23,31,63,196,57,114,28,153,146,59,77,207,197,196,211,110,206,201,67,229,90,251,14,211,212,186,76,97,124]
theorem frame18ConcreteAtom000_length : frame18ConcreteAtom000.length = 32 := by rfl
def frame18ConcreteAtom001 : Bytes := octets [0,178]
theorem frame18ConcreteAtom001_length : frame18ConcreteAtom001.length = 2 := by rfl
def frame18ConcreteAtom002 : Bytes := octets [2,128,3,0,0,92,148,16,61,89,174,53,51,194,246,179,47,249,231,69,97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,212,8,151,26,41,111,205,62,138,14,200,12,54,78,40,127,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,217,34,197,124,0,253,91,74,84,247,173,74,65,226,60,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,241,31,43,33,208,197,225,99,125,109,54,105,208,134,44,29,0,0,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom002_length : frame18ConcreteAtom002.length = 128 := by rfl
def frame18ConcreteAtom003 : Bytes := octets [0,0,0,0,0,148,134,115,75,107,190,54,2,82,72,158,104,199,1,155,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71,209,151,58,237,123,82,123,111,45,44,5,35,179,116,90,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,230,175,222,97,150,232,104,95,20,156,63,93,59,205,229,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,174,222,240,37,193,255,90,57,134,161,226,25,10,255,165,119,0,0,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom003_length : frame18ConcreteAtom003.length = 128 := by rfl
def frame18ConcreteAtom004 : Bytes := octets [0,0,0,0,0,7,160,157,93,81,186,27,124,241,127,77,71,91,140,11,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,149,41,203,53,188,137,68,2,16,10,39,116,26,33,252,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,247,106,221,44,45,205,37,29,90,242,252,59,209,225,206,53,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,144,171,6,137,6,126,119,100,41,194,26,14,49,151,114,0,0,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom004_length : frame18ConcreteAtom004.length = 128 := by rfl
def frame18ConcreteAtom005 : Bytes := octets [0,0,0,0,0,159,220,101,12,245,205,10,54,136,136,67,107,182,178,81,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,51,12,189,84,160,173,223,17,201,109,149,37,76,184,168,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,119,34,165,49,223,85,127,68,85,179,91,75,114,58,138,78,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,243,195,178,73,55,149,233,118,32,160,53,38,79,196,189,98,0,0,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom005_length : frame18ConcreteAtom005.length = 128 := by rfl
def frame18ConcreteAtom006 : Bytes := octets [0,0,0,0,0,185,232,144,98,222,203,96,85,108,187,107,22,205,65,62,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,221,106,124,12,87,88,149,83,56,133,101,64,78,169,45,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,238,137,101,14,154,211,52,45,210,253,59,71,209,192,97,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,236,238,37,111,33,212,124,199,223,158,67,200,212,195,13,0,0,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom006_length : frame18ConcreteAtom006.length = 128 := by rfl
def frame18ConcreteAtom007 : Bytes := octets [0,0,0,0,0,215,148,230,13,124,159,244,59,205,16,41,115,138,215,41,78,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,108,150,236,115,175,9,241,2,49,246,67,44,138,122,26,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,139,197,35,9,36,182,254,100,51,114,45,51,186,243,190,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,76,67,152,125,79,88,97,44,225,147,105,50,45,190,27,90,0,0,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom007_length : frame18ConcreteAtom007.length = 128 := by rfl
def frame18ConcreteAtom008 : Bytes := octets [0,0,0,0,0,192,109,93,8,249,11,226,50,186,56,69,21,8,60,221,113,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,92,187,135,108,108,167,108,76,145,108,83,38,84,251,24,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,133,15,224,107,102,251,72,83,67,98,17,86,134,62,224,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,99,202,22,42,33,162,253,24,155,122,23,114,206,166,54,48,0,0,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom008_length : frame18ConcreteAtom008.length = 128 := by rfl
def frame18ConcreteAtom009 : Bytes := octets [0,0,0,0,0]
theorem frame18ConcreteAtom009_length : frame18ConcreteAtom009.length = 5 := by rfl
def frame18ConcreteAtom010 : Bytes := octets [77,195,65,23,31,63,196,57,114,28,153,146,59,77,207,197,196,211,110,206,201,67,229,90,251,14,211,212,186,76,97,124,0,178,2,128,3,0,0,92,148,16,61,89,174,53,51,194,246,179,47,249,231,69,97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,212,8,151,26,41,111,205,62,138,14,200,12,54,78,40,127,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,217,34,197,124,0,253,91,74,84,247,173,74,65,226,60,39,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom010_length : frame18ConcreteAtom010.length = 128 := by rfl
def frame18ConcreteAtom011 : Bytes := octets [0,0,0,0,0,0,0,241,31,43,33,208,197,225,99,125,109,54,105,208,134,44,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,148,134,115,75,107,190,54,2,82,72,158,104,199,1,155,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,71,209,151,58,237,123,82,123,111,45,44,5,35,179,116,90,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,230,175,222,97,150,232,104,95,20,156,63,93,59,205,229,32,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom011_length : frame18ConcreteAtom011.length = 128 := by rfl
def frame18ConcreteAtom012 : Bytes := octets [0,0,0,0,0,0,0,174,222,240,37,193,255,90,57,134,161,226,25,10,255,165,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,160,157,93,81,186,27,124,241,127,77,71,91,140,11,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,149,41,203,53,188,137,68,2,16,10,39,116,26,33,252,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,247,106,221,44,45,205,37,29,90,242,252,59,209,225,206,53,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom012_length : frame18ConcreteAtom012.length = 128 := by rfl
def frame18ConcreteAtom013 : Bytes := octets [0,0,0,0,0,0,0,96,144,171,6,137,6,126,119,100,41,194,26,14,49,151,114,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,159,220,101,12,245,205,10,54,136,136,67,107,182,178,81,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,51,12,189,84,160,173,223,17,201,109,149,37,76,184,168,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,119,34,165,49,223,85,127,68,85,179,91,75,114,58,138,78,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom013_length : frame18ConcreteAtom013.length = 128 := by rfl
def frame18ConcreteAtom014 : Bytes := octets [0,0,0,0,0,0,0,243,195,178,73,55,149,233,118,32,160,53,38,79,196,189,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,185,232,144,98,222,203,96,85,108,187,107,22,205,65,62,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,221,106,124,12,87,88,149,83,56,133,101,64,78,169,45,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,238,137,101,14,154,211,52,45,210,253,59,71,209,192,97,32,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom014_length : frame18ConcreteAtom014.length = 128 := by rfl
def frame18ConcreteAtom015 : Bytes := octets [0,0,0,0,0,0,0,76,236,238,37,111,33,212,124,199,223,158,67,200,212,195,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,215,148,230,13,124,159,244,59,205,16,41,115,138,215,41,78,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,108,150,236,115,175,9,241,2,49,246,67,44,138,122,26,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,139,197,35,9,36,182,254,100,51,114,45,51,186,243,190,69,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom015_length : frame18ConcreteAtom015.length = 128 := by rfl
def frame18ConcreteAtom016 : Bytes := octets [0,0,0,0,0,0,0,76,67,152,125,79,88,97,44,225,147,105,50,45,190,27,90,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,109,93,8,249,11,226,50,186,56,69,21,8,60,221,113,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,92,187,135,108,108,167,108,76,145,108,83,38,84,251,24,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,133,15,224,107,102,251,72,83,67,98,17,86,134,62,224,126,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom016_length : frame18ConcreteAtom016.length = 128 := by rfl
def frame18ConcreteAtom017 : Bytes := octets [0,0,0,0,0,0,0,99,202,22,42,33,162,253,24,155,122,23,114,206,166,54,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem frame18ConcreteAtom017_length : frame18ConcreteAtom017.length = 39 := by rfl
def frame18Concrete : Bytes := frame18ConcreteAtom000 ++ frame18ConcreteAtom001 ++ (frame18ConcreteAtom002 ++ frame18ConcreteAtom003 ++ frame18ConcreteAtom004 ++ frame18ConcreteAtom005 ++ frame18ConcreteAtom006 ++ frame18ConcreteAtom007 ++ frame18ConcreteAtom008 ++ frame18ConcreteAtom009)
def frame18ConcreteRight : Bytes := (frame18ConcreteAtom010 ++ frame18ConcreteAtom011 ++ frame18ConcreteAtom012 ++ frame18ConcreteAtom013 ++ frame18ConcreteAtom014 ++ frame18ConcreteAtom015 ++ frame18ConcreteAtom016 ++ frame18ConcreteAtom017)
theorem frame18ConcreteRight_source : request0055 = frame18ConcreteRight := by rfl
attribute [local irreducible] frame18ConcreteAtom000 frame18ConcreteAtom001 frame18ConcreteAtom002 frame18ConcreteAtom003 frame18ConcreteAtom004 frame18ConcreteAtom005 frame18ConcreteAtom006 frame18ConcreteAtom007 frame18ConcreteAtom008 frame18ConcreteAtom009 frame18ConcreteAtom010 frame18ConcreteAtom011 frame18ConcreteAtom012 frame18ConcreteAtom013 frame18ConcreteAtom014 frame18ConcreteAtom015 frame18ConcreteAtom016 frame18ConcreteAtom017
theorem frame18ConcreteCell000 : slice frame18Concrete 0 64 = slice frame18ConcreteRight 0 64 := by
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom000, frame18ConcreteAtom001, frame18ConcreteAtom002, frame18ConcreteAtom010, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell001 : slice frame18Concrete 64 64 = slice frame18ConcreteRight 64 64 := by
  have dL0 : frame18ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom002, frame18ConcreteAtom010, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell002 : slice frame18Concrete 128 64 = slice frame18ConcreteRight 128 64 := by
  have dL0 : frame18ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom002, frame18ConcreteAtom003, frame18ConcreteAtom011, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell003 : slice frame18Concrete 192 64 = slice frame18ConcreteRight 192 64 := by
  have dL0 : frame18ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom003, frame18ConcreteAtom011, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell004 : slice frame18Concrete 256 64 = slice frame18ConcreteRight 256 64 := by
  have dL0 : frame18ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom003, frame18ConcreteAtom004, frame18ConcreteAtom012, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell005 : slice frame18Concrete 320 64 = slice frame18ConcreteRight 320 64 := by
  have dL0 : frame18ConcreteAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 288 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dL3 : frame18ConcreteAtom003.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom003_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom004, frame18ConcreteAtom012, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell006 : slice frame18Concrete 384 64 = slice frame18ConcreteRight 384 64 := by
  have dL0 : frame18ConcreteAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 352 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dL3 : frame18ConcreteAtom003.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom003_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  have dR2 : frame18ConcreteAtom012.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom012_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom004, frame18ConcreteAtom005, frame18ConcreteAtom013, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dL3, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell007 : slice frame18Concrete 448 64 = slice frame18ConcreteRight 448 64 := by
  have dL0 : frame18ConcreteAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 416 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dL3 : frame18ConcreteAtom003.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom003_length] <;> omega)
  have dL4 : frame18ConcreteAtom004.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom004_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  have dR2 : frame18ConcreteAtom012.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom012_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom005, frame18ConcreteAtom013, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell008 : slice frame18Concrete 512 64 = slice frame18ConcreteRight 512 64 := by
  have dL0 : frame18ConcreteAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 480 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dL3 : frame18ConcreteAtom003.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom003_length] <;> omega)
  have dL4 : frame18ConcreteAtom004.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom004_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  have dR2 : frame18ConcreteAtom012.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom012_length] <;> omega)
  have dR3 : frame18ConcreteAtom013.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom013_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom005, frame18ConcreteAtom006, frame18ConcreteAtom014, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell009 : slice frame18Concrete 576 64 = slice frame18ConcreteRight 576 64 := by
  have dL0 : frame18ConcreteAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 544 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dL3 : frame18ConcreteAtom003.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom003_length] <;> omega)
  have dL4 : frame18ConcreteAtom004.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom004_length] <;> omega)
  have dL5 : frame18ConcreteAtom005.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom005_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  have dR2 : frame18ConcreteAtom012.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom012_length] <;> omega)
  have dR3 : frame18ConcreteAtom013.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom013_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom006, frame18ConcreteAtom014, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell010 : slice frame18Concrete 640 64 = slice frame18ConcreteRight 640 64 := by
  have dL0 : frame18ConcreteAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 608 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dL3 : frame18ConcreteAtom003.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom003_length] <;> omega)
  have dL4 : frame18ConcreteAtom004.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom004_length] <;> omega)
  have dL5 : frame18ConcreteAtom005.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom005_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  have dR2 : frame18ConcreteAtom012.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom012_length] <;> omega)
  have dR3 : frame18ConcreteAtom013.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom013_length] <;> omega)
  have dR4 : frame18ConcreteAtom014.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom014_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom006, frame18ConcreteAtom007, frame18ConcreteAtom015, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell011 : slice frame18Concrete 704 64 = slice frame18ConcreteRight 704 64 := by
  have dL0 : frame18ConcreteAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 672 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dL3 : frame18ConcreteAtom003.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom003_length] <;> omega)
  have dL4 : frame18ConcreteAtom004.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom004_length] <;> omega)
  have dL5 : frame18ConcreteAtom005.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom005_length] <;> omega)
  have dL6 : frame18ConcreteAtom006.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom006_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  have dR2 : frame18ConcreteAtom012.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom012_length] <;> omega)
  have dR3 : frame18ConcreteAtom013.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom013_length] <;> omega)
  have dR4 : frame18ConcreteAtom014.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom014_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom007, frame18ConcreteAtom015, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell012 : slice frame18Concrete 768 64 = slice frame18ConcreteRight 768 64 := by
  have dL0 : frame18ConcreteAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 736 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dL3 : frame18ConcreteAtom003.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom003_length] <;> omega)
  have dL4 : frame18ConcreteAtom004.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom004_length] <;> omega)
  have dL5 : frame18ConcreteAtom005.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom005_length] <;> omega)
  have dL6 : frame18ConcreteAtom006.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom006_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  have dR2 : frame18ConcreteAtom012.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom012_length] <;> omega)
  have dR3 : frame18ConcreteAtom013.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom013_length] <;> omega)
  have dR4 : frame18ConcreteAtom014.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom014_length] <;> omega)
  have dR5 : frame18ConcreteAtom015.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom015_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom007, frame18ConcreteAtom008, frame18ConcreteAtom016, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell013 : slice frame18Concrete 832 64 = slice frame18ConcreteRight 832 64 := by
  have dL0 : frame18ConcreteAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 800 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 798 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dL3 : frame18ConcreteAtom003.drop 670 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom003_length] <;> omega)
  have dL4 : frame18ConcreteAtom004.drop 542 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom004_length] <;> omega)
  have dL5 : frame18ConcreteAtom005.drop 414 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom005_length] <;> omega)
  have dL6 : frame18ConcreteAtom006.drop 286 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom006_length] <;> omega)
  have dL7 : frame18ConcreteAtom007.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom007_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 832 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 704 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  have dR2 : frame18ConcreteAtom012.drop 576 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom012_length] <;> omega)
  have dR3 : frame18ConcreteAtom013.drop 448 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom013_length] <;> omega)
  have dR4 : frame18ConcreteAtom014.drop 320 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom014_length] <;> omega)
  have dR5 : frame18ConcreteAtom015.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom015_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom008, frame18ConcreteAtom016, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18ConcreteCell014 : slice frame18Concrete 896 64 = slice frame18ConcreteRight 896 64 := by
  have dL0 : frame18ConcreteAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom000_length] <;> omega)
  have dL1 : frame18ConcreteAtom001.drop 864 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom001_length] <;> omega)
  have dL2 : frame18ConcreteAtom002.drop 862 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom002_length] <;> omega)
  have dL3 : frame18ConcreteAtom003.drop 734 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom003_length] <;> omega)
  have dL4 : frame18ConcreteAtom004.drop 606 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom004_length] <;> omega)
  have dL5 : frame18ConcreteAtom005.drop 478 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom005_length] <;> omega)
  have dL6 : frame18ConcreteAtom006.drop 350 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom006_length] <;> omega)
  have dL7 : frame18ConcreteAtom007.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom007_length] <;> omega)
  have dR0 : frame18ConcreteAtom010.drop 896 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom010_length] <;> omega)
  have dR1 : frame18ConcreteAtom011.drop 768 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom011_length] <;> omega)
  have dR2 : frame18ConcreteAtom012.drop 640 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom012_length] <;> omega)
  have dR3 : frame18ConcreteAtom013.drop 512 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom013_length] <;> omega)
  have dR4 : frame18ConcreteAtom014.drop 384 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom014_length] <;> omega)
  have dR5 : frame18ConcreteAtom015.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom015_length] <;> omega)
  have dR6 : frame18ConcreteAtom016.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame18ConcreteAtom016_length] <;> omega)
  simp only [slice, frame18Concrete, frame18ConcreteRight, frame18ConcreteAtom008, frame18ConcreteAtom009, frame18ConcreteAtom017, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame18Concrete_eq : frame18Concrete = request0055 := by
  rw [frame18ConcreteRight_source]
  apply eq_from_slices 15 64 _ _ (by simp only [frame18Concrete, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame18ConcreteRight, frame18ConcreteAtom000_length, frame18ConcreteAtom001_length, frame18ConcreteAtom002_length, frame18ConcreteAtom003_length, frame18ConcreteAtom004_length, frame18ConcreteAtom005_length, frame18ConcreteAtom006_length, frame18ConcreteAtom007_length, frame18ConcreteAtom008_length, frame18ConcreteAtom009_length, frame18ConcreteAtom010_length, frame18ConcreteAtom011_length, frame18ConcreteAtom012_length, frame18ConcreteAtom013_length, frame18ConcreteAtom014_length, frame18ConcreteAtom015_length, frame18ConcreteAtom016_length, frame18ConcreteAtom017_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame18ConcreteCell000
  · exact frame18ConcreteCell001
  · exact frame18ConcreteCell002
  · exact frame18ConcreteCell003
  · exact frame18ConcreteCell004
  · exact frame18ConcreteCell005
  · exact frame18ConcreteCell006
  · exact frame18ConcreteCell007
  · exact frame18ConcreteCell008
  · exact frame18ConcreteCell009
  · exact frame18ConcreteCell010
  · exact frame18ConcreteCell011
  · exact frame18ConcreteCell012
  · exact frame18ConcreteCell013
  · exact frame18ConcreteCell014
attribute [local irreducible] sem18MessageBytes
theorem frame18Address : RawTranscriptFrameBytes.absorb reply0054 18 row18Carrier.val = request0055 := by
  have stateBytes : bytes reply0054 = octets [77,195,65,23,31,63,196,57,114,28,153,146,59,77,207,197,196,211,110,206,201,67,229,90,251,14,211,212,186,76,97,124] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row18Carrier sem18MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame18Concrete_eq
#print axioms row18Erased
#print axioms frame18Address
end AspisRefine.Pinned
