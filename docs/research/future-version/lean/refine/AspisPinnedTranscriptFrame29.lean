import AspisPinnedOpeningMessage29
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
theorem frame29Model_bytes : rowBytes pinnedParsed 29 = row29MessageBytes := row29Model_bytes
theorem frame29Bound : row29MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change row29MessageBytes.length ≤ 3717
  simp only [row29MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row29Carrier : SelectedTranscriptParams.Message := ⟨row29MessageBytes,frame29Bound⟩
theorem row29Erased : LiteralTranscript.erase (pinnedInput.proof 29) = .payload row29Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 29) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (29:Nat) ≠ 0), ite_eq_left (by omega : (29:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame29Model_bytes]
  have bounded : Messages.bounded row29MessageBytes = row29Carrier := Subtype.ext (Messages.bounded_exact _ frame29Bound)
  rw [bounded]
  rfl
def frame29ConcreteAtom000 : Bytes := octets [82,70,200,198,72,232,243,38,233,43,79,68,126,3,61,243,48,80,43,154,237,12,144,233,183,209,215,243,11,172,58,137]
theorem frame29ConcreteAtom000_length : frame29ConcreteAtom000.length = 32 := by rfl
def frame29ConcreteAtom001 : Bytes := octets [0,189]
theorem frame29ConcreteAtom001_length : frame29ConcreteAtom001.length = 2 := by rfl
def frame29ConcreteAtom002 : Bytes := octets [224,0,0,0,199,91,117,51,5,6,13,60,84,40,150,102,136,201,119,59,85,240,86,109,240,177,50,109,149,15,41,59,232,193,211,0,59,0,18,114,12,133,99,7,253,70,109,23,214,133,52,76,13,33,89,91,59,188,48,78,44,145,121,97,179,89,201,98,118,199,206,92,192,3,66,32,94,161,81,100,154,35,173,17,38,190,132,34,219,241,208,62,127,93,126,44,24,65,116,50,52,158,24,114,146,29,109,62,203,159,161,33,86,25,61,24,100,2,128,115,100,145,87,27,134,53,59,98]
theorem frame29ConcreteAtom002_length : frame29ConcreteAtom002.length = 128 := by rfl
def frame29ConcreteAtom003 : Bytes := octets [79,115,176,56,23,55,69,78,207,122,125,52,166,27,49,57,138,39,249,53,110,95,177,56,197,91,181,85,114,227,158,87,62,102,117,79,71,78,180,99,125,191,164,86,48,100,134,47,144,65,158,13,135,79,16,19,16,202,192,89,59,109,160,64,37,32,137,22,14,179,178,58,110,151,146,18,11,113,20,39,248,219,233,116,140,105,82,50,13,102,162,7,119,255,116,95,142,145,127,46]
theorem frame29ConcreteAtom003_length : frame29ConcreteAtom003.length = 100 := by rfl
def frame29ConcreteAtom004 : Bytes := octets [82,70,200,198,72,232,243,38,233,43,79,68,126,3,61,243,48,80,43,154,237,12,144,233,183,209,215,243,11,172,58,137,0,189,224,0,0,0,199,91,117,51,5,6,13,60,84,40,150,102,136,201,119,59,85,240,86,109,240,177,50,109,149,15,41,59,232,193,211,0,59,0,18,114,12,133,99,7,253,70,109,23,214,133,52,76,13,33,89,91,59,188,48,78,44,145,121,97,179,89,201,98,118,199,206,92,192,3,66,32,94,161,81,100,154,35,173,17,38,190,132,34,219,241,208,62,127,93]
theorem frame29ConcreteAtom004_length : frame29ConcreteAtom004.length = 128 := by rfl
def frame29ConcreteAtom005 : Bytes := octets [126,44,24,65,116,50,52,158,24,114,146,29,109,62,203,159,161,33,86,25,61,24,100,2,128,115,100,145,87,27,134,53,59,98,79,115,176,56,23,55,69,78,207,122,125,52,166,27,49,57,138,39,249,53,110,95,177,56,197,91,181,85,114,227,158,87,62,102,117,79,71,78,180,99,125,191,164,86,48,100,134,47,144,65,158,13,135,79,16,19,16,202,192,89,59,109,160,64,37,32,137,22,14,179,178,58,110,151,146,18,11,113,20,39,248,219,233,116,140,105,82,50,13,102,162,7,119,255]
theorem frame29ConcreteAtom005_length : frame29ConcreteAtom005.length = 128 := by rfl
def frame29ConcreteAtom006 : Bytes := octets [116,95,142,145,127,46]
theorem frame29ConcreteAtom006_length : frame29ConcreteAtom006.length = 6 := by rfl
def frame29Concrete : Bytes := frame29ConcreteAtom000 ++ frame29ConcreteAtom001 ++ (frame29ConcreteAtom002 ++ frame29ConcreteAtom003)
def frame29ConcreteRight : Bytes := (frame29ConcreteAtom004 ++ frame29ConcreteAtom005 ++ frame29ConcreteAtom006)
theorem frame29ConcreteRight_source : request0089 = frame29ConcreteRight := by rfl
attribute [local irreducible] frame29ConcreteAtom000 frame29ConcreteAtom001 frame29ConcreteAtom002 frame29ConcreteAtom003 frame29ConcreteAtom004 frame29ConcreteAtom005 frame29ConcreteAtom006
theorem frame29ConcreteCell000 : slice frame29Concrete 0 64 = slice frame29ConcreteRight 0 64 := by
  simp only [slice, frame29Concrete, frame29ConcreteRight, frame29ConcreteAtom000, frame29ConcreteAtom001, frame29ConcreteAtom002, frame29ConcreteAtom004, frame29ConcreteAtom000_length, frame29ConcreteAtom001_length, frame29ConcreteAtom002_length, frame29ConcreteAtom003_length, frame29ConcreteAtom004_length, frame29ConcreteAtom005_length, frame29ConcreteAtom006_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame29ConcreteCell001 : slice frame29Concrete 64 64 = slice frame29ConcreteRight 64 64 := by
  have dL0 : frame29ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom000_length] <;> omega)
  have dL1 : frame29ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom001_length] <;> omega)
  simp only [slice, frame29Concrete, frame29ConcreteRight, frame29ConcreteAtom002, frame29ConcreteAtom004, frame29ConcreteAtom000_length, frame29ConcreteAtom001_length, frame29ConcreteAtom002_length, frame29ConcreteAtom003_length, frame29ConcreteAtom004_length, frame29ConcreteAtom005_length, frame29ConcreteAtom006_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame29ConcreteCell002 : slice frame29Concrete 128 64 = slice frame29ConcreteRight 128 64 := by
  have dL0 : frame29ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom000_length] <;> omega)
  have dL1 : frame29ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom001_length] <;> omega)
  have dR0 : frame29ConcreteAtom004.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom004_length] <;> omega)
  simp only [slice, frame29Concrete, frame29ConcreteRight, frame29ConcreteAtom002, frame29ConcreteAtom003, frame29ConcreteAtom005, frame29ConcreteAtom000_length, frame29ConcreteAtom001_length, frame29ConcreteAtom002_length, frame29ConcreteAtom003_length, frame29ConcreteAtom004_length, frame29ConcreteAtom005_length, frame29ConcreteAtom006_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame29ConcreteCell003 : slice frame29Concrete 192 64 = slice frame29ConcreteRight 192 64 := by
  have dL0 : frame29ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom000_length] <;> omega)
  have dL1 : frame29ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom001_length] <;> omega)
  have dL2 : frame29ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom002_length] <;> omega)
  have dR0 : frame29ConcreteAtom004.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom004_length] <;> omega)
  simp only [slice, frame29Concrete, frame29ConcreteRight, frame29ConcreteAtom003, frame29ConcreteAtom005, frame29ConcreteAtom000_length, frame29ConcreteAtom001_length, frame29ConcreteAtom002_length, frame29ConcreteAtom003_length, frame29ConcreteAtom004_length, frame29ConcreteAtom005_length, frame29ConcreteAtom006_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame29ConcreteCell004 : slice frame29Concrete 256 64 = slice frame29ConcreteRight 256 64 := by
  have dL0 : frame29ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom000_length] <;> omega)
  have dL1 : frame29ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom001_length] <;> omega)
  have dL2 : frame29ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom002_length] <;> omega)
  have dR0 : frame29ConcreteAtom004.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom004_length] <;> omega)
  have dR1 : frame29ConcreteAtom005.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame29ConcreteAtom005_length] <;> omega)
  simp only [slice, frame29Concrete, frame29ConcreteRight, frame29ConcreteAtom003, frame29ConcreteAtom006, frame29ConcreteAtom000_length, frame29ConcreteAtom001_length, frame29ConcreteAtom002_length, frame29ConcreteAtom003_length, frame29ConcreteAtom004_length, frame29ConcreteAtom005_length, frame29ConcreteAtom006_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame29Concrete_eq : frame29Concrete = request0089 := by
  rw [frame29ConcreteRight_source]
  apply eq_from_slices 5 64 _ _ (by simp only [frame29Concrete, frame29ConcreteAtom000_length, frame29ConcreteAtom001_length, frame29ConcreteAtom002_length, frame29ConcreteAtom003_length, frame29ConcreteAtom004_length, frame29ConcreteAtom005_length, frame29ConcreteAtom006_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame29ConcreteRight, frame29ConcreteAtom000_length, frame29ConcreteAtom001_length, frame29ConcreteAtom002_length, frame29ConcreteAtom003_length, frame29ConcreteAtom004_length, frame29ConcreteAtom005_length, frame29ConcreteAtom006_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame29ConcreteCell000
  · exact frame29ConcreteCell001
  · exact frame29ConcreteCell002
  · exact frame29ConcreteCell003
  · exact frame29ConcreteCell004
attribute [local irreducible] row29MessageBytes
theorem frame29Address : RawTranscriptFrameBytes.absorb reply0088 29 row29Carrier.val = request0089 := by
  have stateBytes : bytes reply0088 = octets [82,70,200,198,72,232,243,38,233,43,79,68,126,3,61,243,48,80,43,154,237,12,144,233,183,209,215,243,11,172,58,137] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row29Carrier row29MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame29Concrete_eq
#print axioms row29Erased
#print axioms frame29Address
end AspisRefine.Pinned
