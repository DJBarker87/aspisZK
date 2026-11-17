import AspisPinnedOpeningMessage30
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
theorem frame30Model_bytes : rowBytes pinnedParsed 30 = row30MessageBytes := row30Model_bytes
theorem frame30Bound : row30MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change row30MessageBytes.length ≤ 3717
  simp only [row30MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row30Carrier : SelectedTranscriptParams.Message := ⟨row30MessageBytes,frame30Bound⟩
theorem row30Erased : LiteralTranscript.erase (pinnedInput.proof 30) = .payload row30Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 30) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (30:Nat) ≠ 0), ite_eq_left (by omega : (30:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame30Model_bytes]
  have bounded : Messages.bounded row30MessageBytes = row30Carrier := Subtype.ext (Messages.bounded_exact _ frame30Bound)
  rw [bounded]
  rfl
def frame30ConcreteAtom000 : Bytes := octets [254,0,105,68,178,153,221,99,124,85,199,247,165,25,87,201,59,229,86,188,194,7,138,213,186,238,103,64,31,53,175,64]
theorem frame30ConcreteAtom000_length : frame30ConcreteAtom000.length = 32 := by rfl
def frame30ConcreteAtom001 : Bytes := octets [0,190]
theorem frame30ConcreteAtom001_length : frame30ConcreteAtom001.length = 2 := by rfl
def frame30ConcreteAtom002 : Bytes := octets [0,1,0,0,187,93,190,244,79,27,222,234,110,47,124,152,176,53,211,3,235,169,162,94,170,24,181,178,45,75,243,251,163,229,24,194,101,123,126,68,52,114,60,59,121,107,216,76,191,178,140,17,130,114,162,65,4,217,183,68,20,5,26,86,47,229,51,40,84,215,176,38,254,109,191,5,3,232,159,37,216,169,15,70,202,17,162,47,95,219,87,30,144,52,196,93,219,92,206,20,72,74,205,78,247,121,62,80,171,70,37,81,247,20,103,73,121,136,74,114,82,128,184,76,64,190,220,6]
theorem frame30ConcreteAtom002_length : frame30ConcreteAtom002.length = 128 := by rfl
def frame30ConcreteAtom003 : Bytes := octets [142,198,88,0,214,10,232,38,155,83,174,56,202,195,81,79,90,79,117,7,173,92,131,90,99,220,205,119,121,184,103,97,58,145,131,117,136,191,28,60,146,221,76,5,208,194,122,106,215,85,218,80,161,230,16,67,44,76,239,23,169,162,73,103,55,177,54,10,244,173,69,63,47,216,255,96,55,36,219,125,230,165,231,98,140,223,48,77,252,181,160,123,162,76,7,24,201,19,68,57,108,49,155,75,128,154,27,75,89,105,90,78,183,178,250,60,115,205,241,31,4,129,146,31,78,34,30,103]
theorem frame30ConcreteAtom003_length : frame30ConcreteAtom003.length = 128 := by rfl
def frame30ConcreteAtom004 : Bytes := octets [33,246,158,91]
theorem frame30ConcreteAtom004_length : frame30ConcreteAtom004.length = 4 := by rfl
def frame30ConcreteAtom005 : Bytes := octets [254,0,105,68,178,153,221,99,124,85,199,247,165,25,87,201,59,229,86,188,194,7,138,213,186,238,103,64,31,53,175,64,0,190,0,1,0,0,187,93,190,244,79,27,222,234,110,47,124,152,176,53,211,3,235,169,162,94,170,24,181,178,45,75,243,251,163,229,24,194,101,123,126,68,52,114,60,59,121,107,216,76,191,178,140,17,130,114,162,65,4,217,183,68,20,5,26,86,47,229,51,40,84,215,176,38,254,109,191,5,3,232,159,37,216,169,15,70,202,17,162,47,95,219,87,30,144,52]
theorem frame30ConcreteAtom005_length : frame30ConcreteAtom005.length = 128 := by rfl
def frame30ConcreteAtom006 : Bytes := octets [196,93,219,92,206,20,72,74,205,78,247,121,62,80,171,70,37,81,247,20,103,73,121,136,74,114,82,128,184,76,64,190,220,6,142,198,88,0,214,10,232,38,155,83,174,56,202,195,81,79,90,79,117,7,173,92,131,90,99,220,205,119,121,184,103,97,58,145,131,117,136,191,28,60,146,221,76,5,208,194,122,106,215,85,218,80,161,230,16,67,44,76,239,23,169,162,73,103,55,177,54,10,244,173,69,63,47,216,255,96,55,36,219,125,230,165,231,98,140,223,48,77,252,181,160,123,162,76]
theorem frame30ConcreteAtom006_length : frame30ConcreteAtom006.length = 128 := by rfl
def frame30ConcreteAtom007 : Bytes := octets [7,24,201,19,68,57,108,49,155,75,128,154,27,75,89,105,90,78,183,178,250,60,115,205,241,31,4,129,146,31,78,34,30,103,33,246,158,91]
theorem frame30ConcreteAtom007_length : frame30ConcreteAtom007.length = 38 := by rfl
def frame30Concrete : Bytes := frame30ConcreteAtom000 ++ frame30ConcreteAtom001 ++ (frame30ConcreteAtom002 ++ frame30ConcreteAtom003 ++ frame30ConcreteAtom004)
def frame30ConcreteRight : Bytes := (frame30ConcreteAtom005 ++ frame30ConcreteAtom006 ++ frame30ConcreteAtom007)
theorem frame30ConcreteRight_source : request0092 = frame30ConcreteRight := by rfl
attribute [local irreducible] frame30ConcreteAtom000 frame30ConcreteAtom001 frame30ConcreteAtom002 frame30ConcreteAtom003 frame30ConcreteAtom004 frame30ConcreteAtom005 frame30ConcreteAtom006 frame30ConcreteAtom007
theorem frame30ConcreteCell000 : slice frame30Concrete 0 64 = slice frame30ConcreteRight 0 64 := by
  simp only [slice, frame30Concrete, frame30ConcreteRight, frame30ConcreteAtom000, frame30ConcreteAtom001, frame30ConcreteAtom002, frame30ConcreteAtom005, frame30ConcreteAtom000_length, frame30ConcreteAtom001_length, frame30ConcreteAtom002_length, frame30ConcreteAtom003_length, frame30ConcreteAtom004_length, frame30ConcreteAtom005_length, frame30ConcreteAtom006_length, frame30ConcreteAtom007_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame30ConcreteCell001 : slice frame30Concrete 64 64 = slice frame30ConcreteRight 64 64 := by
  have dL0 : frame30ConcreteAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom000_length] <;> omega)
  have dL1 : frame30ConcreteAtom001.drop 32 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom001_length] <;> omega)
  simp only [slice, frame30Concrete, frame30ConcreteRight, frame30ConcreteAtom002, frame30ConcreteAtom005, frame30ConcreteAtom000_length, frame30ConcreteAtom001_length, frame30ConcreteAtom002_length, frame30ConcreteAtom003_length, frame30ConcreteAtom004_length, frame30ConcreteAtom005_length, frame30ConcreteAtom006_length, frame30ConcreteAtom007_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame30ConcreteCell002 : slice frame30Concrete 128 64 = slice frame30ConcreteRight 128 64 := by
  have dL0 : frame30ConcreteAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom000_length] <;> omega)
  have dL1 : frame30ConcreteAtom001.drop 96 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom001_length] <;> omega)
  have dR0 : frame30ConcreteAtom005.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom005_length] <;> omega)
  simp only [slice, frame30Concrete, frame30ConcreteRight, frame30ConcreteAtom002, frame30ConcreteAtom003, frame30ConcreteAtom006, frame30ConcreteAtom000_length, frame30ConcreteAtom001_length, frame30ConcreteAtom002_length, frame30ConcreteAtom003_length, frame30ConcreteAtom004_length, frame30ConcreteAtom005_length, frame30ConcreteAtom006_length, frame30ConcreteAtom007_length, dL0, dL1, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame30ConcreteCell003 : slice frame30Concrete 192 64 = slice frame30ConcreteRight 192 64 := by
  have dL0 : frame30ConcreteAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom000_length] <;> omega)
  have dL1 : frame30ConcreteAtom001.drop 160 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom001_length] <;> omega)
  have dL2 : frame30ConcreteAtom002.drop 158 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom002_length] <;> omega)
  have dR0 : frame30ConcreteAtom005.drop 192 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom005_length] <;> omega)
  simp only [slice, frame30Concrete, frame30ConcreteRight, frame30ConcreteAtom003, frame30ConcreteAtom006, frame30ConcreteAtom000_length, frame30ConcreteAtom001_length, frame30ConcreteAtom002_length, frame30ConcreteAtom003_length, frame30ConcreteAtom004_length, frame30ConcreteAtom005_length, frame30ConcreteAtom006_length, frame30ConcreteAtom007_length, dL0, dL1, dL2, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame30ConcreteCell004 : slice frame30Concrete 256 64 = slice frame30ConcreteRight 256 64 := by
  have dL0 : frame30ConcreteAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom000_length] <;> omega)
  have dL1 : frame30ConcreteAtom001.drop 224 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom001_length] <;> omega)
  have dL2 : frame30ConcreteAtom002.drop 222 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom002_length] <;> omega)
  have dR0 : frame30ConcreteAtom005.drop 256 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom005_length] <;> omega)
  have dR1 : frame30ConcreteAtom006.drop 128 = [] := List.drop_eq_nil_of_le (by rw [frame30ConcreteAtom006_length] <;> omega)
  simp only [slice, frame30Concrete, frame30ConcreteRight, frame30ConcreteAtom003, frame30ConcreteAtom004, frame30ConcreteAtom007, frame30ConcreteAtom000_length, frame30ConcreteAtom001_length, frame30ConcreteAtom002_length, frame30ConcreteAtom003_length, frame30ConcreteAtom004_length, frame30ConcreteAtom005_length, frame30ConcreteAtom006_length, frame30ConcreteAtom007_length, dL0, dL1, dL2, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame30Concrete_eq : frame30Concrete = request0092 := by
  rw [frame30ConcreteRight_source]
  apply eq_from_slices 5 64 _ _ (by simp only [frame30Concrete, frame30ConcreteAtom000_length, frame30ConcreteAtom001_length, frame30ConcreteAtom002_length, frame30ConcreteAtom003_length, frame30ConcreteAtom004_length, frame30ConcreteAtom005_length, frame30ConcreteAtom006_length, frame30ConcreteAtom007_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame30ConcreteRight, frame30ConcreteAtom000_length, frame30ConcreteAtom001_length, frame30ConcreteAtom002_length, frame30ConcreteAtom003_length, frame30ConcreteAtom004_length, frame30ConcreteAtom005_length, frame30ConcreteAtom006_length, frame30ConcreteAtom007_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame30ConcreteCell000
  · exact frame30ConcreteCell001
  · exact frame30ConcreteCell002
  · exact frame30ConcreteCell003
  · exact frame30ConcreteCell004
attribute [local irreducible] row30MessageBytes
theorem frame30Address : RawTranscriptFrameBytes.absorb reply0091 30 row30Carrier.val = request0092 := by
  have stateBytes : bytes reply0091 = octets [254,0,105,68,178,153,221,99,124,85,199,247,165,25,87,201,59,229,86,188,194,7,138,213,186,238,103,64,31,53,175,64] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row30Carrier row30MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame30Concrete_eq
#print axioms row30Erased
#print axioms frame30Address
end AspisRefine.Pinned
