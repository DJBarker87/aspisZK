import AspisPinnedSemanticMessage07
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
theorem frame07Model_bytes : rowBytes pinnedParsed 7 = sem07MessageBytes := by
  change (pinnedParsed.semantic[7]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem07Logical_bytes
theorem frame07Bound : sem07MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem07MessageBytes.length ≤ 3717
  simp only [sem07MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row07Carrier : SelectedTranscriptParams.Message := ⟨sem07MessageBytes,frame07Bound⟩
theorem row07Erased : LiteralTranscript.erase (pinnedInput.proof 7) = .payload row07Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 7) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (7:Nat) ≠ 0), ite_eq_left (by omega : (7:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame07Model_bytes]
  have bounded : Messages.bounded sem07MessageBytes = row07Carrier := Subtype.ext (Messages.bounded_exact _ frame07Bound)
  rw [bounded]
  rfl
def frame07ConcreteAtom000 : Bytes := octets [236,55,68,250,65,162,125,254,153,134,92,191,22,88,238,98,0,80,76,96,88,253,128,125,93,9,94,109,181,30,244,72]
theorem frame07ConcreteAtom000_length : frame07ConcreteAtom000.length = 32 := by rfl
def frame07ConcreteAtom001 : Bytes := octets [0,167]
theorem frame07ConcreteAtom001_length : frame07ConcreteAtom001.length = 2 := by rfl
def frame07ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame07ConcreteAtom002_length : frame07ConcreteAtom002.length = 5 := by rfl
def frame07ConcreteAtom003 : Bytes := octets [236,55,68,250,65,162,125,254,153,134,92,191,22,88,238,98,0,80,76,96,88,253,128,125,93,9,94,109,181,30,244,72,0,167,0,0,0,0,0]
theorem frame07ConcreteAtom003_length : frame07ConcreteAtom003.length = 39 := by rfl
def frame07Concrete : Bytes := frame07ConcreteAtom000 ++ frame07ConcreteAtom001 ++ frame07ConcreteAtom002
def frame07ConcreteRight : Bytes := frame07ConcreteAtom003
theorem frame07ConcreteRight_source : request0022 = frame07ConcreteRight := by rfl
attribute [local irreducible] frame07ConcreteAtom000 frame07ConcreteAtom001 frame07ConcreteAtom002 frame07ConcreteAtom003
theorem frame07ConcreteCell000 : slice frame07Concrete 0 64 = slice frame07ConcreteRight 0 64 := by
  simp only [slice, frame07Concrete, frame07ConcreteRight, frame07ConcreteAtom000, frame07ConcreteAtom001, frame07ConcreteAtom002, frame07ConcreteAtom003, frame07ConcreteAtom000_length, frame07ConcreteAtom001_length, frame07ConcreteAtom002_length, frame07ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame07Concrete_eq : frame07Concrete = request0022 := by
  rw [frame07ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame07Concrete, frame07ConcreteAtom000_length, frame07ConcreteAtom001_length, frame07ConcreteAtom002_length, frame07ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame07ConcreteRight, frame07ConcreteAtom000_length, frame07ConcreteAtom001_length, frame07ConcreteAtom002_length, frame07ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame07ConcreteCell000
attribute [local irreducible] sem07MessageBytes
theorem frame07Address : RawTranscriptFrameBytes.absorb reply0021 7 row07Carrier.val = request0022 := by
  have stateBytes : bytes reply0021 = octets [236,55,68,250,65,162,125,254,153,134,92,191,22,88,238,98,0,80,76,96,88,253,128,125,93,9,94,109,181,30,244,72] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row07Carrier sem07MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame07Concrete_eq
#print axioms row07Erased
#print axioms frame07Address
end AspisRefine.Pinned
