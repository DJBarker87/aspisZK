import AspisPinnedSemanticMessage04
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
theorem frame04Model_bytes : rowBytes pinnedParsed 4 = sem04MessageBytes := by
  change (pinnedParsed.semantic[4]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem04Logical_bytes
theorem frame04Bound : sem04MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem04MessageBytes.length ≤ 3717
  simp only [sem04MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row04Carrier : SelectedTranscriptParams.Message := ⟨sem04MessageBytes,frame04Bound⟩
theorem row04Erased : LiteralTranscript.erase (pinnedInput.proof 4) = .payload row04Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 4) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (4:Nat) ≠ 0), ite_eq_left (by omega : (4:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame04Model_bytes]
  have bounded : Messages.bounded sem04MessageBytes = row04Carrier := Subtype.ext (Messages.bounded_exact _ frame04Bound)
  rw [bounded]
  rfl
def frame04ConcreteAtom000 : Bytes := octets [55,230,67,47,199,246,206,58,204,116,13,21,238,188,193,120,125,107,255,143,44,208,10,28,128,215,4,181,13,251,229,26]
theorem frame04ConcreteAtom000_length : frame04ConcreteAtom000.length = 32 := by rfl
def frame04ConcreteAtom001 : Bytes := octets [0,164]
theorem frame04ConcreteAtom001_length : frame04ConcreteAtom001.length = 2 := by rfl
def frame04ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame04ConcreteAtom002_length : frame04ConcreteAtom002.length = 5 := by rfl
def frame04ConcreteAtom003 : Bytes := octets [55,230,67,47,199,246,206,58,204,116,13,21,238,188,193,120,125,107,255,143,44,208,10,28,128,215,4,181,13,251,229,26,0,164,0,0,0,0,0]
theorem frame04ConcreteAtom003_length : frame04ConcreteAtom003.length = 39 := by rfl
def frame04Concrete : Bytes := frame04ConcreteAtom000 ++ frame04ConcreteAtom001 ++ frame04ConcreteAtom002
def frame04ConcreteRight : Bytes := frame04ConcreteAtom003
theorem frame04ConcreteRight_source : request0013 = frame04ConcreteRight := by rfl
attribute [local irreducible] frame04ConcreteAtom000 frame04ConcreteAtom001 frame04ConcreteAtom002 frame04ConcreteAtom003
theorem frame04ConcreteCell000 : slice frame04Concrete 0 64 = slice frame04ConcreteRight 0 64 := by
  simp only [slice, frame04Concrete, frame04ConcreteRight, frame04ConcreteAtom000, frame04ConcreteAtom001, frame04ConcreteAtom002, frame04ConcreteAtom003, frame04ConcreteAtom000_length, frame04ConcreteAtom001_length, frame04ConcreteAtom002_length, frame04ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame04Concrete_eq : frame04Concrete = request0013 := by
  rw [frame04ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame04Concrete, frame04ConcreteAtom000_length, frame04ConcreteAtom001_length, frame04ConcreteAtom002_length, frame04ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame04ConcreteRight, frame04ConcreteAtom000_length, frame04ConcreteAtom001_length, frame04ConcreteAtom002_length, frame04ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame04ConcreteCell000
attribute [local irreducible] sem04MessageBytes
theorem frame04Address : RawTranscriptFrameBytes.absorb reply0012 4 row04Carrier.val = request0013 := by
  have stateBytes : bytes reply0012 = octets [55,230,67,47,199,246,206,58,204,116,13,21,238,188,193,120,125,107,255,143,44,208,10,28,128,215,4,181,13,251,229,26] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row04Carrier sem04MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame04Concrete_eq
#print axioms row04Erased
#print axioms frame04Address
end AspisRefine.Pinned
