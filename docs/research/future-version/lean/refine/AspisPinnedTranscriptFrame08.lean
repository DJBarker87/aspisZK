import AspisPinnedSemanticMessage08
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
theorem frame08Model_bytes : rowBytes pinnedParsed 8 = sem08MessageBytes := by
  change (pinnedParsed.semantic[8]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem08Logical_bytes
theorem frame08Bound : sem08MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem08MessageBytes.length ≤ 3717
  simp only [sem08MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row08Carrier : SelectedTranscriptParams.Message := ⟨sem08MessageBytes,frame08Bound⟩
theorem row08Erased : LiteralTranscript.erase (pinnedInput.proof 8) = .payload row08Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 8) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (8:Nat) ≠ 0), ite_eq_left (by omega : (8:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame08Model_bytes]
  have bounded : Messages.bounded sem08MessageBytes = row08Carrier := Subtype.ext (Messages.bounded_exact _ frame08Bound)
  rw [bounded]
  rfl
def frame08ConcreteAtom000 : Bytes := octets [138,93,220,123,231,175,221,19,99,150,59,108,108,91,9,61,128,29,52,182,235,155,10,208,50,43,254,199,188,88,144,252]
theorem frame08ConcreteAtom000_length : frame08ConcreteAtom000.length = 32 := by rfl
def frame08ConcreteAtom001 : Bytes := octets [0,168]
theorem frame08ConcreteAtom001_length : frame08ConcreteAtom001.length = 2 := by rfl
def frame08ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame08ConcreteAtom002_length : frame08ConcreteAtom002.length = 5 := by rfl
def frame08ConcreteAtom003 : Bytes := octets [138,93,220,123,231,175,221,19,99,150,59,108,108,91,9,61,128,29,52,182,235,155,10,208,50,43,254,199,188,88,144,252,0,168,0,0,0,0,0]
theorem frame08ConcreteAtom003_length : frame08ConcreteAtom003.length = 39 := by rfl
def frame08Concrete : Bytes := frame08ConcreteAtom000 ++ frame08ConcreteAtom001 ++ frame08ConcreteAtom002
def frame08ConcreteRight : Bytes := frame08ConcreteAtom003
theorem frame08ConcreteRight_source : request0025 = frame08ConcreteRight := by rfl
attribute [local irreducible] frame08ConcreteAtom000 frame08ConcreteAtom001 frame08ConcreteAtom002 frame08ConcreteAtom003
theorem frame08ConcreteCell000 : slice frame08Concrete 0 64 = slice frame08ConcreteRight 0 64 := by
  simp only [slice, frame08Concrete, frame08ConcreteRight, frame08ConcreteAtom000, frame08ConcreteAtom001, frame08ConcreteAtom002, frame08ConcreteAtom003, frame08ConcreteAtom000_length, frame08ConcreteAtom001_length, frame08ConcreteAtom002_length, frame08ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame08Concrete_eq : frame08Concrete = request0025 := by
  rw [frame08ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame08Concrete, frame08ConcreteAtom000_length, frame08ConcreteAtom001_length, frame08ConcreteAtom002_length, frame08ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame08ConcreteRight, frame08ConcreteAtom000_length, frame08ConcreteAtom001_length, frame08ConcreteAtom002_length, frame08ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame08ConcreteCell000
attribute [local irreducible] sem08MessageBytes
theorem frame08Address : RawTranscriptFrameBytes.absorb reply0024 8 row08Carrier.val = request0025 := by
  have stateBytes : bytes reply0024 = octets [138,93,220,123,231,175,221,19,99,150,59,108,108,91,9,61,128,29,52,182,235,155,10,208,50,43,254,199,188,88,144,252] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row08Carrier sem08MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame08Concrete_eq
#print axioms row08Erased
#print axioms frame08Address
end AspisRefine.Pinned
