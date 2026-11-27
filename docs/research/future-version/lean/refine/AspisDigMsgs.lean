import AspisDigOperations

/-! Round 7: byte-to-message construction, deployed packed/two-fold path only.
Public bytes remain opaque. This is a mathematical pointwise function of H,
not a zero-query prover transformation. Invalid/oversized parser views are
explicitly totalized by truncation; the named parser bounds remove it. Literal
word annotations are zero placeholders: their recovery is outside this byte
abstraction, and no word/authentication/acceptance claim is made here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open FS FS2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft

/-- Keep the supplied semantic parse, but read all other regions from b itself. -/
def storedView (b : Bytes) (parsed : Parsed) : Parsed := ⟨b, parsed.semantic⟩

def bounded (bs : Bytes) : SelectedTranscriptParams.Message :=
  ⟨bs.take SelectedTranscriptParams.D, by simp only [List.length_take]; omega⟩

theorem bounded_exact (bs : Bytes) (h : bs.length ≤ SelectedTranscriptParams.D) :
    (bounded bs).val = bs := List.take_of_length_le h

/-- Inverse of the model's state byte map on exactly 32 bytes; zero default
only makes the construction total on rejected short inputs. -/
def rootState (b : Bytes) : State := fun i => (slice b 16 32)[i.val]?.getD 0

theorem rootState_bytes (b : Bytes) (h : 48 ≤ b.length) :
    bytes (rootState b) = slice b 16 32 := by
  have hl := AspisOneTx.slice_length b 16 32 h
  apply List.ext_getElem
  · simpa [bytes] using hl.symm
  · intro i hi hj
    simp only [bytes, List.getElem_ofFn, rootState]
    exact List.getElem?_eq_getElem hj ▸ rfl

/-- Exact certificate supplier on b, including short slices on rejected inputs. -/
def certificatePayload (b : Bytes) (j : Nat) : Bytes :=
  slice b (AspisOneTx.certificateStart + 64*j) 64

/-- Rows other than 33 need no oracle. -/
def baseMsgs (b : Bytes) (parsed : Parsed) (i : Nat) : LiteralTranscript.Message :=
  if i = 0 then .initial (rootState b) (fun _ => (fun _ => 0, 0))
  else if i < 33 then
    let m := bounded (rowBytes (storedView b parsed) i)
    if i = 2 then .c2 m (fun _ _ => 0)
    else if i = 30 then .second m (fun _ => 0)
    else .payload m
  else if i = 33 then AspisR33.claimsMessage 0 0
  else .payload (bounded (framed (certificatePayload b (i-34))))

/-- The row-33 slot is filled consistently with the model's internal reader.
The first 33 transcript rows do not read that slot. No public parsing occurs. -/
def msgsOf (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed)
    (H : Bytes → State) (i : Nat) : LiteralTranscript.Message :=
  if i = 33 then AspisR33.derived33 b
    (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub (baseMsgs b parsed) 33)
  else baseMsgs b parsed i

theorem msgsOf_off33 (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed)
    (H : Bytes → State) (i : Nat) (hi : i ≠ 33) :
    msgsOf D E pub b parsed H i = baseMsgs b parsed i := if_neg hi

/-- Parser obligation: expanded records fit the existing model carrier.
This is a byte-size fact, not a message/refinement equation. -/
def ParseFact_rowBounds (b : Bytes) (parsed : Parsed) : Prop :=
  ∀ i, 0 < i → i < 33 →
    (rowBytes (storedView b parsed) i).length ≤ SelectedTranscriptParams.D

theorem early_bytes (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed)
    (H : Bytes → State) (ParseFact_bounds : ParseFact_rowBounds b parsed)
    (i : Nat) (lo : 0 < i) (hi : i < 33) :
    LiteralTranscript.erase (msgsOf D E pub b parsed H i) =
      .payload ⟨rowBytes (storedView b parsed) i, ParseFact_bounds i lo hi⟩ := by
  rw [msgsOf_off33 D E pub b parsed H i (by omega)]
  simp only [baseMsgs, if_neg (by omega : i ≠ 0), if_pos hi]
  have hm : bounded (rowBytes (storedView b parsed) i) =
      ⟨rowBytes (storedView b parsed) i, ParseFact_bounds i lo hi⟩ :=
    Subtype.ext (bounded_exact _ (ParseFact_bounds i lo hi))
  rw [hm]
  by_cases h2 : i = 2 <;> by_cases h30 : i = 30 <;>
    simp [h2, h30, LiteralTranscript.erase]

theorem framed_length (bs : Bytes) : (framed bs).length = 4 + bs.length := by
  simp [framed, le32]

theorem cert_bound (b : Bytes) (j : Nat) :
    (framed (certificatePayload b j)).length ≤ SelectedTranscriptParams.D := by
  rw [framed_length]
  have hh : (certificatePayload b j).length ≤ 64 := List.length_take_le _ _
  change 4 + (certificatePayload b j).length ≤ 3717
  omega

theorem certificate_bytes (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed)
    (H : Bytes → State) (j : Nat) :
    LiteralTranscript.erase (msgsOf D E pub b parsed H (34+j)) =
      .payload ⟨framed (certificatePayload b j), cert_bound b j⟩ := by
  rw [msgsOf_off33 D E pub b parsed H (34+j) (by omega)]
  simp only [baseMsgs, if_neg (by omega : 34+j ≠ 0),
    if_neg (by omega : ¬34+j < 33), if_neg (by omega : 34+j ≠ 33)]
  simp only [show 34+j-34 = j by omega]
  exact congrArg TranscriptView.Message.payload
    (Subtype.ext (bounded_exact _ (cert_bound b j)))

theorem prefix_msgsOf (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed)
    (H : Bytes → State) (n : Nat) (hn : n ≤ 33) :
    AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
      (msgsOf D E pub b parsed H) n =
    AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub (baseMsgs b parsed) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [AspisR33.transcriptR33,
      AspisR33.message_off33 D E b _ n _ (by omega),
      msgsOf_off33 D E pub b parsed H n (by omega), ih (by omega)]

/-- Consistency of the otherwise dead submitted slot with the actual causal row. -/
theorem row33_consistent (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State) :
    msgsOf D E pub b parsed H 33 = AspisR33.derived33 b
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D E) b H pub
        (msgsOf D E pub b parsed H) 33) := by
  rw [prefix_msgsOf D E pub b parsed H 33 (by omega)]
  rfl

#print axioms bounded_exact
#print axioms rootState_bytes
#print axioms early_bytes
#print axioms framed_length
#print axioms cert_bound
#print axioms certificate_bytes
#print axioms prefix_msgsOf
#print axioms row33_consistent
end AspisRefine.Messages
