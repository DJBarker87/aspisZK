import AspisPublicationPackedParser
import AspisPublicationAdaptiveReads

noncomputable section
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 AspisR1.OraclePortCompactDraft
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

/-- Totalize the existing bounded message carrier on malformed byte strings.
No claim that malformed data parse or accept is made. -/
def boundedMessage (bs : Bytes) : LiteralTranscript.BytesMessage :=
  if h : bs.length ≤ SelectedTranscriptParams.D then ⟨bs,h⟩ else ⟨[],Nat.zero_le _⟩

theorem boundedMessage_bytes (bs : Bytes) (bound : bs.length ≤ SelectedTranscriptParams.D) :
    (boundedMessage bs).val = bs := by simp only [boundedMessage,dif_pos bound]

/-- This is precisely the stored-certificate interval in AlignedCert.
Rows before 34 use the existing rowBytes; row 33 is computed by the verifier
itself and its parser slot is immaterial. -/
def fullRowBytes (p : Parsed) (i : Nat) : Bytes :=
  if 34 ≤ i ∧ i < AspisRows40.Labels.rowCount then
    framed (slice p.wire (AspisOneTx.certificateStart + 64*(i-34)) 64)
  else rowBytes p i

def emptyC1Word : LiteralTranscript.C1Word := fun _ => (fun _ => 0,0)
def emptyC2Word : LiteralTranscript.C2Word := fun _ _ => 0
def emptyVWord : LiteralTranscript.VWord := fun _ => 0

/-- Word annotations are not wire fields; the full verifier ignores them
by its existing verifier_enrich theorem. This parser supplies constant
annotations, not secret witness words. Root and all row bytes are read from
the concrete packed view. Source execution correspondence remains separate. -/
def literalProof (p : Parsed) : AspisR1.LiteralByteProtocol.Proof := fun i =>
  if i = 0 then .initial ((SemanticRecordCodec.decodeState (root0 p)).getD (fun _ => 0)) emptyC1Word
  else if i = 2 then .c2 (boundedMessage (fullRowBytes p i)) emptyC2Word
  else if i = 30 then .second (boundedMessage (fullRowBytes p i)) emptyVWord
  else .payload (boundedMessage (fullRowBytes p i))

/-- Concrete total literal-proof parser, replacing the arbitrary callback
for this model view. A failed packed parse yields an invalid row-zero payload.
The native Serializer8/wire-generation refinement is NOT inferred here. -/
def fullParser : FullProofParser := fun bs =>
  match AspisOneTx.parseSummed bs with
  | none => fun _ => .payload (boundedMessage [])
  | some p => literalProof p

theorem fullParser_parsed (bs : Bytes) (p : Parsed)
    (parsed : AspisOneTx.parseSummed bs = some p) : fullParser bs = literalProof p := by
  simp only [fullParser,parsed]

theorem fullParser_initial (bs : Bytes) (p : Parsed)
    (parsed : AspisOneTx.parseSummed bs = some p) :
    fullParser bs 0 = .initial ((SemanticRecordCodec.decodeState (root0 p)).getD (fun _ => 0)) emptyC1Word := by
  rw [fullParser_parsed bs p parsed]
  simp only [literalProof,ite_true]

/-- All non-word row encodings are taken from the same parsed byte record.
The bound is retained here; the source-specific row-width join is separate. -/
theorem literalProof_erased (p : Parsed) (i : Nat) (nonzero : i ≠ 0)
    (bound : (fullRowBytes p i).length ≤ SelectedTranscriptParams.D) :
    LiteralTranscript.erase (literalProof p i) =
      .payload ⟨fullRowBytes p i,bound⟩ := by
  have box : boundedMessage (fullRowBytes p i) = ⟨fullRowBytes p i,bound⟩ := by
    apply Subtype.ext
    exact boundedMessage_bytes _ bound
  unfold literalProof
  rw [if_neg nonzero]
  by_cases h2 : i = 2
  · rw [if_pos h2,box]; rfl
  · rw [if_neg h2]
    by_cases h30 : i = 30
    · rw [if_pos h30,box]; rfl
    · rw [if_neg h30,box]; rfl

/-- A concrete parser view still has the actual full verifier's adaptive
addresses. This is a total reconstruction-domain regression on every packed
parse success, not an accepting-publication impossibility theorem. -/
theorem concrete_no_oracle_free_exact_exposure (D : LiteralByteProtocol.Decoder)
    (pub : Publication) (p : Parsed) (parsed : packedView pub = some p) :
    ¬ ∃ xs : List Bytes, ∀ H : Bytes → State, verifierExposedAt D fullParser H pub = xs := by
  exact no_oracle_free_exact_verifier_exposure D fullParser pub _ emptyC1Word
    (fullParser_initial pub.proofBytes p parsed)

#print axioms boundedMessage_bytes
#print axioms fullParser_parsed
#print axioms fullParser_initial
#print axioms literalProof_erased
#print axioms concrete_no_oracle_free_exact_exposure
end ManySpend2.AspisPublication
