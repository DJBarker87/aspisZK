import AspisR33FinalLiteral
import AspisRec40FinalLegacy

/-! R33 phase 2c effective-message legacy correspondence. Model only: deployed
packed `verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants are excluded. OLD generic address laws are reused pointwise, with no
executable H-dependent prover and no assumption on submitted slot 33. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FinalLegacy
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 LiteralLegacyRun
open LiteralDecoderEnrichment CanonicalCutEnrichedTranscript

/-- Valid submitted rows: first 33 and certificate rows 34--39. -/
def Valid40 (pf : Proof) : Prop :=
  (∀ i < 33, LiteralTranscript.valid i (pf i)) ∧ FinalLiteral.LateLiteral pf

theorem effective_valid40 (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) :
    AspisRec40.FinalLegacy.Valid40 (effectiveProof D stored H pub pf) := by
  refine ⟨?_, FinalLiteral.effective_lateLiteral D stored H pub pf hv.2⟩
  intro i hi
  rw [effectiveProof_off33 D stored H pub pf i (by omega)]
  exact hv.1 i hi

theorem message_eq40 (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) (i : Nat) (hi : i < 40) :
    LiteralTranscript.erase (effectiveMessage D stored H pub pf i) =
      legacyProtocol.msg (proof (effectiveProof D stored H pub pf)) i := by
  rw [effectiveMessage_eq]
  exact AspisRec40.FinalLegacy.message_eq40 _ (effective_valid40 D stored H pub pf hv) i hi

theorem erased_transcript_eq40 (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) (n : Nat) (hn : n ≤ 40) :
    LiteralTranscript.erasePrefix (transcriptR33 (pr D) stored H pub pf n) =
      legacyProtocol.transcript (fun a => H a.toBytes) pub
        (proof (effectiveProof D stored H pub pf)) n := by
  rw [transcript_effective, AspisRows40.Protocol.transcript_eq]
  exact AspisRec40.FinalLegacy.erased_transcript_eq40 D H pub _
    (effective_valid40 D stored H pub pf hv) n hn

theorem chain_eval_eq40 (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) (i : Nat) (hi : i < 40) :
    eval H (chainR33 (pr D) stored H pub pf i).toProgram =
      mapView Addr.toBytes (eval (fun a => H a.toBytes)
        (legacyProtocol.chain (fun a => H a.toBytes) pub
          (proof (effectiveProof D stored H pub pf)) i).toProgram) := by
  rw [chain_effective, AspisRows40.Protocol.chain_eq]
  exact AspisRec40.FinalLegacy.chain_eval_eq40 D H pub _
    (effective_valid40 D stored H pub pf hv) i hi

theorem chain_firstCell_eq40 (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) (n : Nat) (hn : n < 40) :
    firstCell (chainR33 (pr D) stored H pub pf n) =
      (firstCell (legacyProtocol.chain (fun b => H b.toBytes) pub
        (proof (effectiveProof D stored H pub pf)) n)).map Addr.toBytes := by
  rw [chain_effective]
  exact AspisRec40.FinalLegacy.chain_firstCell_eq40 D H pub _
    (effective_valid40 D stored H pub pf hv) n hn

theorem restricted_trace_eq40 {W : Type} (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (d : RawCutTranscriptRun.ErasedPrefix → RawCutTranscriptRun.ErasedMessage → Bool)
    (extract : UnifiedSampler.Public SelectedTranscriptParams.L →
      Table (Addr SelectedTranscriptParams.L) State → Option W)
    (dold : UnifiedSampler.Prefix LiteralTranscript.BytesMessage AspisWideTower.WideExact
      SelectedTranscriptParams.L → TranscriptView.Message LiteralTranscript.BytesMessage → Bool)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) :
    RawBoundedTrace.trace SelectedTranscriptParams.L
      (eval H (Starts.verifier D stored d pub pf)).1 =
      (eval (fun a => H a.toBytes)
        (AspisRec40.FinalRun.verifier AspisRec40.FinalLegacy.p AspisRec40.FinalLegacy.hD
          extract dold pub (proof (effectiveProof D stored H pub pf)))).1 := by
  rw [starts_effective]
  exact AspisRec40.FinalLegacy.restricted_trace_eq40 D (RawCutTranscriptRun.decisionOnBytes d)
    extract dold H pub _ (effective_valid40 D stored H pub pf hv)

theorem actual_prefix40 (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : Proof) (hv : Valid40 pf) (W : Words) (n : Nat) (hn : n ≤ 40) :
    restorePrefix W (LiteralTranscript.erasePrefix (transcriptR33 (pr D) stored H pub pf n)) =
      enrichPrefix W (transcriptR33 (pr D) stored H pub pf n) := by
  rw [transcript_effective, AspisRows40.Protocol.transcript_eq]
  exact AspisRec40.FinalLegacy.actual_prefix40 D H pub _
    (effective_valid40 D stored H pub pf hv) W n hn

#print axioms effective_valid40
#print axioms message_eq40
#print axioms erased_transcript_eq40
#print axioms chain_eval_eq40
#print axioms chain_firstCell_eq40
#print axioms restricted_trace_eq40
#print axioms actual_prefix40
end AspisR33.FinalLegacy
end
