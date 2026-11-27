import AspisStage2Observed
import AspisCollisionModelLog

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Stage2
open FS FS2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredExperimentC4
open OraclePortStoredAdmissionC4
attribute [local instance] Classical.propDecidable

/-- Erased off-33 equality preserves every causal prefix, including rejection runs. -/
theorem transcript_off33 (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (stored : Bytes) (H : Bytes → State) (pub : LiteralTranscript.Public)
    (a b : LiteralByteProtocol.Proof)
    (same : ∀ j, j ≠ 33 → LiteralTranscript.erase (a j) = LiteralTranscript.erase (b j))
    (n : Nat) :
    LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub a n) =
    LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hm : LiteralTranscript.erase ((AspisR33.pr D).msg stored a n
        (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub a n)) =
        LiteralTranscript.erase ((AspisR33.protocolR33 D X).msg stored b n
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub b n)) := by
      by_cases hn : n = 33
      · change LiteralTranscript.erase (if n = 33 then AspisR33.derived33 stored
          (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub a n) else a n) =
          LiteralTranscript.erase (if n = 33 then AspisR33.derived33 stored
          (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub b n) else b n)
        rw [if_pos hn, if_pos hn]
        unfold AspisR33.derived33 AspisR33.read33
        rw [ih]
      · simpa only [AspisR33.pr, AspisR33.protocolR33, if_neg hn] using same n hn
    have hs : LiteralByteSampler.samp n
        (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub a n)
        ((AspisR33.pr D).msg stored a n (AspisR33.transcriptR33 (AspisR33.pr D) stored H pub a n)) =
        LiteralByteSampler.samp n
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub b n)
        ((AspisR33.protocolR33 D X).msg stored b n
          (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub b n)) := by
      unfold LiteralByteSampler.samp LiteralTranscript.samp
      rw [ih, hm]
    simp only [AspisR33.transcriptR33, LiteralTranscript.erasePrefix_ext]
    change _ = _
    rw [ih, hm]
    exact congrArg (fun c => (LiteralTranscript.erasePrefix
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub b n)).ext
      (LiteralTranscript.erase ((AspisR33.protocolR33 D X).msg stored b n
        (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) stored H pub b n))) c)
      (congrArg (fun s => (eval H s.toProgram).2) hs)

/-- The Rust-run duplicate event, over all three authenticated payload trees.
For RustAccepts the stored bytes, public statement and queries are its actual image. -/
def Bad (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (_c : EntryContext) (H : Bytes → State) (input : Input) : Prop :=
  ∃ parsed q, AspisOneTx.parseSummed input.stored = some parsed ∧
    queries (AspisOneTx.take33 (Messages.transcript D X input.statement input.stored parsed H 40)) = some q ∧
    Collision.LeafDupColl H parsed q

/-- Every model image in RustAccepts has the same reached prefix after canon.
This does not require acceptance of model arithmetic. -/
theorem image_reached (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (P : Prover) (H : Bytes → State) (pub : Join.Public) (proof : Aeneas.Std.Slice Aeneas.Std.U8)
    (mpub : Semantic.ModelPublic) (parsed : Parsed)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (image : InputImage pub proof (eval H P).2) :
    AspisR33.Run.reached40 D (canon P) H =
      Messages.transcript D X mpub (codecModelBytes proof) parsed H 40 := by
  obtain ⟨mpub',parsed',hpub',hp',stored,statement,same⟩ := image
  have ep : mpub' = mpub := Option.some.inj (Aeneas.Std.Result.ok_injective (hpub'.symm.trans hpub))
  have er : parsed' = parsed := Option.some.inj (hp'.symm.trans hp)
  have statement' := statement.trans ep
  have same' : ∀ j, j ≠ 33 → LiteralTranscript.erase ((eval H P).2.proof j) =
      LiteralTranscript.erase (Messages.baseMsgs (codecModelBytes proof) parsed j) := by
    simpa only [er] using same
  unfold AspisR33.Run.reached40 AspisR33.Run.input
  rw [canon_eval]
  change LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D)
    (eval H P).2.stored H (eval H P).2.statement
      (R16CanonReduction.proof (eval H P).2.proof) 40) = _
  rw [stored,statement']
  apply transcript_off33
  intro j hj
  rw [R16CanonReduction.erase_proof]
  rw [Messages.msgsOf_off33 D X mpub (codecModelBytes proof) parsed H j hj]
  exact same' j hj

#print axioms transcript_off33
#print axioms image_reached
end AspisRefine.Stage2
end
