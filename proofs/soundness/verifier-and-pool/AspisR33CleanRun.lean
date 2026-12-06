import AspisR33ChargedFinalDecoding
import AspisRec40CleanRun

/-! Causal all-row first-hit adapter. Model only: packed verify_hooked, two-fold;
external-certificate and one-fold paths excluded. Effective views are data only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisR33.CleanRun
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open RawCutWordsFromView (frame frameFromView)
abbrev base (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  eval H (ChargePrefix.base D P)
abbrev r1base (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  eval H (Frozen2StartChargePrefix.base D P)

theorem base_split (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (∃ tail, (base D P H).1 = (r1base D P H).1 ++ tail) ∧
      (base D P H).2.1 = (r1base D P H).2.1 := by
  constructor
  · change ∃ tail, (eval H (ChargePrefix.base D P)).1 = _
    rw [ChargePrefix.base_eval]
    exact WordRun.split D (canon P) H
  · unfold base r1base
    rw [ChargePrefix.base_eval, Frozen2StartChargePrefix.base,
      RawCutProverCompiler.experiment_eval, OraclePortStoredProjectionC4.project_eval]

theorem words_base_eq (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    BinCompiledRunWordStability.wordsFromRun D (base D P H) =
      BinCompiledRunWordStability.wordsFromRun D (r1base D P H) := by
  rw [ChargedFinalDecoding.base_words, WordStability.original_words]
  have frames (i : Nat) (hi : i < 33) :
      frameFromView D (WordRun.Run40 D (canon P) H) i = frameFromView D (r1base D P H) i := by
    rw [WordRun.frameFromView_eq40 D (canon P) H i (by omega), WordRun.early_frame D (canon P) H i hi]
    exact (RawCutWordsFromView.frameFromView_eq D (fun _ _ => true)
      (Frozen2StartChargePrefix.prover P) H i (by omega)).symm
  obtain ⟨tail, ht⟩ := WordRun.split D (canon P) H
  have cuts (i : Nat) (hi : i < 33) :
      BinRawByteCutRecovery.cut (WordRun.Run40 D (canon P) H).1 (frameFromView D (r1base D P H) i) =
        BinRawByteCutRecovery.cut (r1base D P H).1 (frameFromView D (r1base D P H) i) := by
    rw [ht]
    apply OracleProgramRecording.cut_append_of_read
    rw [RawCutWordsFromView.frameFromView_eq D (fun _ _ => true)
      (Frozen2StartChargePrefix.prover P) H i (by omega)]
    exact AspisRec40.CleanRun.frame_read_r1 D P H i hi
  unfold BinCompiledRunWordStability.wordsFromRun
  rw [frames 0 (by decide), frames 2 (by decide), frames 30 (by decide)]
  unfold BinCanonicalCutWords.wordsFromRawCuts BinCanonicalCutWords.rawC1Map
    BinCanonicalCutWords.rawC2Map BinCanonicalCutWords.rawFoldedMap
  dsimp only
  rw [cuts 0 (by decide), cuts 2 (by decide), cuts 30 (by decide)]

theorem charged_split (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (∃ tail, (eval H (ChargePrefix.charged D P)).1 =
      (eval H (Frozen2StartChargePrefix.charged D P)).1 ++ tail) ∧
    (eval H (ChargePrefix.charged D P)).2.1 =
      (eval H (Frozen2StartChargePrefix.charged D P)).2.1 := by
  obtain ⟨⟨tail, ht⟩, hs⟩ := base_split D P H
  rw [ChargePrefix.charged_eval, Frozen2StartChargePrefix.charged_eval]
  exact ⟨⟨tail, ht⟩, by rw [words_base_eq, hs]⟩

def Decodes40 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView) : Prop :=
  ∀ n a, n < 40 → firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a →
    ∃ own pend g, AspisRows40.FinalStarts.decFinal a (tableBefore emptyTable v.1 a) = some (own,pend,g) ∧
      bfollow g (traceFrom v.1 a) own pend (tableBefore emptyTable v.1 a) =
        some (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 n,
          effectiveMessage D s H v.2.1.1 v.2.1.2 n,
          (eval H (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n).toProgram).2)

theorem decodes_r1rows (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat)
    (hQ : firstReads emptyTable (base D P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (base D P H).1)
    (format : RWireCheckedFormat.Format (base D P H).2.1.2)
    (tag : (base D P H).2.1.1.tag = 2)
    (n : Nat) (a : Bytes) (hn : n < 33)
    (hfirst : firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (ChargePrefix.charged D P)).2.1.1 (eval H (ChargePrefix.charged D P)).2.1.2 n) = some a) :
    let v := eval H (ChargePrefix.charged D P)
    ∃ own pend g, AspisRows40.FinalStarts.decFinal a (tableBefore emptyTable v.1 a) = some (own,pend,g) ∧
      bfollow g (traceFrom v.1 a) own pend (tableBefore emptyTable v.1 a) =
        some (transcriptR33 (pr D) (eval H (canon P)).2.stored H v.2.1.1 v.2.1.2 n,
          effectiveMessage D (eval H (canon P)).2.stored H v.2.1.1 v.2.1.2 n,
          (eval H (chainR33 (pr D) (eval H (canon P)).2.stored H v.2.1.1 v.2.1.2 n).toProgram).2) := by
  intro v
  obtain ⟨⟨tail, ht⟩, hs⟩ := base_split D P H
  obtain ⟨⟨ctail, hct⟩, hcs⟩ := charged_split D P H
  have hQR : firstReads emptyTable (r1base D P H).1 ≤ Q :=
    (TraceAppend.firstReads_le_append emptyTable _ tail).trans (by rw [← ht]; exact hQ)
  have houtR : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (r1base D P H).1 := by
    intro h; apply hout; rw [ht]; exact TraceAppend.hitsBad_of_prefix _ _ _ _ h
  have formatR : RWireCheckedFormat.Format (r1base D P H).2.1.2 := by rw [← hs]; exact format
  have tagR : (r1base D P H).2.1.1.tag = 2 := by rw [← hs]; exact tag
  have hf := hfirst
  rw [chain_first33 D _ _ H _ _ n hn, hcs] at hf
  change firstCell ((LiteralByteProtocol.protocol D).chain H
    (eval H (Frozen2StartChargePrefix.charged D P)).2.1.1
    (eval H (Frozen2StartChargePrefix.charged D P)).2.1.2 n) = some a at hf
  obtain ⟨own, pend, g, hd, hfoll⟩ :=
    Frozen2StartChargeCompletion.decodes D P H Q hQR houtR formatR tagR n a hn hf
  have hread : a ∈ (eval H (Frozen2StartChargePrefix.charged D P)).1.map Prod.fst := by
    rw [Frozen2StartChargePrefix.charged_eval] at hf ⊢
    dsimp only at hf ⊢
    rw [RawCutTranscriptRun.chain_eq] at hf
    have he : frame D H (r1base D P H).2.1.1 (r1base D P H).2.1.2 n = a := by
      unfold frame; rw [hf]; rfl
    rw [← he]
    exact AspisRec40.CleanRun.frame_read_r1 D P H n hn
  have hT : tableBefore emptyTable v.1 a =
      tableBefore emptyTable (eval H (Frozen2StartChargePrefix.charged D P)).1 a := by
    change tableBefore emptyTable (eval H (ChargePrefix.charged D P)).1 a = _
    rw [hct]; exact TraceAppend.tableBefore_append _ _ _ _ hread
  have hTr : traceFrom v.1 a = traceFrom (eval H (Frozen2StartChargePrefix.charged D P)).1 a ++ ctail := by
    change traceFrom (eval H (ChargePrefix.charged D P)).1 a = _
    rw [hct]; exact TraceAppend.traceFrom_append _ _ _ hread
  refine ⟨own, pend, g, ?_, ?_⟩
  · rw [hT]
    unfold AspisRows40.FinalStarts.decFinal
    rw [AspisRows40.Starts.decAspis_of_r1 _ _ _ (by rw [hd]; simp)]
    exact hd
  · rw [hT, hTr, FollowAppend.bfollow_append_of_some g _ ctail own pend _ _ hfoll]
    rw [transcript_first33 D _ _ H _ _ n (by omega),
      chain_first33 D _ _ H _ _ n hn, effectiveMessage_eq, effectiveProof_off33 D _ H _ _ n (by omega)]
    change some (_, _, (eval H ((LiteralByteProtocol.protocol D).chain H _ _ n).toProgram).2) = _
    rw [hcs]
    rfl

theorem decodes40_of_final (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat)
    (hQ : firstReads emptyTable (base D P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (base D P H).1)
    (format : RWireCheckedFormat.Format (base D P H).2.1.2) (tag : (base D P H).2.1.1.tag = 2)
    (hfinal : FinalDecoding.FinalDecodes D (eval H (canon P)).2.stored H
      (eval H (ChargePrefix.charged D P))) :
    Decodes40 D (eval H (canon P)).2.stored H (eval H (ChargePrefix.charged D P)) := by
  intro n a hn hf
  by_cases he : n < 33
  · exact decodes_r1rows D P H Q hQ hout format tag n a he hf
  · exact hfinal n a (by omega) hn hf

theorem decodes40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) (Q : Nat)
    (hQ : firstReads emptyTable (base D P H).1 ≤ Q)
    (hout : ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (base D P H).1)
    (format : RWireCheckedFormat.Format (base D P H).2.1.2) (tag : (base D P H).2.1.1.tag = 2)
    (late : FinalShape.LatePayload (base D P H).2.1.2) :
    Decodes40 D (eval H (canon P)).2.stored H (eval H (ChargePrefix.charged D P)) := by
  intro n a hn hf
  by_cases he : n < 33
  · exact decodes_r1rows D P H Q hQ hout format tag n a he hf
  · exact ChargedFinalDecoding.final_decodes D P Q H hQ hout format tag late n a (by omega) hn hf

attribute [local irreducible] R0C.V3.hitsChain3 GenericNoHit.hitFrom AspisAcceptance.bad
  AspisRows40.Protocol.protocol transcriptR33 effectiveProof LiteralByteProtocol.protocol

/-- Generic adapter on data: no oracle-dependent prover is constructed. -/
theorem hit_implies_chain (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView)
    (reads : ∀ n a, n < 40 → firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a →
      a ∈ v.1.map Prod.fst)
    (hd : Decodes40 D s H v)
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS) v.2.1.1 []
      (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 40).rounds) :
    hitsChain3 AspisRows40.FinalStarts.decFinal (AspisCharge40.classifier40 AspisOneTx.decodePairS)
      emptyTable v.1 := by
  let e : RawCutProverCompiler.RunView := (v.1, ((v.2.1.1, effectiveProof D s H v.2.1.1 v.2.1.2), true))
  rw [transcript_effective] at hit
  rw [AspisRec40.CleanRun.classifier40_eq]
  refine StartChargeHit.hit_implies_chain (AspisRows40.Protocol.protocol D)
    (AspisAcceptance.bad AspisOneTx.decodePairS) AspisRows40.FinalStarts.decFinal H e
    ?_ (AspisRec40.CleanRun.chains_read D) ?_ ?_
  · intro n a hn hf
    exact reads n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn) (by rw [chain_effective]; exact hf)
  · intro n a hn hf
    have h := hd n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn) (by rw [chain_effective]; exact hf)
    rw [transcript_effective, effectiveMessage_eq, chain_effective] at h
    simpa only [e, AspisRows40.Protocol.protocol_msg, LiteralByteProtocol.protocol, FS2.Protocol.chal] using h
  · simpa only [AspisRows40.Protocol.protocol_r] using hit

theorem charged_reads (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (n : Nat) (a : Bytes) (hn : n < 40)
    (hf : firstCell (chainR33 (pr D) (eval H (canon P)).2.stored H
      (eval H (ChargePrefix.charged D P)).2.1.1
      (eval H (ChargePrefix.charged D P)).2.1.2 n) = some a) :
    a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst := by
  rw [ChargePrefix.charged_eval, ChargePrefix.base_eval] at hf ⊢
  dsimp only at hf ⊢
  rw [FinalDecoding.chain_enriched] at hf
  have hr := WordRun.frame_read40 D (canon P) H n hn
  rw [AspisRec40.Frames.frame_eq] at hr
  dsimp only [WordRun.Run40] at hr
  rw [← chain_effective, hf, Option.getD_some] at hr
  exact hr

attribute [local irreducible] ChargePrefix.charged OraclePortStoredAdmissionC4.canon

theorem hit_in_prefix (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (hd : Decodes40 D (eval H (canon P)).2.stored H (eval H (ChargePrefix.charged D P)))
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (eval H (ChargePrefix.charged D P)).2.1.1 []
      (transcriptR33 (pr D) (eval H (canon P)).2.stored H
        (eval H (ChargePrefix.charged D P)).2.1.1 (eval H (ChargePrefix.charged D P)).2.1.2 40).rounds) :
    hitsChain3 AspisRows40.FinalStarts.decFinal (AspisCharge40.classifier40 AspisOneTx.decodePairS)
      emptyTable (eval H (ChargePrefix.charged D P)).1 :=
  hit_implies_chain D _ H _ (charged_reads D P H) hd hit

#print axioms base_split
#print axioms words_base_eq
#print axioms charged_split
#print axioms decodes_r1rows
#print axioms decodes40
#print axioms hit_in_prefix
end AspisR33.CleanRun
end
