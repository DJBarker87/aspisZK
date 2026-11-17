import AspisCampaignTerminalTransport
import AspisCharge40
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Terminal
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisPerStep.RowCharge CanonicalAddressEmbedding AspisR1.TranscriptView
attribute [local instance] Classical.propDecidable
theorem component_bound_terminal (p : Params SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L) (hparams : p = SelectedTranscriptParams.params) (hD : 5 ≤ p.D)
    (pub : UnifiedSampler.Public SelectedTranscriptParams.L) (n : Nat) (hn : n < 33)
    (a : Addr SelectedTranscriptParams.L) (T : Table (Addr SelectedTranscriptParams.L) State)
    (own : BS (Addr SelectedTranscriptParams.L) State (List State))
    (pend : List (Addr SelectedTranscriptParams.L × Option State))
    (g : List State → List State → JointTranscriptView.Output SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L)
    (ha : TerminalAddress a.toBytes)
    (hcomponent : UnifiedDecoder.component p hD pub n a T = some (own, pend, g))
    (obs : JointTranscriptView.Output SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L → ℚ) (B : ℚ)
    (hfixed : ∀ (i : Nat) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L) (m : Message SelectedTranscriptParams.Message),
      i < 33 → P.rounds.length = i → cls i = cls n →
      (∃ b, m = .payload b ∧ MerklePayloadLength b.val.length) →
        independentMean (UnifiedSampler.samp p hD i P m).toProgram
          (fun w => obs (P, m, w.2)) ≤ B) :
    blaw g obs own pend ≤ B := by
  by_cases h0 : n = 0
  · subst n
    rw [UnifiedDecoder.component_initial] at hcomponent
    have hn := terminal_init_none a ha pub.pubBytes
    subst p
    unfold DecoderStateList.lift UnifiedInitialDecoder.decode InitialDecoder.decode at hcomponent
    rw [hn] at hcomponent
    simp at hcomponent
  · by_cases hsem : n < 26
    · have hnlo : 0 < n := by omega
      rw [UnifiedDecoder.component_semantic p hD pub n hnlo hsem] at hcomponent
      obtain ⟨own₀, pend₀, g₀, hdecode, heq⟩ :=
        DecoderStateList.lift_sound (UnifiedSemanticDecoder.decode p pub) a T
          own pend g hcomponent
      have hfixed_sem : ∀ ctx,
          UnifiedSemanticContext.parse p pub.pubBytes a T = some ctx →
          0 < ctx.records.length → ctx.records.length < 26 →
          ∀ ans, ans.length = (PrefixAnswers.missing p T ctx.records).length →
            independentMean
              (UnifiedSampler.samp p hD ctx.records.length
                (UnifiedSemanticLaw.mkPrefix p pub T ctx ans) (.payload ctx.message)).toProgram
              (fun w => obs
                (UnifiedSemanticLaw.mkPrefix p pub T ctx ans, .payload ctx.message, w.2)) ≤ B := by
        intro ctx hparse hlo hhi ans has
        have hround :
            (UnifiedSemanticLaw.mkPrefix p pub T ctx ans).rounds.length = ctx.records.length := by
          simp [UnifiedSemanticLaw.mkPrefix, TranscriptView.ordinary_length,
            PrefixRecordLength.fromAnswers_length]
        exact hfixed ctx.records.length
          (UnifiedSemanticLaw.mkPrefix p pub T ctx ans) (.payload ctx.message)
          (by omega) hround ((cls_sem _ hlo hhi).trans (cls_sem n hnlo hsem).symm)
          ⟨ctx.message, rfl, semantic_message pub.pubBytes a T ctx ha (hparams ▸ hparse)⟩
      have hbound := UnifiedSemanticLaw.decoded_bound p hD pub a T own₀ pend₀ g₀
        hdecode obs B hfixed_sem
      cases heq
      rw [DecoderStateList.lifted_law]
      exact hbound
    · by_cases h26 : n = 26
      · subst n
        rw [UnifiedDecoder.component_reseed] at hcomponent
        obtain ⟨own₀, pend₀, g₀, hdecode, heq⟩ :=
          DecoderStateList.lift_sound (UnifiedReseedDecoder.decode p pub) a T
            own pend g hcomponent
        have hfixed_reseed : ∀ ctx,
            UnifiedSemanticContext.parse p pub.pubBytes a T = some ctx →
            ctx.records.length = 26 →
            ∀ ans, ans.length = (PrefixAnswers.missing p T ctx.records).length →
              independentMean
                (UnifiedSampler.samp p hD 26
                  (UnifiedSemanticLaw.mkPrefix p pub T ctx ans) (.payload ctx.message)).toProgram
                (fun w => obs
                  (UnifiedSemanticLaw.mkPrefix p pub T ctx ans, .payload ctx.message, w.2)) ≤ B := by
          intro ctx hparse hlen ans has
          have hround :
              (UnifiedSemanticLaw.mkPrefix p pub T ctx ans).rounds.length = ctx.records.length := by
            simp [UnifiedSemanticLaw.mkPrefix, TranscriptView.ordinary_length,
              PrefixRecordLength.fromAnswers_length]
          exact hfixed 26 (UnifiedSemanticLaw.mkPrefix p pub T ctx ans)
            (.payload ctx.message) (by decide) (by omega) rfl
            ⟨ctx.message, rfl, semantic_message pub.pubBytes a T ctx ha (hparams ▸ hparse)⟩
        have hbound := UnifiedReseedLaw.decoded_bound p hD pub a T own₀ pend₀ g₀
          hdecode obs B hfixed_reseed
        cases heq
        rw [DecoderStateList.lifted_law]
        exact hbound
      · by_cases h31 : n = 31
        · subst n
          rw [UnifiedDecoder.component_query] at hcomponent
          exact UnifiedQueryLaw.decoded_bound p hD pub a T own pend g hcomponent obs B
            (by
              intro ctx hparse hlen ans has
              have hround :
                  (UnifiedSemanticLaw.mkPrefix p pub T ctx ans).rounds.length = 31 := by
                simp [UnifiedSemanticLaw.mkPrefix, TranscriptView.ordinary_length,
                  PrefixRecordLength.fromAnswers_length, hlen]
              exact hfixed 31 (UnifiedSemanticLaw.mkPrefix p pub T ctx ans)
                (.payload ctx.message) (by decide) hround rfl
                ⟨ctx.message, rfl, semantic_message pub.pubBytes a T ctx ha (hparams ▸ hparse)⟩)
        · by_cases hrho : n = 32
          · subst n
            rw [UnifiedDecoder.component_rho] at hcomponent
            obtain ⟨own₀, pend₀, g₀, hdecode, heq⟩ :=
              DecoderStateList.lift_sound (JointUnifiedDecoder.decode p pub 27 4) a T
                own pend g hcomponent
            have hfixed_rho : ∀ ctx,
                JointContext.parse p pub.pubBytes pub.tag 27 4 a T = some ctx →
                ctx.records.length = 31 →
                ∀ ans, ans.length =
                    (JointPrefixAnswers.missing p T ctx.records ctx.endpoint).length →
                  independentMean
                    (UnifiedSampler.samp p hD 32
                      (JointTranscriptView.mkPrefix pub ctx.c1 ctx.queryMessage
                        (JointPrefixAnswers.fromAnswers p T ctx.records ctx.endpoint ans))
                      (.payload ctx.nextMessage)).toProgram
                    (fun w => obs
                      (JointTranscriptView.mkPrefix pub ctx.c1 ctx.queryMessage
                        (JointPrefixAnswers.fromAnswers p T ctx.records ctx.endpoint ans),
                        .payload ctx.nextMessage, w.2)) ≤ B := by
              intro ctx hparse hlen ans has
              have hround := JointTranscriptView.parsed_prefix_length p pub 27 4 a T
                ctx hparse hlen ans
              exact hfixed 32
                (JointTranscriptView.mkPrefix pub ctx.c1 ctx.queryMessage
                  (JointPrefixAnswers.fromAnswers p T ctx.records ctx.endpoint ans))
                (.payload ctx.nextMessage) (by decide) hround rfl
                ⟨ctx.nextMessage, rfl, joint_message pub.pubBytes pub.tag a T ctx ha (hparams ▸ hparse)⟩
            have hbound := JointUnifiedBound.decoded_bound p hD pub 27 4 a T
              own₀ pend₀ g₀ hdecode obs B hfixed_rho
            cases heq
            rw [DecoderStateList.lifted_law]
            exact hbound
          · have hopening_lo : 27 ≤ n := by omega
            have hopening_hi : n < 31 := by omega
            rw [UnifiedDecoder.component_opening p hD pub n hopening_lo hopening_hi]
              at hcomponent
            obtain ⟨own₀, pend₀, g₀, hdecode, heq⟩ :=
              DecoderStateList.lift_sound (UnifiedOpeningDecoder.decode p pub) a T
                own pend g hcomponent
            have hfixed_opening : ∀ ctx,
                UnifiedOpeningDecoder.parse p pub a T = some ctx →
                27 ≤ ctx.records.length → ctx.records.length < 31 →
                ∀ ans, ans.length = (PrefixAnswers.missing p T ctx.records).length →
                  independentMean
                    (UnifiedSampler.samp p hD ctx.records.length
                      (UnifiedSemanticLaw.mkPrefix p pub T ctx ans) (.payload ctx.message)).toProgram
                    (fun w => obs
                      (UnifiedSemanticLaw.mkPrefix p pub T ctx ans, .payload ctx.message, w.2)) ≤ B := by
              intro ctx hparse hlo hhi ans has
              have hround :
                  (UnifiedSemanticLaw.mkPrefix p pub T ctx ans).rounds.length = ctx.records.length := by
                simp [UnifiedSemanticLaw.mkPrefix, TranscriptView.ordinary_length,
                  PrefixRecordLength.fromAnswers_length]
              exact hfixed ctx.records.length
                (UnifiedSemanticLaw.mkPrefix p pub T ctx ans) (.payload ctx.message)
                (by omega) hround
                ((cls_open _ hlo hhi).trans (cls_open n hopening_lo hopening_hi).symm)
                ⟨ctx.message, rfl, opening_message pub a T ctx ha (hparams ▸ hparse)⟩
            have hbound := UnifiedOpeningLaw.decoded_bound p hD pub a T own₀ pend₀ g₀
              hdecode obs B hfixed_opening
            cases heq
            rw [DecoderStateList.lifted_law]
            exact hbound

/-- Unified decoder, class-restricted (refines `UnifiedDecoderBound.decoded_bound`). -/
theorem decoded_bound_terminal (p : Params SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L) (hparams : p = SelectedTranscriptParams.params) (hD : 5 ≤ p.D)
    (pub : UnifiedSampler.Public SelectedTranscriptParams.L) (a : Addr SelectedTranscriptParams.L) (T : Table (Addr SelectedTranscriptParams.L) State)
    (own : BS (Addr SelectedTranscriptParams.L) State (List State))
    (pend : List (Addr SelectedTranscriptParams.L × Option State))
    (g : List State → List State → JointTranscriptView.Output SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L)
    (ha : TerminalAddress a.toBytes)
    (hd : UnifiedDecoder.decode p hD pub a T = some (own, pend, g))
    (obs : JointTranscriptView.Output SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L → ℚ) (B : ℚ)
    (hfixed : ∀ (i : Nat) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L) (m : Message SelectedTranscriptParams.Message),
      i < 33 → P.rounds.length = i → cls i = cls (rowOf pub a) →
      (∃ b, m = .payload b ∧ MerklePayloadLength b.val.length) →
        independentMean (UnifiedSampler.samp p hD i P m).toProgram
          (fun w => obs (P, m, w.2)) ≤ B) :
    blaw g obs own pend ≤ B := by
  obtain ⟨hn, hcomponent⟩ := decode_component p hD pub a T own pend g hd
  exact component_bound_terminal p hparams hD pub (rowOf pub a) hn a T own pend g ha hcomponent obs B hfixed

/-- Raw decoder, class-restricted (refines `RawUnifiedDecoder.decoded_bound`). -/
theorem raw_decoded_bound_terminal (p : Params SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L) (hparams : p = SelectedTranscriptParams.params) (hD : 5 ≤ p.D)
    (pub : UnifiedSampler.Public SelectedTranscriptParams.L) (a : Bytes) (T : Table Bytes State)
    (s : BS Bytes State (List State)) (ps : List (Bytes × Option State))
    (g : List State → List State → JointTranscriptView.Output SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L)
    (haT : TerminalAddress a)
    (hd : RawUnifiedDecoder.decode p hD pub a T = some (s, ps, g))
    (obs : JointTranscriptView.Output SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L → ℚ) (B : ℚ)
    (hfixed : ∀ (i : Nat) (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message LiteralTranscript.E SelectedTranscriptParams.L) (m : Message SelectedTranscriptParams.Message),
      i < 33 → P.rounds.length = i → cls i = cls (rawRow pub a) →
      (∃ b, m = .payload b ∧ MerklePayloadLength b.val.length) →
        independentMean (UnifiedSampler.samp p hD i P m).toProgram
          (fun w => obs (P, m, w.2)) ≤ B) : blaw g obs s ps ≤ B := by
  unfold RawUnifiedDecoder.decode at hd
  cases ha : CanonicalRawTrace.decode SelectedTranscriptParams.L a with
  | none => simp [ha] at hd
  | some ac =>
      simp only [ha, Option.bind_some] at hd
      have hrow : rawRow pub a = rowOf pub ac.val := by simp [rawRow, ha]
      cases hc : UnifiedDecoder.decode p hD pub ac.val (RawBoundedTrace.table SelectedTranscriptParams.L T) with
      | none => rw [RawUnifiedDecoder.atCanonical_none p hD pub ac T hc] at hd; cases hd
      | some result =>
          rcases result with ⟨bs, bp, bg⟩
          rw [RawUnifiedDecoder.atCanonical_of_decode p hD pub ac T bs bp bg hc] at hd
          have hb := decoded_bound_terminal p hparams hD pub ac.val
            (RawBoundedTrace.table SelectedTranscriptParams.L T) bs bp bg (by change TerminalAddress (toBytes ac); rw [(CanonicalRawTrace.decode_iff _ _ _).1 ha]; exact haT) hc obs B
            (fun i P m hi hr hcl hm => hfixed i P m hi hr (hcl.trans (by rw [hrow])) hm)
          cases hd
          rw [RawBackgroundCompletion.blaw_eq]
          exact hb


#print axioms component_bound_terminal
#print axioms decoded_bound_terminal
#print axioms raw_decoded_bound_terminal
end AspisCampaign.Terminal
end
