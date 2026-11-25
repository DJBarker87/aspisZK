import AspisRRKSC3Pass
import AspisCharge40

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC3
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.TranscriptView
open AspisAcceptance AspisClassifier40 AspisPerStep.RowCharge
open AspisRowDensity.QM31 AspisRowDensity.Sampler
open CanonicalAddressEmbedding AspisRows40.FinalByte AspisRows40
open AspisCharge40
attribute [local instance] Classical.propDecidable

open AspisRows40.FinalByte in
theorem fin_boundDec (choose : RawLiteralDecoderDensity.WordChoice) (n : Nat) (hlo : 33 ≤ n) (a : Bytes) (T : Table Bytes State)
    (own : BS Bytes State (List State)) (pend : List (Bytes × Option State))
    (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput)
    (hd : finOf choose n a T = some (own, pend, g))
    (obs : RawLiteralDecoderDensity.LiteralOutput → ℚ) (B : ℚ)
    (hfixed : ∀ (pub : UnifiedSampler.Public L) (c : Addr L), c.toBytes = a →
      ∀ ctx, Context.parse p pub.pubBytes pub.tag n c (RawBoundedTrace.table L T) = some ctx →
      ∀ ans, ans.length = (Final.missing p (RawBoundedTrace.table L T) ctx).length →
        independentMean
          (UnifiedSampler.samp p hD n (Final.prefixOf p pub (RawBoundedTrace.table L T) ctx ans)
            (.payload ctx.message)).toProgram
          (fun w => obs (RawLiteralDecoderDensity.restore (choose a T)
            (Final.prefixOf p pub (RawBoundedTrace.table L T) ctx ans, .payload ctx.message, w.2)))
          ≤ B) :
    blaw g obs own pend ≤ B := by
  unfold finOf at hd
  cases hs : RawPublicSelectionLift.select L (select n) a T with
  | none => simp [hs] at hd
  | some pub =>
      simp only [hs, Option.bind_some] at hd
      cases hc : CanonicalRawTrace.decode L a with
      | none => simp [hc] at hd
      | some ac =>
          simp only [hc, Option.bind_some] at hd
          have hb : ac.val.toBytes = a := (CanonicalRawTrace.decode_iff L a ac).1 hc
          cases hcomp : Final.component p pub n ac.val (RawBoundedTrace.table L T) with
          | none =>
              have : atCanonical pub n ac T = none := by
                unfold atCanonical
                split
                · rfl
                · rename_i bs bp bg he
                  rw [hcomp] at he
                  cases he
              rw [this] at hd
              cases hd
          | some result =>
              rcases result with ⟨s, ps, g0⟩
              rw [atCanonical_of_component pub n ac T s ps g0 hcomp] at hd
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
              obtain ⟨rfl, rfl, rfl⟩ := hd
              rw [BackgroundLawMap.blaw_map, RawBackgroundCompletion.blaw_eq]
              exact Final.component_bound p hD pub n hlo ac.val (RawBoundedTrace.table L T)
                s ps g0 hcomp _ B (fun ctx hp ans has => hfixed pub ac.val hb ctx hp ans has)

open LiteralDecoderEnrichment CanonicalCutEnrichedTranscript RawLiteralDecoderDensity in
theorem fin_leDec (choose : RawLiteralDecoderDensity.WordChoice) (decodePair : Codec) (n : Nat) (hlo : 33 ≤ n) (hhi : n < 40)
    (a : Bytes) (T : Table Bytes State)
    (own : BS Bytes State (List State)) (pend : List (Bytes × Option State))
    (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput)
    (hd : finOf choose n a T = some (own, pend, g)) :
    blaw g (fun out => indicator (classifier40 decodePair out.1 out.2.1 T out.2.2))
      own pend ≤ finalCap n := by
  apply fin_boundDec choose n hlo a T own pend g hd
  intro pub c _ ctx hp ans _
  -- the prefix and message of row n
  have hlen := AspisRows40.Final.prefixOf_length AspisRows40.FinalByte.p pub
    (RawBoundedTrace.table AspisRows40.FinalByte.L T) n hlo c ctx hp ans
  set P := AspisRows40.Final.prefixOf AspisRows40.FinalByte.p pub
    (RawBoundedTrace.table AspisRows40.FinalByte.L T) ctx ans with hP
  set m : TranscriptView.Message SelectedTranscriptParams.Message := .payload ctx.message with hm
  have hround : P.round = n := hlen
  have hround' : (restorePrefix (choose a T P m) P).round = n := by
    rw [prefix_round]; exact hround
  by_cases h33 : n = 33
  · subst h33
    have hread : ∀ Pm : ErasedPrefix × ErasedMessage, (fun Pm : ErasedPrefix × ErasedMessage => read33 decodePair (restorePrefix (choose a T Pm.1 Pm.2) Pm.1) (message (choose a T Pm.1 Pm.2) Pm.1.round Pm.2)) Pm = read33 decodePair
        (restorePrefix (choose a T Pm.1 Pm.2) Pm.1)
        (message (choose a T Pm.1 Pm.2) Pm.1.round Pm.2) := fun _ => rfl
    have hpt : ∀ ch : LiteralTranscript.Challenge,
        indicator (classifier40 decodePair
          (restore (choose a T) (P, m, ch)).1
          (restore (choose a T) (P, m, ch)).2.1 T
          (restore (choose a T) (P, m, ch)).2.2) =
        indicator (ordEvent (setBad ((fun Pm : ErasedPrefix × ErasedMessage => read33 decodePair (restorePrefix (choose a T Pm.1 Pm.2) Pm.1) (message (choose a T Pm.1 Pm.2) Pm.1.round Pm.2))) S33 (P, m)) ch) := by
      intro ch
      apply indicator_iff
      simp only [restore, classifier40]
      rw [bad_ge33 _ _ _ (by rw [hround'])]
      unfold finalBad ordEvent setBad
      rcases ch with ⟨v, s⟩
      cases v with
      | ordinary x =>
        dsimp only
        rw [finalEvent_iff33 decodePair _ _ _ hround', hread]
        dsimp only
        generalize read33 decodePair (restorePrefix (choose a T P m) P)
          (message (choose a T P m) P.round m) = r
        cases r <;> exact Iff.rfl
      | queries _ => exact Iff.rfl
    simp only [hpt]
    have h := combining_unified_density ((fun Pm : ErasedPrefix × ErasedMessage => read33 decodePair (restorePrefix (choose a T Pm.1 Pm.2) Pm.1) (message (choose a T Pm.1 Pm.2) Pm.1.round Pm.2))) S33 S33_card AspisRows40.FinalByte.p
      AspisRows40.FinalByte.hD 33 P m (by omega)
      (AspisRows40.Final.messageValid_final 33 le_rfl _)
      (AspisRows40.Protocol.final_sigma_rho 33 (by omega))
    simpa [finalCap] using h
  · have h34 : 34 ≤ n := by omega
    have hread : ∀ Pm : ErasedPrefix × ErasedMessage, (fun Pm : ErasedPrefix × ErasedMessage => readR decodePair (restorePrefix (choose a T Pm.1 Pm.2) Pm.1) (message (choose a T Pm.1 Pm.2) Pm.1.round Pm.2)) Pm = readR decodePair
        (restorePrefix (choose a T Pm.1 Pm.2) Pm.1)
        (message (choose a T Pm.1 Pm.2) Pm.1.round Pm.2) := fun _ => rfl
    have hpt : ∀ ch : LiteralTranscript.Challenge,
        indicator (classifier40 decodePair
          (restore (choose a T) (P, m, ch)).1
          (restore (choose a T) (P, m, ch)).2.1 T
          (restore (choose a T) (P, m, ch)).2.2) =
        indicator (ordEvent (setBad ((fun Pm : ErasedPrefix × ErasedMessage => readR decodePair (restorePrefix (choose a T Pm.1 Pm.2) Pm.1) (message (choose a T Pm.1 Pm.2) Pm.1.round Pm.2))) (SR n) (P, m)) ch) := by
      intro ch
      apply indicator_iff
      simp only [restore, classifier40]
      rw [bad_ge33 _ _ _ (by rw [hround']; omega)]
      unfold finalBad ordEvent setBad
      rcases ch with ⟨v, s⟩
      cases v with
      | ordinary x =>
        dsimp only
        rw [finalEvent_iffR decodePair _ _ _ n hround' h34 hhi, hread]
        dsimp only
        generalize readR decodePair (restorePrefix (choose a T P m) P)
          (message (choose a T P m) P.round m) = r
        cases r <;> exact Iff.rfl
      | queries _ => exact Iff.rfl
    simp only [hpt]
    have h := round_unified_density ((fun Pm : ErasedPrefix × ErasedMessage => readR decodePair (restorePrefix (choose a T Pm.1 Pm.2) Pm.1) (message (choose a T Pm.1 Pm.2) Pm.1.round Pm.2))) (SR n) (SR_card n) AspisRows40.FinalByte.p
      AspisRows40.FinalByte.hD n P m (by omega)
      (AspisRows40.Final.messageValid_final n hlo _)
      (AspisRows40.Protocol.final_sigma_rho n (by omega))
    simpa [finalCap, h33] using h

theorem decoder_le_charge40Dec (choose : RawLiteralDecoderDensity.WordChoice)
    (decodePair : Codec) (a : Bytes) (T : Table Bytes State) own pend g
    (hd : decoderOf choose a T = some (own, pend, g)) :
    blaw g (fun out => indicator (classifier40 decodePair out.1 out.2.1 T out.2.2))
      own pend ≤ charge40 a T := by
  unfold charge40
  cases hf : AspisRows40.Starts.finalRow a with
  | some n =>
    obtain ⟨_, _, _, _, _, hlo, hhi⟩ := AspisRows40.Starts.finalRow_sound a n hf
    have hn := AspisRows40.Starts.dec_none_of_finalRow a T n hf
    have hr := (r1_none choose a T).mpr hn
    simp only [decoderOf, hr, hf] at hd
    exact fin_leDec choose decodePair n hlo hhi a T own pend g hd
  | none =>
    unfold decoderOf at hd
    cases hr : RawAdaptiveLiteralDecoder.decode RawFullPublicSelection.select choose a T with
    | none => simp [hr, hf] at hd
    | some r =>
      simp only [hr, Option.some.injEq] at hd
      rw [hd] at hr
      exact adaptive_le_charge decodePair RawFullPublicSelection.select choose a T own pend g hr

#print axioms fin_boundDec
#print axioms fin_leDec
#print axioms decoder_le_charge40Dec
end AspisRR.RoundKSC3
end
