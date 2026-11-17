import AspisCampaignTerminalCharge
import AspisCampaignTerminalNumeric

/-! Unconditional terminal completion charge, including rejected executions. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Terminal
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.R572SequentialWordMass
open AspisPerStep.RowCharge CanonicalAddressEmbedding
open LiteralDecoderEnrichment CanonicalCutEnrichedTranscript RawLiteralDecoderDensity
attribute [local instance] Classical.propDecidable

theorem rowAtomCap_nonneg (i : Nat) : 0 ≤ rowAtomCap i := by
  unfold rowAtomCap
  split_ifs <;> nlinarith [circleCeiling_nonneg]

theorem pmean_mono (pend : List (Bytes × Option State)) (f h : List State → ℚ)
    (hf : ∀ ans, f ans ≤ h ans) : pmean f pend ≤ pmean h pend := by
  induction pend generalizing f h with
  | nil => exact hf []
  | cons cell rest ih =>
    rcases cell with ⟨a,v⟩
    cases v with
    | none => exact mean_mono (fun v => ih _ _ (fun ans => hf (v::ans)))
    | some v => exact ih _ _ (fun ans => hf (v::ans))

theorem blaw_mono {C : Type} (g : List State → List State → C) (f h : C → ℚ)
    (own : BS Bytes State (List State)) (pend : List (Bytes × Option State))
    (hf : ∀ c, f c ≤ h c) : blaw g f own pend ≤ blaw g h own pend := by
  induction own generalizing pend with
  | done x => exact pmean_mono pend _ _ (fun ans => hf (g x ans))
  | ask a next ih => exact mean_mono (fun v => ih v pend)
  | spawn a next ih => exact ih _

theorem literal_terminal_row_le (row : Nat) (pub : LiteralTranscript.Public)
    (a : Bytes) (T : Table Bytes State) own pend g
    (ha : TerminalAddress a)
    (hd : RawLiteralDecoderDensity.decode LiteralTableWordChoiceBin.choose pub a T = some (own,pend,g)) :
    blaw g (fun out => indicator (out.1.round = row ∧ AspisCharge40.classifier40 AspisOneTx.decodePairS
      out.1 out.2.1 T out.2.2)) own pend ≤ rowAtomCap row := by
  unfold RawLiteralDecoderDensity.decode at hd
  cases hc : RawUnifiedDecoder.decode SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) pub a T with
  | none => simp [hc] at hd
  | some result =>
    rcases result with ⟨bs,bp,bg⟩
    simp only [hc, Option.map_some] at hd
    have hb : blaw bg (fun out => indicator ((restore (LiteralTableWordChoiceBin.choose a T) out).1.round = row ∧
        AspisCharge40.classifier40 AspisOneTx.decodePairS
        (restore (LiteralTableWordChoiceBin.choose a T) out).1
        (restore (LiteralTableWordChoiceBin.choose a T) out).2.1 T
        (restore (LiteralTableWordChoiceBin.choose a T) out).2.2)) bs bp ≤
        rowAtomCap row := by
      apply raw_decoded_bound_terminal SelectedTranscriptParams.params rfl
        (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) pub a T bs bp bg ha hc
      intro i P m hi hr hcl hm
      obtain ⟨b,rfl,hl⟩ := hm
      have hri : P.round = i := hr
      subst i
      let w := LiteralTableWordChoiceBin.choose a T P (.payload b)
      have hh := restored_row_bound w P b hl
      by_cases hrow : P.round = row
      · have hlen : P.rounds.length = row := hrow
        simpa only [restore, AspisCharge40.classifier40, prefix_round, hrow, true_and, w, hlen] using hh
      · simp only [restore, prefix_round, hrow, false_and, indicator_false, independentMean_const]
        unfold rowAtomCap
        split_ifs <;> nlinarith [circleCeiling_nonneg]
    cases hd
    rw [BackgroundLawMap.blaw_map]
    exact hb

theorem adaptive_terminal_row_le (row : Nat) (a : Bytes) (T : Table Bytes State) own pend g
    (ha : TerminalAddress a)
    (hd : RecordedBinaryExperimentBin.dec a T = some (own,pend,g)) :
    blaw g (fun out => indicator (out.1.round = row ∧ AspisCharge40.classifier40 AspisOneTx.decodePairS
      out.1 out.2.1 T out.2.2)) own pend ≤ rowAtomCap row := by
  unfold RecordedBinaryExperimentBin.dec RawAdaptiveLiteralDecoder.decode at hd
  cases hs : RawFullPublicSelection.select a T with
  | none => simp [hs] at hd
  | some pub =>
    simp only [hs, Option.bind_some] at hd
    exact literal_terminal_row_le row pub a T own pend g ha hd

/-- This is a bound on decFinal's own/pending background law at the actual
pre-read table. The table and every oracle answer remain unrestricted. -/
theorem decFinal_terminal_row_le (row : Nat) (a : Bytes) (T : Table Bytes State) own pend g
    (ha : TerminalAddress a)
    (hd : AspisRows40.FinalStarts.decFinal a T = some (own,pend,g)) :
    blaw g (fun out => indicator (out.1.round = row ∧ AspisCharge40.classifier40 AspisOneTx.decodePairS
      out.1 out.2.1 T out.2.2)) own pend ≤ rowAtomCap row := by
  cases hf : AspisRows40.Starts.finalRow a with
  | some n =>
    obtain ⟨_,_,_,_,_,hlo,_⟩ := AspisRows40.Starts.finalRow_sound a n hf
    unfold AspisRows40.FinalStarts.decFinal at hd
    rw [AspisRows40.Starts.decAspis_final AspisRows40.FinalByte.fin a T n hf] at hd
    have hm := blaw_mono g
      (fun out => indicator (out.1.round = row ∧ AspisCharge40.classifier40 AspisOneTx.decodePairS out.1 out.2.1 T out.2.2))
      (fun out => indicator (AspisCharge40.classifier40 AspisOneTx.decodePairS out.1 out.2.1 T out.2.2))
      own pend (fun _ => indicator_mono And.right)
    exact (hm.trans (final_terminal_zero n hlo a T own pend g ha hd)).trans (rowAtomCap_nonneg row)
  | none =>
    unfold AspisRows40.FinalStarts.decFinal AspisRows40.Starts.decAspis at hd
    cases hr : RecordedBinaryExperimentBin.dec a T with
    | none => simp [hr, hf] at hd
    | some r =>
      rw [hr] at hd
      simp only at hd
      rw [hd] at hr
      exact adaptive_terminal_row_le row a T own pend g ha hr


#check @decFinal_terminal_row_le
#print axioms literal_terminal_row_le
#print axioms adaptive_terminal_row_le
#print axioms decFinal_terminal_row_le
end AspisCampaign.Terminal
end
