import AspisCampaignTerminalCompletion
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

def terminalClassCap (n : Nat) : ℚ :=
  if cls n = 1 ∨ cls n = 26 then circleCeiling
  else if cls n = 32 then 21*circleCeiling else 0

theorem row_le_terminalClass (i n : Nat) (hi : i < 33) (hc : cls i = cls n) :
    rowAtomCap i ≤ terminalClassCap n := by
  unfold rowAtomCap terminalClassCap
  by_cases h25 : i = 25
  · have hh : cls n = 1 := by rw [← hc]; exact cls_sem i (by omega) (by omega)
    simp [h25, hh]
  · by_cases h26 : i = 26
    · have hh : cls n = 26 := by rw [← hc]; simp [cls, h26]
      simp [h26, hh]
    · by_cases h32 : i = 32
      · have hh : cls n = 32 := by rw [← hc]; simp [cls, h32]
        simp [h32, hh]
      · simp only [h25, h26, h32, or_self, ite_false]
        split_ifs <;> nlinarith [circleCeiling_nonneg]

theorem terminalClass_le (n : Nat) : terminalClassCap n ≤ terminalEnvelope := by
  unfold terminalClassCap terminalEnvelope
  split_ifs <;> nlinarith [circleCeiling_nonneg]

theorem literal_terminal_le (pub : LiteralTranscript.Public)
    (a : Bytes) (T : Table Bytes State) own pend g
    (ha : TerminalAddress a)
    (hd : RawLiteralDecoderDensity.decode LiteralTableWordChoiceBin.choose pub a T = some (own,pend,g)) :
    blaw g (fun out => indicator (AspisCharge40.classifier40 AspisOneTx.decodePairS
      out.1 out.2.1 T out.2.2)) own pend ≤ terminalClassCap (rawRow pub a) := by
  unfold RawLiteralDecoderDensity.decode at hd
  cases hc : RawUnifiedDecoder.decode SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) pub a T with
  | none => simp [hc] at hd
  | some result =>
    rcases result with ⟨bs,bp,bg⟩
    simp only [hc, Option.map_some] at hd
    have hb : blaw bg (fun out => indicator (AspisCharge40.classifier40 AspisOneTx.decodePairS
        (restore (LiteralTableWordChoiceBin.choose a T) out).1
        (restore (LiteralTableWordChoiceBin.choose a T) out).2.1 T
        (restore (LiteralTableWordChoiceBin.choose a T) out).2.2)) bs bp ≤
        terminalClassCap (rawRow pub a) := by
      apply raw_decoded_bound_terminal SelectedTranscriptParams.params rfl
        (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) pub a T bs bp bg ha hc
      intro i P m hi hr hcl hm
      obtain ⟨b,rfl,hl⟩ := hm
      have hh := restored_row_bound (LiteralTableWordChoiceBin.choose a T P (.payload b)) P b hl
      have hround : P.round = i := hr
      simpa only [restore, AspisCharge40.classifier40, hround] using
        hh.trans (by rw [hround]; exact row_le_terminalClass i (rawRow pub a) hi hcl)
    cases hd
    rw [BackgroundLawMap.blaw_map]
    exact hb

theorem adaptive_terminal_le (a : Bytes) (T : Table Bytes State) own pend g
    (ha : TerminalAddress a)
    (hd : RecordedBinaryExperimentBin.dec a T = some (own,pend,g)) :
    blaw g (fun out => indicator (AspisCharge40.classifier40 AspisOneTx.decodePairS
      out.1 out.2.1 T out.2.2)) own pend ≤ terminalEnvelope := by
  unfold RecordedBinaryExperimentBin.dec RawAdaptiveLiteralDecoder.decode at hd
  cases hs : RawFullPublicSelection.select a T with
  | none => simp [hs] at hd
  | some pub =>
    simp only [hs, Option.bind_some] at hd
    exact (literal_terminal_le pub a T own pend g ha hd).trans (terminalClass_le _)

theorem final_terminal_zero (n : Nat) (hlo : 33 ≤ n)
    (a : Bytes) (T : Table Bytes State) own pend g
    (ha : TerminalAddress a)
    (hd : AspisRows40.FinalByte.fin n a T = some (own,pend,g)) :
    blaw g (fun out => indicator (AspisCharge40.classifier40 AspisOneTx.decodePairS
      out.1 out.2.1 T out.2.2)) own pend ≤ 0 := by
  apply AspisRows40.FinalByte.fin_bound n hlo a T own pend g hd
  intro pub c he ctx hp ans hans
  have hca : TerminalAddress c.toBytes := he ▸ ha
  obtain ⟨⟨d,hd,hm⟩,_⟩ := AspisRows40.Context.parse_sound _ _ _ _ _ _ _ hp
  have hmsg : MerklePayloadLength ctx.message.val.length := by
    change MerklePayloadLength (SelectedTranscriptParams.params.enc ctx.message).length
    rw [hm]
    exact terminal_payload c hca _ _ d hd
  let P := AspisRows40.Final.prefixOf AspisRows40.FinalByte.p pub
    (RawBoundedTrace.table AspisRows40.FinalByte.L T) ctx ans
  have hr : P.round = n := AspisRows40.Final.prefixOf_length
    AspisRows40.FinalByte.p pub _ n hlo c ctx hp ans
  have hn (ch : LiteralTranscript.Challenge) :
      ¬ AspisAcceptance.bad AspisOneTx.decodePairS
        (restorePrefix (LiteralTableWordChoiceBin.choose a T P (.payload ctx.message)) P)
        (message (LiteralTableWordChoiceBin.choose a T P (.payload ctx.message)) P.round (.payload ctx.message)) ch := by
    intro hb
    have hs := classifier_support _ _ (restored_message _ _ _ hmsg) ch hb
    rw [prefix_round, hr] at hs
    omega
  dsimp only [P] at hn
  simp only [restore, AspisCharge40.classifier40, hn, indicator_false, independentMean_const]
  rfl

/-- This is a bound on decFinal's own/pending background law at the actual
pre-read table. The table and every oracle answer remain unrestricted. -/
theorem decFinal_terminal_le (a : Bytes) (T : Table Bytes State) own pend g
    (ha : TerminalAddress a)
    (hd : AspisRows40.FinalStarts.decFinal a T = some (own,pend,g)) :
    blaw g (fun out => indicator (AspisCharge40.classifier40 AspisOneTx.decodePairS
      out.1 out.2.1 T out.2.2)) own pend ≤ terminalEnvelope := by
  cases hf : AspisRows40.Starts.finalRow a with
  | some n =>
    obtain ⟨_,_,_,_,_,hlo,_⟩ := AspisRows40.Starts.finalRow_sound a n hf
    unfold AspisRows40.FinalStarts.decFinal at hd
    rw [AspisRows40.Starts.decAspis_final AspisRows40.FinalByte.fin a T n hf] at hd
    exact (final_terminal_zero n hlo a T own pend g ha hd).trans terminalEnvelope_nonneg
  | none =>
    unfold AspisRows40.FinalStarts.decFinal AspisRows40.Starts.decAspis at hd
    cases hr : RecordedBinaryExperimentBin.dec a T with
    | none => simp [hr, hf] at hd
    | some r =>
      rw [hr] at hd
      simp only at hd
      rw [hd] at hr
      exact adaptive_terminal_le a T own pend g ha hr

/-- Use the terminal cap only at the proved terminal geometry; retain every
other read's existing class cap. -/
def campaignCharge (a : Bytes) (T : Table Bytes State) : ℚ :=
  if TerminalAddress a then min (AspisCharge40.charge40 a T) terminalEnvelope
  else AspisCharge40.charge40 a T

theorem campaignCharge_le (a : Bytes) (T : Table Bytes State) :
    campaignCharge a T ≤ AspisCharge40.charge40 a T := by
  unfold campaignCharge
  split_ifs
  · exact min_le_left _ _
  · rfl

theorem campaignCharge_nonneg (a : Bytes) (T : Table Bytes State) : 0 ≤ campaignCharge a T := by
  unfold campaignCharge
  split_ifs
  · exact le_min (AspisRowStarts40.charge40_nonneg a T) terminalEnvelope_nonneg
  · exact AspisRowStarts40.charge40_nonneg a T

theorem campaignCharge_terminal (a : Bytes) (T : Table Bytes State) (ha : TerminalAddress a) :
    campaignCharge a T ≤ terminalEnvelope := by
  rw [campaignCharge, if_pos ha]
  exact min_le_right _ _

theorem decFinal_le_campaignCharge (a : Bytes) (T : Table Bytes State) own pend g
    (hd : AspisRows40.FinalStarts.decFinal a T = some (own,pend,g)) :
    blaw g (fun out => indicator (AspisCharge40.classifier40 AspisOneTx.decodePairS
      out.1 out.2.1 T out.2.2)) own pend ≤ campaignCharge a T := by
  have old := AspisCharge40.decFinal_le_charge40 AspisOneTx.decodePairS a T own pend g hd
  unfold campaignCharge
  split_ifs with ha
  · exact le_min old (decFinal_terminal_le a T own pend g ha hd)
  · exact old

#print axioms literal_terminal_le
#print axioms adaptive_terminal_le
#print axioms final_terminal_zero
#print axioms decFinal_terminal_le
#print axioms decFinal_le_campaignCharge
end AspisCampaign.Terminal
end
