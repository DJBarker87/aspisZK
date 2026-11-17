import AspisCampaignTerminalWeighted

/-! Complete non-row read inventory. The reseed retains the proved universal
cap, already included once in verifierCharge40; no new surcharge is added. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Round7
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisCampaign.Terminal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisPerStep.WeightedFirstRead AspisPerStep.RowCharge AspisPerStep.RowStarts
open BinHonestStartFrames AspisRows40.Starts AspisHonestBudgetBase CanonicalAddressEmbedding
attribute [local instance] Classical.propDecidable

theorem singleton_weight_le (a : Bytes) (answer : State) (T : Table Bytes State)
    (cap : ℚ) (hcap : 0 ≤ cap) (hc : campaignCharge a T ≤ cap) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal campaignCharge T [(a,answer)] ≤ cap := by
  simp only [decoderFirstWeight, add_zero]
  split_ifs
  · exact hc
  · exact hcap

theorem initialization_cap (pubBytes : Bytes) (hL : 75+pubBytes.length ≤ L)
    (c1 answer : State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal campaignCharge T
      [((PublicInitFrame.addr pubBytes hL c1).toBytes,answer)] ≤ classCap 0 :=
  singleton_weight_le _ _ _ _ (classCap_nonneg 0)
    ((campaignCharge_le _ _).trans (AspisRowStarts40.charge40_init _ _ _ _))

theorem row_zero_absorb_cap (s answer : State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal campaignCharge T
      [((PublicInitFrame.row0 p (by norm_num [p, SelectedTranscriptParams.params,
        SelectedTranscriptParams.D]) s).toBytes,answer)] = 0 := by
  simp only [decoderFirstWeight, AspisRows40.FinalStarts.decFinal, aspis_row_zero,
    ne_eq, not_true_eq_false, and_false, if_false, add_zero]

theorem squeeze_cap (s answer : State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal campaignCharge T
      [((squeezeA p s).toBytes,answer)] = 0 := by
  simp only [decoderFirstWeight, AspisRows40.FinalStarts.decFinal, aspis_squeeze,
    ne_eq, not_true_eq_false, and_false, if_false, add_zero]

theorem advance_cap (s answer : State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal campaignCharge T
      [((advanceA p s).toBytes,answer)] = 0 := by
  simp only [decoderFirstWeight, AspisRows40.FinalStarts.decFinal, aspis_advance,
    ne_eq, not_true_eq_false, and_false, if_false, add_zero]

/-- Each of the eight query-scan blocks uses the same zero-charge squeeze and
advance class; this includes continuation blocks, regardless of answers. -/
theorem query_scan_cap {C : Type} (H : Addr L → State)
    (out : List State → List State → C) (n : Nat) (s : State)
    (bs xs : List State) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal campaignCharge T
      (raw (eval H (QuerySampler.chain p out n s bs xs).toProgram).1) ≤ 0 := by
  have hw := decoderFirstWeight_le_count_mul AspisRows40.FinalStarts.decFinal
    campaignCharge capMax (fun a T => (campaignCharge_le a T).trans
      (AspisRowStarts40.charge40_le_capMax a T)) T
    (raw (eval H (QuerySampler.chain p out n s bs xs).toProgram).1)
  have hz := query_tail_zero AspisRows40.FinalByte.fin H out n s bs xs T
  change DecodedFirstReadUnionBound.decoderFirstReads AspisRows40.FinalStarts.decFinal T _ = 0 at hz
  rw [hz, Nat.cast_zero, zero_mul] at hw
  exact hw

/-- The row-26 reseed address is covered without a freshness or successful
parse premise. The universal cap is intentional; it is not a zero-read class. -/
theorem reseed_cap (pub : UnifiedSampler.Public L) (s answer : State)
    (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal campaignCharge T
      [((OpeningReseedFrame.addr (L:=L) pub.tag (by have := pub.initFits; omega) s).toBytes,answer)] ≤ capMax := by
  exact singleton_weight_le _ _ _ _ capMax_nonneg
    ((campaignCharge_le _ _).trans (AspisRowStarts40.charge40_le_capMax _ _))

/-- The row schedule combines those non-row caps and each absorb's own row cap. -/
theorem row_caps (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : RawCutProverCompiler.Proof)
    (n : Nat) (hn : n < 40) (T : Table Bytes State) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal campaignCharge T
      (eval H (AspisR33.chainR33 (AspisR33.pr D) stored H pub pf n).toProgram).1 ≤
      AspisRowStarts40.rowCharge40 n :=
  (weight_mono _ _ _ campaignCharge_le _ _).trans
    (AspisR33.RowStarts40.row_weight40 D stored H pub pf n hn T)

#print axioms initialization_cap
#print axioms row_zero_absorb_cap
#print axioms squeeze_cap
#print axioms advance_cap
#print axioms query_scan_cap
#print axioms reseed_cap
#print axioms row_caps
end AspisCampaign.Round7
end
