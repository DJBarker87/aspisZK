import AspisRRKSC2Split
import AspisRRKSC3Count
import AspisRRKSC3Route
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC3
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40
open AspisRR.RoundKSC2 AspisRR.RoundKSW4
open AspisR33 AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS7 AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

/-- Only ask constructors pay capMax. Honest-origin reads remain in routeMass. -/
theorem nodeC_hit_mass_splitDec (choose : RawLiteralDecoderDensity.WordChoice) (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Z : Nat)
    (askBudget : ∀ H : Bytes → State,
      segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    lazyMean (camp D (decision separatedNode) (eraseAdv A) k [] []) emptyTable
      (fun v => indicator (classifierEventDec (decoderOf choose) v.1)) ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMassDec (decoderOf choose) D A k := by
  rw [routeMass_eqDec _ (decoder_domain choose)]
  let q := bind (campOrigins D A k [] [])
    (fun _ => (Program.done ((),true) : Program Bytes State (Unit × Bool)))
  have key := weighted_first_read_bound_expect (decoderOf choose)
    (classifier40 AspisOneTx.decodePairS) charge40 q emptyTable
    (decoder_le_charge40Dec choose AspisOneTx.decodePairS)
  have hits : lazyMean (camp D (decision separatedNode) (eraseAdv A) k [] []) emptyTable
      (fun v => indicator (classifierEventDec (decoderOf choose) v.1)) =
      lazyMean q emptyTable (fun v => indicator (classifierEventDec (decoderOf choose) v.1)) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    dsimp [q]
    simp only [eval_bind,eval,List.append_nil]
    have he := congrArg Prod.fst (campOrigins_projection D A H k [] [])
    rw [he]
  have weight : lazyMean q emptyTable
      (fun v => decoderFirstWeight (decoderOf choose) charge40 emptyTable v.1) =
      lazyMean (campOrigins D A k [] []) emptyTable
        (fun v => decoderFirstWeight (decoderOf choose) charge40 emptyTable v.1) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    simp only [q,eval_bind,eval,List.append_nil]
  rw [hits]
  refine key.trans ?_
  rw [weight]
  have bound : lazyMean (campOrigins D A k [] []) emptyTable
      (fun v => decoderFirstWeight (decoderOf choose) charge40 emptyTable v.1) ≤
      lazyMean (campOrigins D A k [] []) emptyTable
        (fun v => (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + segmentRoute emptyTable v.2.2) := by
    apply AllAddressFiatShamir.lazyMean_mono_of_eval
    intro H
    rw [weight_domain _ (decoder_domain choose)]
    have hw := campOrigins_weight D A H k [] [] emptyTable
    have hz : (segmentAsks (eval H (campOrigins D A k [] [])).2.2 : ℚ) ≤ Z := by
      exact_mod_cast askBudget H
    have hm := mul_le_mul_of_nonneg_right hz capMax_nonneg
    linarith
  refine bound.trans_eq ?_
  rw [lazyMean_add,lazyMean_const]
  rfl

/-- Total reads enter only collision terms; ask reads alone pay capMax. -/
theorem campaign_splitDec (choose : RawLiteralDecoderDensity.WordChoice)
    (single : SinglePassDecAt (decoderOf choose) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q Z : Nat)
    (readBudget : ∀ H : Bytes → State,
      advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q)
    (askBudget : ∀ H : Bytes → State,
      segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    nodeCampaignWin D (eraseAdv A) k ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMassDec (decoderOf choose) D A k +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126 := by
  have budget := budget_of_adv_nodeC D (eraseAdv A) k Q readBudget
  have hm := AspisRR.RoundKS85.collision_masses separatedNode D (eraseAdv A) k (Q+k*1111) budget
  have hh := nodeC_hit_mass_splitDec choose D A k Z askBudget
  have hp : nodeCampaignWin D (eraseAdv A) k ≤
      lazyMean (camp D (decision separatedNode) (eraseAdv A) k [] []) emptyTable
        (fun v => indicator (targetEvent SelectedTranscriptParams.params.iv (Q+k*1111+1111) v.1) +
          indicator (combinedEvent SelectedTranscriptParams.params.iv (Q+k*1111+1111) v) +
          indicator (classifierEventDec (decoderOf choose) v.1) + (k:ℚ)/(2:ℚ)^126) :=
    AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ (fun H =>
      camp_pointwiseDec (decoderOf choose) SelectedTranscriptParams.params.iv single D (eraseAdv A) k (Q+k*1111) budget H)
  rw [lazyMean_add,lazyMean_add,lazyMean_add,lazyMean_const] at hp
  have ne : Q+k*1111+1111 = Q+(k+1)*1111 := by omega
  have denom : (256^32:ℚ) = (2:ℚ)^256 := by norm_num
  rw [ne,denom] at hm
  rw [ne] at hp
  linarith [hm.1,hm.2]

#print axioms nodeC_hit_mass_splitDec
#print axioms campaign_splitDec
end AspisRR.RoundKSC3
end
