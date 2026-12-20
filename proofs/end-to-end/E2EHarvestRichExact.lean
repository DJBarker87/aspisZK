import E2EPortHG1MorningLabelledMass
import E2EHarvestExactSound

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open FS FS2 AspisRefine AspisRefine.Stage2 AspisRefine.Extension
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.OracleFiniteSupport
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW5 AspisBlitzRustFinal AspisBlitzRustBad
open AspisE2E.PortH.G1.ReplyCut

attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3

local notation "RunCoins" => GSConcreteByteDecoderBank.RawCoins
local notation "RichDriver" => Driver Bytes State EntryContext FeedbackSymbol

private theorem model_failure_is_node_failure
    (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : RichDriver) (B : Nat) (H : Oracle) (coins : RunCoins)
    (hit : AspisBlitzRustEmb.rustFails D d
      ((eval H (simulate (paddedModelF S D d) sourceLabel adv B History.empty)).2.map Record.verdict)
      coins) :
    ∃ v ∈ (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) sourceLabel adv (callerImage d)) B [] [])).2,
      AspisRR.RoundKSC2.nodeFails D v coins := by
  obtain ⟨_, row, failure⟩ := hit
  obtain ⟨r, member, rfl⟩ := List.mem_map.mp row
  have reply := model_verdict (paddedModelF S D d) sourceLabel adv H B History.empty r member
  have accept : r.reply.1 = true := failure.1
  have same : AspisBlitzRustEmb.rustRunView d r.verdict =
      toRun D AspisR33.dV_aspisR33 (callerImage d) H r := by
    cases admitted : S r.context
    · rw [paddedModelF_admitted S D d r.context admitted] at reply
      simp only [AspisBlitzRustEmb.rustRunView, toRun, AspisBlitzRustEmb.toRun, Record.verdict,
        reply, modelOnImage]
    · rw [paddedModelF_filtered S D d H r.context admitted] at reply
      rw [reply] at accept
      cases accept
  have projection := (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) sourceLabel adv
    (callerImage d) H (paddedModelF_log S D d H) B).1
  refine ⟨toRun D AspisR33.dV_aspisR33 (callerImage d) H r, ?_, ?_⟩
  · rw [projection]
    exact List.mem_map.mpr ⟨r, member, rfl⟩
  · rwa [← same]

/-- Numerical composition at the original own-read budget. The finite
oracle restriction must contain the supports of the model simulation
and the embedded campaign. The source is evaluated on this same oracle
extension and the surviving gap is measured under that exact law. -/
abbrev GapEvent := Oracle → List (Record Bytes State EntryContext FeedbackSymbol) → Prop

theorem source_general_gap
    (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : RichDriver) (Q B : Nat)
    (budget : ∀ H,
      ownReads (paddedModelF S D d) sourceLabel adv H B History.empty ≤ Q + 11*B)
    (gapEvent : GapEvent)
    (transfer : ∀
    (H : Oracle) (coins : RunCoins)
    (hit : AspisBlitzRustEmb.rustFails D d ((shadow (paddedModelF S D d) (fun c => encodeFeedback (translatedFeedback H c))
      (fun symbol => decide (symbol = 1)) adv H B History.empty).map Record.verdict) coins),
    let model := (eval H (simulate (paddedModelF S D d) sourceLabel adv B History.empty)).2
    AspisBlitzRustEmb.rustFails D d (model.map Record.verdict) coins ∨
      prefixCollision SelectedTranscriptParams.params.iv (Q + 11*B + B*1111) model ∨
      R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
          (embed (paddedModelF S D d) sourceLabel adv (callerImage d)) B [] [])).1 ∨
      gapEvent H model)
    (U : Finset Bytes) (g : Oracle)
    (modelSupport : support (simulate (paddedModelF S D d) sourceLabel adv B History.empty) ⊆ U)
    (campaignSupport : support (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) sourceLabel adv (callerImage d)) B [] []) ⊆ U) :
    mean (fun h : {q // q ∈ U} → State =>
      let H := extendWith U h g
      mean (fun coins : RunCoins => indicator (AspisBlitzRustEmb.rustFails D d
        ((shadow (paddedModelF S D d) (fun c => encodeFeedback (translatedFeedback H c))
          (fun symbol => decide (symbol = 1)) adv H B History.empty).map Record.verdict) coins))) ≤
    AspisE2E.CostK.exactSoundCost (Q+11*B) B +
      mean (fun h : {q // q ∈ U} → State =>
        let H := extendWith U h g
        indicator (gapEvent H
          (eval H (simulate (paddedModelF S D d) sourceLabel adv B History.empty)).2)) := by
  let original := paddedModelF S D d
  let model := simulate original sourceLabel adv B History.empty
  let emb := embed original sourceLabel adv (callerImage d)
  let camp := AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33 emb B [] []
  let oracle := fun h : {q // q ∈ U} → State => extendWith U h g
  let src := fun h coins => AspisBlitzRustEmb.rustFails D d
    ((shadow original (fun c => encodeFeedback (translatedFeedback (oracle h) c))
      (fun symbol => decide (symbol = 1)) adv (oracle h) B History.empty).map Record.verdict) coins
  let node := fun h => AspisRR.RoundKSC2.nodeCampMass D (eval (oracle h) camp).2
  let collision := fun h => indicator
    (prefixCollision SelectedTranscriptParams.params.iv (Q+11*B+B*1111) (eval (oracle h) model).2)
  let hit := fun h => indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
    (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable (eval (oracle h) camp).1)
  let gap := fun h => indicator (gapEvent (oracle h) (eval (oracle h) model).2)
  change mean (fun h => mean (fun coins : RunCoins => indicator (src h coins))) ≤
    AspisE2E.CostK.exactSoundCost (Q+11*B) B + mean gap
  have nodeBound : mean node ≤
      6 * ((Q+11*B+(B+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
      BinCombinedMerkleCollision.kappa (Q+11*B+(B+1)*1111) +
      ((Q+11*B:Nat):ℚ)*AspisPerStep.RowStarts.capMax +
      (B:ℚ)*AspisRowStarts40.verifierCharge40 + (B:ℚ)/(2:ℚ)^126 := by
    change mean (fun h => AspisRR.RoundKSC2.nodeCampMass D (eval (extendWith U h g) camp).2) ≤ _
    rw [finite_support_extension_law camp U campaignSupport g
      (fun v => AspisRR.RoundKSC2.nodeCampMass D v.2)]
    have modelBound := AspisRR.RoundKSC5.campaign_count_final D emb B (Q+11*B) (by
      intro H
      unfold emb original
      rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision,
        (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) sourceLabel adv
          (callerImage d) H (paddedModelF_log S D d H) B).2]
      exact budget H)
    unfold AspisRR.RoundKSC2.nodeCampaignWin at modelBound
    rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision] at modelBound
    exact modelBound
  have collBound : mean collision ≤ BinCombinedMerkleCollision.kappa (Q+11*B+B*1111) := by
    change mean (fun h => indicator
      (prefixCollision SelectedTranscriptParams.params.iv (Q+11*B+B*1111)
        (eval (extendWith U h g) model).2)) ≤ _
    rw [finite_support_extension_law model U modelSupport g
      (fun v => indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+11*B+B*1111) v.2))]
    exact labelled_F1_collision_mass S D d adv Q B budget
  have hitBound : mean hit ≤ ((Q+11*B : Nat) : ℚ) * AspisPerStep.RowStarts.capMax +
      (B:ℚ) * AspisRowStarts40.verifierCharge40 := by
    change mean (fun h => indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
      (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable (eval (extendWith U h g) camp).1)) ≤ _
    rw [finite_support_extension_law camp U campaignSupport g
      (fun v => indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1))]
    exact labelled_F1_coincide_hit_mass S D d adv Q B budget
  have pointwise : ∀ h, mean (fun coins : RunCoins => indicator (src h coins)) ≤
      node h + collision h + hit h + gap h := by
    intro h
    unfold node AspisRR.RoundKSC2.nodeCampMass
    rw [← mean_const (X := RunCoins) (collision h), ← mean_const (X := RunCoins) (hit h),
      ← mean_const (X := RunCoins) (gap h), ← mean_add, ← mean_add, ← mean_add]
    apply mean_mono
    intro coins
    let modelFailure := ∃ v ∈ (eval (oracle h) camp).2, AspisRR.RoundKSC2.nodeFails D v coins
    let collisionEvent := prefixCollision SelectedTranscriptParams.params.iv (Q+11*B+B*1111)
      (eval (oracle h) model).2
    let hitEvent := R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
      (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable (eval (oracle h) camp).1
    let gapEvent := gapEvent (oracle h) (eval (oracle h) model).2
    change indicator (src h coins) ≤ indicator modelFailure + indicator collisionEvent +
      indicator hitEvent + indicator gapEvent
    have contain : src h coins → modelFailure ∨ collisionEvent ∨ hitEvent ∨ gapEvent := by
      intro failure
      rcases transfer (oracle h) coins
        failure with failed | coll | charged | missing
      · exact Or.inl (model_failure_is_node_failure S D d adv B (oracle h) coins failed)
      · exact Or.inr (Or.inl coll)
      · exact Or.inr (Or.inr (Or.inl charged))
      · exact Or.inr (Or.inr (Or.inr missing))
    have first := indicator_mono contain
    have next := indicator_or_le modelFailure (collisionEvent ∨ hitEvent ∨ gapEvent)
    have after := indicator_or_le collisionEvent (hitEvent ∨ gapEvent)
    have last := indicator_or_le hitEvent gapEvent
    linarith
  have sum := mean_mono pointwise
  rw [mean_add, mean_add, mean_add] at sum
  have cap := mul_le_mul_of_nonneg_left AspisNumeric.capMax_le_tight
    (Nat.cast_nonneg (α := ℚ) (Q+11*B))
  have verifier : (B : ℚ) * AspisRowStarts40.verifierCharge40 ≤
      (B : ℚ) * ((151 / 1000 : ℚ) / (2 : ℚ) ^ 100) :=
    mul_le_mul_of_nonneg_left (by simpa only [div_div] using AspisNumeric.verifierCharge40_le)
      (Nat.cast_nonneg _)
  unfold AspisE2E.CostK.exactSoundCost
  linarith only [sum, cap, verifier, nodeBound, collBound, hitBound]

theorem source_exact_with_gap
    (S : EntryContext → Bool) (sub : ∀ c, S c = false → callerFilter c = false)
    (rejects : ∀ c, S c = true → ∀ H, rustVerdict H c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (converse : ∀ c H, S c = false → EntryImage c (callerImage d c) →
      ¬ Bad D X c H (callerImage d c) → ¬ circlePointsCoincideCtx d c H →
      Transport.ModelAccepts D H (callerImage d c) → RustAccepts c H (callerImage d c))
    (adv : RichDriver) (Q B : Nat)
    (budget : ∀ H,
      ownReads (paddedModelF S D d) sourceLabel adv H B History.empty ≤ Q + 11*B)
    (U : Finset Bytes) (g : Oracle)
    (modelSupport : support (simulate (paddedModelF S D d) sourceLabel adv B History.empty) ⊆ U)
    (campaignSupport : support (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) sourceLabel adv (callerImage d)) B [] []) ⊆ U) :
    mean (fun h : {q // q ∈ U} → State =>
      let H := extendWith U h g
      mean (fun coins : RunCoins => indicator (AspisBlitzRustEmb.rustFails D d
        ((shadow (paddedModelF S D d) (fun c => encodeFeedback (translatedFeedback H c))
          (fun symbol => decide (symbol = 1)) adv H B History.empty).map Record.verdict) coins))) ≤
    AspisE2E.CostK.exactSoundCost (Q+11*B) B +
      mean (fun h : {q // q ∈ U} → State =>
        let H := extendWith U h g
        indicator (negativeSupportGap H
          (eval H (simulate (paddedModelF S D d) sourceLabel adv B History.empty)).2)) := by
  exact source_general_gap S D d adv Q B budget negativeSupportGap
    (fun H coins => source_containment_at_original_budget_circle S sub rejects D X d ContractAny ContractReserve
      converse adv Q B budget H (fun runs => AspisBlitzRustEmb.rustFails D d runs coins)) U g modelSupport campaignSupport

#print axioms source_general_gap
#print axioms source_exact_with_gap
end AspisE2E.PortH.G1.Labelled
