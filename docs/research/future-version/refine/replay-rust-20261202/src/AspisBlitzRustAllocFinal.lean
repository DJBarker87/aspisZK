import AspisBlitzRustAllocSemantic

/-! Wave 17 (allocation): Final Rust verifier campaign soundness theorems WITHOUT any
allocation-success hypothesis (`rust_campaign_soundness_noalloc` and
`rust_campaign_soundness_d4_noalloc`).
Hypotheses: ONLY the six adopted library rows (`sliceArrayNe`, `arrayMap`, `chunksExactU8`,
`unwrapOrElse`, `tryReserveExact`, `rangeClone`) and `ProposedClaimsBoxArray3Success`. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustAlloc
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleFiniteSupport AspisRefine.Extension AspisV8PairedCommitment
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustBad AspisBlitzRustFinal
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

/-- Filter-parametric disagreement coverage taking a plain converse hypothesis (no allocation
success hypothesis). -/
theorem disagreement_covered_bad_F_noalloc (S : EntryContext → Bool)
    (hsub : ∀ c, S c = false → callerFilter c = false)
    (hrej : ∀ c, S c = true → ∀ H, rustVerdict H c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hconv : ∀ c H, S c = false → EntryImage c (callerImage d c) →
      ¬ Bad D X c H (callerImage d c) → ¬ Bad' c H →
      Transport.ModelAccepts D H (callerImage d c) → RustAccepts c H (callerImage d c))
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ H, ownReads (paddedModelF S D d) id adv H k [] [] ≤ Q) :
    ∀ H r, r ∈ (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2 →
      rustVerdict H r.context ≠ r.reply →
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q + k * 1111) (r.log, ()) ∨
          (S r.context = false ∧ r.reply = true ∧ Bad' r.context H) := by
  intro H r hr ne
  have reply := submission_reply (paddedModelF S D d) adv H k [] [] [] r hr
  cases hS : S r.context
  · have spec := callerImage_spec d r.context (hsub r.context hS)
    rw [paddedModelF_admitted S D d r.context hS] at reply
    by_cases hb : Bad D X r.context H (callerImage d r.context)
    · left
      refine run_cov_F S hsub D X d ContractNe ContractMap ContractAny ContractUnwrap ContractClone
        adv k Q budget H r hr hS hb ?_
      cases hv : rustVerdict H r.context
      · right
        rw [hv] at ne
        have hrep : r.reply = true := by
          cases h' : r.reply
          · exact absurd h'.symm ne
          · rfl
        rw [reply] at hrep
        exact hrep
      · left
        rw [rustVerdict_image r.context H _ spec] at hv
        exact of_decide_eq_true hv
    · by_cases hb' : Bad' r.context H
      · right
        refine ⟨rfl, ?_, hb'⟩
        cases hrep : r.reply
        · exfalso
          cases hv : rustVerdict H r.context
          · exact ne (hv.trans hrep.symm)
          · rw [rustVerdict_image r.context H _ spec] at hv
            have hm := forward_lib D X ContractNe ContractMap ContractAny ContractUnwrap
              ContractReserve ContractClone r.context H _ (of_decide_eq_true hv) hb
            rw [reply] at hrep
            exact Bool.noConfusion (hrep.symm.trans hm)
        · rfl
      · exfalso
        cases hv : rustVerdict H r.context
        · have hrep : r.reply = true := by
            cases h' : r.reply
            · exact absurd (hv.trans h'.symm) ne
            · rfl
          rw [reply] at hrep
          have hacc := hconv r.context H hS spec hb hb' hrep
          rw [rustVerdict_image r.context H _ spec] at hv
          have ht := decide_eq_true hacc
          rw [hv] at ht
          exact Bool.noConfusion ht
        · have hv' := hv
          rw [rustVerdict_image r.context H _ spec] at hv'
          have hm := forward_lib D X ContractNe ContractMap ContractAny ContractUnwrap
            ContractReserve ContractClone r.context H _ (of_decide_eq_true hv') hb
          rw [reply] at ne
          exact ne (hv.trans hm.symm)
  · exfalso
    apply ne
    rw [hrej r.context hS H, reply, paddedModelF_filtered S D d H r.context hS]

/-- Split bound for `rustCampaignMassF callerFilter3` with NO allocation-success hypothesis. -/
theorem rust_campaign_soundness_split_filter3
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (box3 : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    rustCampaignMassF callerFilter3 D d adv k g ≤
      AspisRR.RoundKSC2.nodeCampaignWin D
        (embed (paddedModelF callerFilter3 D d) adv (callerImage d)) k +
      (Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 +
      BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  let S := callerFilter3
  have hsub : ∀ c, S c = false → callerFilter c = false := callerFilter3_sub
  have hrej : ∀ c, S c = true → ∀ H, rustVerdict H c = false :=
    fun c h H => callerFilter3_verdict_false ContractNe ContractReserve c h H
  have cov := disagreement_covered_bad_F_noalloc S hsub hrej D X d (circlePointsCoincideCtx d)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    (converseOffFilter3_circle D X d ContractNe ContractMap ContractAny ContractUnwrap
      ContractReserve ContractClone box3)
    adv k Q (fun H => budget H _)
  have hcoll : mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
      indicator (prefixCollision SelectedTranscriptParams.params.iv (Q + k * 1111)
        (eval (extendWith (embDomainF S D d adv k) h g)
          (simulate (paddedModelF S D d) id adv k [] [] [])).2)) ≤
      BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
    have hsup : support (simulate (paddedModelF S D d) id adv k [] [] []) ⊆
        embDomainF S D d adv k := by
      simpa only [filtered_none] using support_sim_sub_F S D d adv k
    rw [finite_support_extension_law _ _ hsup g
      (fun v => indicator (prefixCollision SelectedTranscriptParams.params.iv (Q + k * 1111) v.2))]
    exact shared_collision_mass (paddedModelF S D d) id adv k Q 1111
      SelectedTranscriptParams.params.iv (paddedModelF_reads S D d) (fun H => budget H _)
  have hhit : mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
      indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval (extendWith (embDomainF S D d adv k) h g)
          (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).1)) ≤
      (Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 := by
    rw [finite_support_extension_law _ _ (support_camp_sub_F S D d adv k) g
      (fun v => indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1))]
    rw [← AspisBlitzRustCamp.separatedDecision_eq_transportDecision]
    exact AspisRR.RoundKS16.nodeC_hit_mass D (embed (paddedModelF S D d) adv (callerImage d)) k Q
      (embed_reads_F S D d adv k Q budget)
  have hper : ∀ coins : GSConcreteByteDecoderBank.RawCoins,
      mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        indicator (rustFails D d (shadow (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins)) ≤
      mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        indicator (∃ v ∈ (eval (extendWith (embDomainF S D d adv k) h g)
          (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2,
          AspisRR.RoundKSC2.nodeFails D v coins)) +
      ((Q : ℚ) * AspisPerStep.RowStarts.capMax +
        (k : ℚ) * AspisRowStarts40.verifierCharge40 +
        BinCombinedMerkleCollision.kappa (Q + k * 1111)) := by
    intro coins
    have hstep : mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        indicator (rustFails D d (shadow (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins)) ≤
      mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        indicator (∃ v ∈ (eval (extendWith (embDomainF S D d adv k) h g)
          (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2,
          AspisRR.RoundKSC2.nodeFails D v coins) +
        (indicator (prefixCollision SelectedTranscriptParams.params.iv (Q + k * 1111)
          (eval (extendWith (embDomainF S D d adv k) h g)
            (simulate (paddedModelF S D d) id adv k [] [] [])).2) +
         indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
          (eval (extendWith (embDomainF S D d adv k) h g)
            (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
              (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).1))) := by
      apply mean_mono
      intro h
      let H := extendWith (embDomainF S D d adv k) h g
      have h1 : rustFails D d (shadow (paddedModelF S D d) (rustVerdict H) adv H k [] [] []) coins →
          (∃ v ∈ (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2,
            AspisRR.RoundKSC2.nodeFails D v coins) ∨
          (prefixCollision SelectedTranscriptParams.params.iv (Q + k * 1111)
            (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2 ∨
           R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
            (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
            (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
              (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).1) := by
        intro hit
        rcases logged_event_containment_bad_F S D d (circlePointsCoincideCtx d) adv H k
            (Q + k * 1111) SelectedTranscriptParams.params.iv (cov H)
            (fun runs => rustFails D d runs coins) hit with hf | hcoll' | ⟨r, hr, hS, hrep, hco⟩
        · exact Or.inl (sim_to_camp_F S D d adv k H coins hf)
        · exact Or.inr (Or.inl hcoll')
        · rcases coincide_run_covered_F S hsub D X d adv k Q (fun H' => budget H' _) H r hr
              hS hrep hco with hc | hh
          · exact Or.inr (Or.inl ⟨r, hr, hc⟩)
          · exact Or.inr (Or.inr hh)
      have hi1 := indicator_mono h1
      have hi2 := indicator_or_le
        (∃ v ∈ (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
          (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2,
          AspisRR.RoundKSC2.nodeFails D v coins)
        (prefixCollision SelectedTranscriptParams.params.iv (Q + k * 1111)
          (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2 ∨
         R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
          (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).1)
      have hi3 := indicator_or_le
        (prefixCollision SelectedTranscriptParams.params.iv (Q + k * 1111)
          (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2)
        (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
          (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).1)
      linarith
    rw [mean_add, mean_add] at hstep
    linarith
  have hconst : (0 : ℚ) ≤ (Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 +
      BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
    have hkap : (0 : ℚ) ≤ BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
      unfold BinCombinedMerkleCollision.kappa; positivity
    have hhit0 : (0 : ℚ) ≤ (Q : ℚ) * AspisPerStep.RowStarts.capMax +
        (k : ℚ) * AspisRowStarts40.verifierCharge40 := by
      have h0 : mean (fun _ : {q // q ∈ embDomainF S D d adv k} → State => (0 : ℚ)) = 0 :=
        mean_const 0
      have hm : (0 : ℚ) ≤ mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
          indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
            (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
            (eval (extendWith (embDomainF S D d adv k) h g)
              (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
                (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).1)) := by
        rw [← h0]; exact mean_mono (fun _ => by unfold indicator; split_ifs <;> norm_num)
      linarith
    linarith
  unfold rustCampaignMassF
  rw [mean_comm]
  have hfin := (FS.mean_mono hper).trans (mean_add_const_le _ _ hconst)
  rw [comm_eq_F S D d adv k g] at hfin
  linarith

/-- Under the adopted `sliceArrayNe` and `tryReserveExact` contracts, `rustCampaignMassF callerFilter3`
equals `AspisBlitzRustFinal.rustCampaignMass` (`rustCampaignMassF callerFilter2`): when all seven
static allocations succeed, `callerFilter3 = callerFilter2`; when any fails, both masses are `0`. -/
theorem rustCampaignMassF_callerFilter3_eq
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    rustCampaignMassF callerFilter3 D d adv k g = AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
  by_cases hAlloc : VerifierSevenAllocsOK
  · have hS : callerFilter3 = AspisBlitzRustConvW15.callerFilter2 := by
      funext c; unfold callerFilter3 AllocOK; simp [hAlloc]
    unfold AspisBlitzRustFinal.rustCampaignMass
    rw [hS]
  · unfold AspisBlitzRustFinal.rustCampaignMass
    rw [rustCampaignMassF_eq_zero_of_not_sevenAllocsOK ContractNe ContractReserve hAlloc
          callerFilter3 D d adv k g,
        rustCampaignMassF_eq_zero_of_not_sevenAllocsOK ContractNe ContractReserve hAlloc
          AspisBlitzRustConvW15.callerFilter2 D d adv k g]

private theorem rustCampaignMass_le_one
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤ 1 := by
  unfold AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF
  have h1 : mean (fun _ : {q // q ∈ embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k} → State =>
      (1 : ℚ)) = 1 := mean_const 1
  rw [← h1]
  refine mean_mono fun h => ?_
  have h2 : mean (fun _ : GSConcreteByteDecoderBank.RawCoins => (1 : ℚ)) = 1 := mean_const 1
  rw [← h2]
  exact mean_mono fun coins => by unfold indicator; split_ifs <;> norm_num

/-- FINAL RUST VERIFIER CAMPAIGN SOUNDNESS THEOREM WITHOUT ALLOCATION-SUCCESS HYPOTHESIS.
Same bound and same quantity (`AspisBlitzRustFinal.rustCampaignMass`) as `rust_campaign_soundness`,
conditional ONLY on the six adopted library rows and `ProposedClaimsBoxArray3Success`. -/
theorem rust_campaign_soundness_noalloc
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (box3 : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      (Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 +
      2 * BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  rw [← rustCampaignMassF_callerFilter3_eq ContractNe ContractReserve D d adv k g]
  have hsplit := rust_campaign_soundness_split_filter3 D X d ContractNe ContractMap ContractAny
    ContractUnwrap ContractReserve ContractClone box3 adv k Q budget g
  have hd4 := AspisRR.RoundKSC5.campaign_D4_final D
    (embed (paddedModelF callerFilter3 D d) adv (callerImage d))
    k Q hk (embed_reads_F callerFilter3 D d adv k Q budget)
  have hkap : (0 : ℚ) ≤ BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
    unfold BinCombinedMerkleCollision.kappa; positivity
  linarith

/-- TIGHT D4-LEVEL RUST VERIFIER CAMPAIGN SOUNDNESS THEOREM WITHOUT ALLOCATION-SUCCESS HYPOTHESIS.
Same bound `((Q + k)/2^100 + kappa(Q + 1111k))` and same quantity (`AspisBlitzRustFinal.rustCampaignMass`)
as `rust_campaign_soundness_d4`, conditional ONLY on the six adopted library rows and
`ProposedClaimsBoxArray3Success` (NO allocation-success hypothesis and NO outcome-by-size row). -/
theorem rust_campaign_soundness_d4_noalloc
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (box3 : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  have hkap : (0 : ℚ) ≤ BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
    unfold BinCombinedMerkleCollision.kappa; positivity
  by_cases big : 2 ^ 100 ≤ Q + k
  · have h1 := rustCampaignMass_le_one D d adv k g
    have h2' : (2 : ℚ) ^ 100 ≤ (Q : ℚ) + (k : ℚ) := by exact_mod_cast big
    have h2 : (1 : ℚ) ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
      rw [one_le_div (by positivity)]; exact h2'
    linarith
  · rw [← rustCampaignMassF_callerFilter3_eq ContractNe ContractReserve D d adv k g]
    have hQ : Q ≤ 2 ^ 100 := by omega
    have hkle : k ≤ 2 ^ 100 := by omega
    have hsplit := rust_campaign_soundness_split_filter3 D X d ContractNe ContractMap ContractAny
      ContractUnwrap ContractReserve ContractClone box3 adv k Q budget g
    have hwin := AspisRR.RoundKSC5.campaign_bound_final D
      (embed (paddedModelF callerFilter3 D d) adv (callerImage d))
      k Q hQ hkle (embed_reads_F callerFilter3 D d adv k Q budget)
    have hq0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
    have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
    have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have hcap : AspisPerStep.RowStarts.capMax ≤ (3 / 100 : ℚ) / (2 : ℚ) ^ 100 := by
      have h1 := AspisNumeric.capMax_le_tight
      have h2 : (9063 : ℚ) / (10000 * 2 ^ 105) ≤ (3 / 100 : ℚ) / (2 : ℚ) ^ 100 := by norm_num
      linarith
    have hc : (Q : ℚ) * AspisPerStep.RowStarts.capMax ≤
        (Q : ℚ) * ((3 / 100 : ℚ) / (2 : ℚ) ^ 100) :=
      mul_le_mul_of_nonneg_left hcap hq0
    have hv : (k : ℚ) * AspisRowStarts40.verifierCharge40 ≤
        (k : ℚ) * ((151 / 1000 : ℚ) / (2 : ℚ) ^ 100) :=
      mul_le_mul_of_nonneg_left (by simpa only [div_div] using AspisNumeric.verifierCharge40_le) hk0
    have hnum : ((3 / 100 : ℚ) * Q + (152 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100 +
        (Q : ℚ) * ((3 / 100 : ℚ) / (2 : ℚ) ^ 100) +
        (k : ℚ) * ((151 / 1000 : ℚ) / (2 : ℚ) ^ 100) ≤
        ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
      have hrew : ((3 / 100 : ℚ) * Q + (152 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100 +
          (Q : ℚ) * ((3 / 100 : ℚ) / (2 : ℚ) ^ 100) +
          (k : ℚ) * ((151 / 1000 : ℚ) / (2 : ℚ) ^ 100) =
          ((6 / 100 : ℚ) * Q + (303 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100 := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    linarith

#check @rust_campaign_soundness_noalloc
#print axioms rust_campaign_soundness_noalloc
#check @rust_campaign_soundness_d4_noalloc
#print axioms rust_campaign_soundness_d4_noalloc

end AspisBlitzRustAlloc
end
