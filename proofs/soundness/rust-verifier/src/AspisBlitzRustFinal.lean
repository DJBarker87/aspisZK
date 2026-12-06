import AspisBlitzRustFinalCoupling
import AspisBlitzRustConvW15Final
import AspisDigPackedValues

/-! Final assembly of the Rust verifier campaign soundness theorem.
Bridges the emitted-Rust circle-coincidence event (`AspisBlitzRustConvW15.CirclePointsCoincide`)
to the model-side predicate (`AspisBlitzRustBad.circlePointsCoincideCtx`), instantiates
the filter-parametric campaign coupling at `callerFilter2`, and closes `rust_campaign_soundness`
with no `ConverseOffFilter` residual remaining. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustFinal
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleFiniteSupport AspisRefine.Extension AspisV8PairedCommitment
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustBad
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3

/-- The emitted-Rust circle-sample coincidence predicate implies the model-side
`circlePointsCoincideCtx` predicate on any `callerFilter`-admitted context. -/
theorem circlePointsCoincide_of_w15
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (d : Input) (c : EntryContext) (H : Bytes → State)
    (hS : callerFilter c = false)
    (hco : AspisBlitzRustConvW15.CirclePointsCoincide c H) :
    AspisBlitzRustBad.circlePointsCoincideCtx d c H := by
  obtain ⟨s, pub, proof, source, hci, hbuf, hcoAt⟩ := hco
  obtain ⟨s', pub', proof', hci', himg⟩ := callerImage_spec d c hS
  have heq : (s', pub', proof') = (s, pub, proof) :=
    core.result.Result.Ok.inj (Result.ok_injective (hci'.symm.trans hci))
  have hpub_eq : pub' = pub := (Prod.mk.inj (Prod.mk.inj heq).2).1
  have hproof_eq : proof' = proof := (Prod.mk.inj (Prod.mk.inj heq).2).2
  rw [hpub_eq, hproof_eq] at himg
  obtain ⟨mpub, _, hpub, _, hstored, hstmt, _⟩ := himg
  obtain ⟨initial, t, challenges, running, alpha, t1, hinit, hbegin, hrounds,
    vr25, vr26, z0, z1, t2, t3, hvr25, hvr26, hz0, hz1, hz_eq⟩ := hcoAt
  have path := (Parser.packed_buffered_path_iff ContractNe proof source).mp hbuf
  have root := Parser.packed_parse_path_root ContractNe proof source path
  have hp : AspisOneTx.parseSummed (codecModelBytes proof) =
      some (Messages.prefixParsed (codecModelBytes proof) source.2) :=
    Messages.packed_parsed ContractNe proof source hbuf
  have hr : FinalRows.stateOfBytes source.2.c1_root =
      Messages.rootState (codecModelBytes proof) :=
    Messages.root_state_of_bytes _ _ root
  have ht := SemanticTranscript.begin_success H source.2 initial t challenges hbegin
  have e1 := SemanticTranscript.semantic_rounds_success H source.2 t t1 running alpha hrounds
  have e25 := SemanticTranscript.prefix_circle_success H source.2 t1 t2 25#u8 vr25 z0 hvr25 hz0
  rw [SemanticTranscript.public_transcript_value H pub mpub source.2.c1_root hpub] at hinit
  have einitial := core.result.Result.Ok.inj (Result.ok_injective hinit)
  subst initial
  rw [SemanticTranscript.validated_record_success source.2 _ vr25 hvr25] at hz0
  rw [SemanticTranscript.validated_record_success source.2 _ vr26 hvr26] at hz1
  obtain ⟨_, ez0⟩ := SemanticTranscript.circle_row_value ContractUnwrap H t1 t2
    (SemanticTranscript.recordAt source.2 25#u8) .First z0 hz0
  obtain ⟨_, ez1⟩ := SemanticTranscript.circle_row_value ContractUnwrap H t2 t3
    (SemanticTranscript.recordAt source.2 26#u8) .Second z1 hz1
  rw [e25, e1, ht] at ez1
  rw [e1, ht] at ez0
  rw [← List.foldl_append, SemanticTranscript.begin_rounds] at ez0
  change CircleMap.widePoint z0 =
    (CircleMap.selectedSample .First
      (SemanticTranscript.recordBlock H source.2 (SemanticTranscript.byteRow 25) _)).val at ez0
  rw [SemanticTranscript.recordBlock_fold H source.2 _ 25 (by omega), FinalRows.state_roundtrip] at ez0
  have ef : ∀ s0 : SemanticTranscript.T,
      SemanticTranscript.prefixStep H source.2
        (SemanticTranscript.roundRows.foldl (SemanticTranscript.prefixStep H source.2)
          (SemanticTranscript.beginRows.foldl (SemanticTranscript.prefixStep H source.2) s0)) 25#u8 =
      (SemanticTranscript.rowList 26).foldl (SemanticTranscript.prefixStep H source.2) s0 := by
    intro s0
    rw [← SemanticTranscript.begin_rounds_first, List.foldl_append, List.foldl_append]
    rfl
  rw [ef] at ez1
  change CircleMap.widePoint z1 =
    (CircleMap.selectedSample .Second
      (SemanticTranscript.recordBlock H source.2 (SemanticTranscript.byteRow 26) _)).val at ez1
  rw [SemanticTranscript.recordBlock_fold H source.2 _ 26 (by omega), FinalRows.state_roundtrip] at ez1
  rw [hr] at ez0 ez1
  rw [Messages.recordChallenge_causal H mpub _ source.2 hp 25 (by omega) (by omega)] at ez0
  rw [Messages.recordChallenge_causal H mpub _ source.2 hp 26 (by omega) (by omega)] at ez1
  have hval : (CircleMap.selectedSample .First
      (Messages.causalBlock H mpub (codecModelBytes proof)
        (Messages.prefixParsed (codecModelBytes proof) source.2) 25)).val =
    (CircleMap.selectedSample .Second
      (Messages.causalBlock H mpub (codecModelBytes proof)
        (Messages.prefixParsed (codecModelBytes proof) source.2) 26)).val :=
    ez0.symm.trans (hz_eq ▸ ez1)
  unfold AspisBlitzRustBad.circlePointsCoincideCtx AspisBlitzRustBad.CirclePointsCoincide
  refine ⟨Messages.prefixParsed (codecModelBytes proof) source.2, ?_, ?_⟩
  · rw [hstored]; exact hp
  · rw [hstmt, hstored]; exact Subtype.ext hval

/-- `ConverseOffFilter` at `callerFilter2` with the model-side coincidence event
`circlePointsCoincideCtx d`. -/
theorem converseOffFilter2_circle
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (box3 : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success) :
    ConverseOffFilter D X AspisBlitzRustConvW15.callerFilter2 (callerImage d)
      (AspisBlitzRustBad.circlePointsCoincideCtx d) := by
  intro ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone alloc
    c H hS2 himg hnbad hncoinc hmodel
  exact AspisBlitzRustConvW15.converseOffFilter2 D X d box3
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone alloc
    c H hS2 himg hnbad
    (fun hw15 => hncoinc (circlePointsCoincide_of_w15 ContractNe ContractUnwrap d c H
      (AspisBlitzRustConvW15.callerFilter2_false_parts c hS2).1 hw15))
    hmodel

/-- Rust-feedback campaign mass over the `callerFilter2`-coupled finite domain. -/
abbrev rustCampaignMass (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) : ℚ :=
  rustCampaignMassF AspisBlitzRustConvW15.callerFilter2 D d adv k g

/-- FINAL RUST VERIFIER CAMPAIGN SOUNDNESS THEOREM.
For every adversary against the emitted Rust verifier making at most `Q` oracle
reads (whatever verdicts it receives) and `k ≥ 1` submissions, the mass of some
Rust-accepted submission whose node extraction on its ghost model log fails is
at most `(Q + k)/2^100 + Q * capMax + k * verifierCharge40 + 2 * kappa(Q + 1111k)`,
under the six adopted library rows and the two named owner proposals ONLY
(no `ConverseOffFilter` residual remaining). -/
theorem rust_campaign_soundness
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (box3 : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    rustCampaignMass D d adv k g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      (Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 +
      2 * BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  have hsub : ∀ c, AspisBlitzRustConvW15.callerFilter2 c = false → callerFilter c = false :=
    fun c h => (AspisBlitzRustConvW15.callerFilter2_false_parts c h).1
  have hrej : ∀ c, AspisBlitzRustConvW15.callerFilter2 c = true → ∀ H, rustVerdict H c = false :=
    fun c h H => AspisBlitzRustConvW15.callerFilter2_verdict_false ContractNe c h H
  have h := rust_campaign_soundness_conditional_bad_F AspisBlitzRustConvW15.callerFilter2
    hsub hrej D X d (AspisBlitzRustBad.circlePointsCoincideCtx d)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone
    alloc (converseOffFilter2_circle D X d box3) adv k Q hk budget g
    ((Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 +
      BinCombinedMerkleCollision.kappa (Q + k * 1111))
    (circlePointsCoincide_campaign_mass_F AspisBlitzRustConvW15.callerFilter2 hsub
      D X d adv k Q budget g)
  unfold rustCampaignMass
  linarith

private theorem indicator_le_one (P : Prop) : indicator P ≤ (1 : ℚ) := by
  unfold indicator
  split_ifs <;> norm_num

private theorem rustCampaignMass_le_one (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    rustCampaignMass D d adv k g ≤ 1 := by
  unfold rustCampaignMass rustCampaignMassF
  have h1 : mean (fun _ : {q // q ∈ embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k} →
      State => (1 : ℚ)) = 1 := mean_const 1
  rw [← h1]
  refine mean_mono (fun _ => ?_)
  have h2 : mean (fun _ : GSConcreteByteDecoderBank.RawCoins => (1 : ℚ)) = 1 := mean_const 1
  rw [← h2]
  exact mean_mono (fun _ => indicator_le_one _)

/-- Decomposed bound with a single `kappa(Q + 1111k)` term (merging the two
`prefixCollision` branches pointwise before averaging). -/
theorem rust_campaign_soundness_split
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (box3 : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    rustCampaignMass D d adv k g ≤
      AspisRR.RoundKSC2.nodeCampaignWin D
        (embed (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) adv (callerImage d)) k +
      (Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 +
      BinCombinedMerkleCollision.kappa (Q + k * 1111) := by
  let S := AspisBlitzRustConvW15.callerFilter2
  have hsub : ∀ c, S c = false → callerFilter c = false :=
    fun c h => (AspisBlitzRustConvW15.callerFilter2_false_parts c h).1
  have hrej : ∀ c, S c = true → ∀ H, rustVerdict H c = false :=
    fun c h H => AspisBlitzRustConvW15.callerFilter2_verdict_false ContractNe c h H
  have cov := disagreement_covered_bad_F S hsub hrej D X d (circlePointsCoincideCtx d)
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve ContractClone alloc
    (converseOffFilter2_circle D X d box3) adv k Q (fun H => budget H _)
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
  unfold rustCampaignMass rustCampaignMassF
  rw [mean_comm]
  have hfin := (FS.mean_mono hper).trans (mean_add_const_le _ _ hconst)
  rw [comm_eq_F S D d adv k g] at hfin
  linarith

/-- TIGHT D4-LEVEL RUST VERIFIER CAMPAIGN SOUNDNESS THEOREM.
Eliminates the extra coincidence charge and the second `kappa` term by combining
the `prefixCollision` branches pointwise and absorbing `Q * capMax + k * verifierCharge40`
into the slack between `campaign_bound_final` (`0.03Q + 0.152k + 0.1`) and `(Q + k)`. -/
theorem rust_campaign_soundness_d4
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (box3 : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    rustCampaignMass D d adv k g ≤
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
  · have hQ : Q ≤ 2 ^ 100 := by omega
    have hkle : k ≤ 2 ^ 100 := by omega
    have hsplit := rust_campaign_soundness_split D X d ContractNe ContractMap ContractAny
      ContractUnwrap ContractReserve ContractClone alloc box3 adv k Q budget g
    have hwin := AspisRR.RoundKSC5.campaign_bound_final D
      (embed (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) adv (callerImage d))
      k Q hQ hkle (embed_reads_F AspisBlitzRustConvW15.callerFilter2 D d adv k Q budget)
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

#check @circlePointsCoincide_of_w15
#print axioms circlePointsCoincide_of_w15
#check @converseOffFilter2_circle
#print axioms converseOffFilter2_circle
#check @rust_campaign_soundness
#print axioms rust_campaign_soundness
#check @rust_campaign_soundness_d4
#print axioms rust_campaign_soundness_d4

end AspisBlitzRustFinal
end
