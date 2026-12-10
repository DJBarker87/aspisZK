import AspisBlitzRustCleanFinal
import AspisSemanticPublicProjection
import GSByteJointSpendExtractor
import SpendRelation

/-!
# E2EVerifierSoundness — Absorbed-Kappa Rust Verifier Soundness and Witness-to-Emitted-Public Bridge

Proves three reusable bridge results over the release unaided verifier soundness theorems
(`AspisBlitzRustClean.rust_campaign_soundness_final` and
`rust_campaign_soundness_split_filter3_clean`), extractor validity
(`AspisR1.GSByteJointSpendExtractor.returned_valid`), and emitted-public serialization
(`AspisRefine.Semantic` / `BindPublicEmission`):

1. `rust_campaign_soundness_strict_d4`: for an **unaided** adversary
   (`adv : Adversary Bytes State EntryContext`: hash queries and `k` submissions only, no honest
   prover oracle and no honest proofs), absorbs the trailing `kappa (Q + k * 1111)` collision term
   into the linear headroom of `rust_campaign_soundness_split_filter3_clean`, yielding the exact
   bound `rustCampaignMass D d adv k g ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100` for every `Q : ℕ`
   and `1 ≤ k` under the two verifier contract hypotheses (`ContractAny`, `ContractReserve`) on
   `main` (`f8885630f3c`). (The unabsorbed form with
   `+ BinCombinedMerkleCollision.kappa (Q + k * 1111)` is directly supplied by
   `AspisBlitzRustClean.rust_campaign_soundness_final`.)
2. `not_rustFails_extracts_valid`: on any `(H, coins)` avoiding `rustFails`, every accepted
   submission in the Rust-feedback campaign yields a decoded `R0P.Public M31Exact` and a valid
   spend witness `w : Wspend` satisfying `SpendRelation.Rspend decoded w`.
3. `emitted_withdrawal_decoded_eq` and `withdrawal_witness_matches_emitted`: when the verifier's
   reconstructed `EmittedPublic` is `.Withdrawal p t`, any extracted witness `w` with
   `Rspend decoded w` satisfies `w.outputValue.val = p.amount.val`,
   `decoded.fee_amount.val = p.fee_amount.val`, exact integer conservation
   `w.inputValue.val = w.outputValue.val + w.changeValue.val + p.fee_amount.val`, and exact
   Poseidon2 nullifier, anchor-root, asset-id, and change-commitment matches against `p`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.Verifier

open Aeneas Aeneas.Std AspisX1
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean

attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

/-! ## 1. Absorbing `kappa (Q + 1111 * k)` into `((Q : ℚ) + (k : ℚ)) / 2^100` -/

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

private theorem kappa_absorbed_le_linear (Q k : Nat) (hQ : Q ≤ 2 ^ 100) (hk : k ≤ 2 ^ 100) :
    BinCombinedMerkleCollision.kappa (Q + k * 1111) ≤
      ((1 / 1000 : ℚ) * (Q : ℚ) + (1 / 1000 : ℚ) * (k : ℚ)) / (2 : ℚ) ^ 100 := by
  unfold BinCombinedMerkleCollision.kappa
  have hQ0 : (0 : ℚ) ≤ (Q : ℚ) := Nat.cast_nonneg _
  have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
  have hQu : (Q : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hQ
  have hku : (k : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hk
  have hsum_cast : ((Q + k * 1111 : Nat) : ℚ) = (Q : ℚ) + 1111 * (k : ℚ) := by
    push_cast; ring
  rw [hsum_cast]
  have hsum_nonneg : (0 : ℚ) ≤ (Q : ℚ) + 1111 * (k : ℚ) := by linarith
  have hsum_le : (Q : ℚ) + 1111 * (k : ℚ) ≤ 1112 * (2 : ℚ) ^ 100 := by linarith
  have hsq : ((Q : ℚ) + 1111 * (k : ℚ)) ^ 2 ≤
      (1112 * (2 : ℚ) ^ 100) * ((Q : ℚ) + 1111 * (k : ℚ)) := by
    nlinarith
  have hpow : (256 : ℚ) ^ 32 = (2 : ℚ) ^ 56 * (2 : ℚ) ^ 100 * (2 : ℚ) ^ 100 := by
    have h1 : (256 : ℚ) = (2 : ℚ) ^ 8 := by norm_num
    rw [h1, ← pow_mul, ← pow_add, ← pow_add]
  have hp100 : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  have hp56 : (0 : ℚ) < (2 : ℚ) ^ 56 := by positivity
  have hbound : 6 * ((Q : ℚ) + 1111 * (k : ℚ)) ^ 2 / (256 : ℚ) ^ 32 ≤
      (6 * 1112 / (2 : ℚ) ^ 56) * ((Q : ℚ) + 1111 * (k : ℚ)) / (2 : ℚ) ^ 100 := by
    rw [hpow]
    have hrewrite : (6 * 1112 / (2 : ℚ) ^ 56) * ((Q : ℚ) + 1111 * (k : ℚ)) / (2 : ℚ) ^ 100 =
        6 * (1112 * (2 : ℚ) ^ 100) * ((Q : ℚ) + 1111 * (k : ℚ)) /
          ((2 : ℚ) ^ 56 * (2 : ℚ) ^ 100 * (2 : ℚ) ^ 100) := by
      field_simp
    rw [hrewrite]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  have hnat56 : 6 * 1112 * 1111 * 1000 ≤ 2 ^ 56 := by norm_num
  have hq56 : (6 * 1112 * 1111 * 1000 : ℚ) ≤ (2 : ℚ) ^ 56 := by exact_mod_cast hnat56
  have hc1 : 6 * 1112 / (2 : ℚ) ^ 56 ≤ (1 / 1000 : ℚ) := by
    rw [div_le_div_iff₀ hp56 (by norm_num : (0 : ℚ) < 1000)]
    linarith
  have hc2 : 6 * 1112 / (2 : ℚ) ^ 56 * 1111 ≤ (1 / 1000 : ℚ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp56 (by norm_num : (0 : ℚ) < 1000)]
    linarith
  refine le_trans hbound ?_
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hp100)
  have hexp : (6 * 1112 / (2 : ℚ) ^ 56) * ((Q : ℚ) + 1111 * (k : ℚ)) =
      (6 * 1112 / (2 : ℚ) ^ 56) * (Q : ℚ) + (6 * 1112 / (2 : ℚ) ^ 56 * 1111) * (k : ℚ) := by ring
  rw [hexp]
  nlinarith

/-- Unaided Rust verifier (`AspisX1`) campaign soundness with `kappa (Q + 1111 * k)` absorbed:
for any unaided adversary (`adv : Adversary Bytes State EntryContext`, no honest-prover oracle and
no honest proofs), any `Q : ℕ` (`ownReads ≤ Q`, excluding verifier reads), and any `1 ≤ k`,
absorbs the collision term `kappa (Q + 1111 * k)` into the linear headroom of
`rust_campaign_soundness_split_filter3_clean`, yielding
`rustCampaignMass D d adv k g ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100`.
Hypotheses: the two remaining verifier contract hypotheses (`ContractAny`, `ContractReserve`) on
`main` (`f8885630f3c`), `1 ≤ k`, and the adversary query budget. -/
theorem rust_campaign_soundness_strict_d4
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
  by_cases hBox : ClaimsBoxOK
  · let X := (AspisRows40.Protocol.protocol D).extract
    by_cases big : 2 ^ 100 ≤ Q + k
    · have h1 := rustCampaignMass_le_one D d adv k g
      have h2' : (2 : ℚ) ^ 100 ≤ (Q : ℚ) + (k : ℚ) := by exact_mod_cast big
      have h2 : (1 : ℚ) ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
        rw [one_le_div (by positivity)]; exact h2'
      linarith
    · rw [← rustCampaignMassF_callerFilter3_eq ContractReserve D d adv k g]
      have hQ : Q ≤ 2 ^ 100 := by omega
      have hkle : k ≤ 2 ^ 100 := by omega
      have hsplit := rust_campaign_soundness_split_filter3_clean D X d ContractAny
        ContractReserve hBox adv k Q budget g
      have hwin := AspisRR.RoundKSC5.campaign_bound_final D
        (AspisBlitzRustEmb.embed (paddedModelF callerFilter3 D d) adv (callerImage d))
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
      have hkap := kappa_absorbed_le_linear Q k hQ hkle
      have hnum : ((3 / 100 : ℚ) * Q + (152 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100 +
          (Q : ℚ) * ((3 / 100 : ℚ) / (2 : ℚ) ^ 100) +
          (k : ℚ) * ((151 / 1000 : ℚ) / (2 : ℚ) ^ 100) +
          ((1 / 1000 : ℚ) * Q + (1 / 1000 : ℚ) * k) / (2 : ℚ) ^ 100 ≤
          ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
        have hrew : ((3 / 100 : ℚ) * Q + (152 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100 +
            (Q : ℚ) * ((3 / 100 : ℚ) / (2 : ℚ) ^ 100) +
            (k : ℚ) * ((151 / 1000 : ℚ) / (2 : ℚ) ^ 100) +
            ((1 / 1000 : ℚ) * Q + (1 / 1000 : ℚ) * k) / (2 : ℚ) ^ 100 =
            ((61 / 1000 : ℚ) * Q + (304 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100 := by ring
        rw [hrew]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith
      linarith
  · unfold AspisBlitzRustFinal.rustCampaignMass
    rw [rustCampaignMassF_eq_zero_of_not_claimsBoxOK hBox
          AspisBlitzRustConvW15.callerFilter2 D d adv k g]
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) 100)

/-! ## 2. Extractor Success Yields Valid `Rspend` Witness -/

theorem extractWords_some_valid
    (pub : AspisR1.RawCutProverCompiler.Public)
    (words : AspisR1.CanonicalCutEnrichedTranscript.Words)
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (w : Wspend)
    (h : AspisRR.RoundKS83.extractWords pub words coins = some w) :
    ∃ decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact,
      SemanticPublicWire.parsePublic pub.pubBytes = some decoded ∧
      Rspend decoded w := by
  unfold AspisRR.RoundKS83.extractWords at h
  cases hp : SemanticPublicWire.parsePublic pub.pubBytes with
  | none => rw [hp, Option.bind_none] at h; cases h
  | some decoded =>
    rw [hp, Option.bind_some] at h
    exact ⟨decoded, rfl, GSByteJointSpendExtractor.returned_valid decoded _ _ coins w h⟩

/-- Whenever a Rust-feedback campaign run `(H, coins)` avoids `rustFails`, EVERY accepted
submission `r ∈ runs` has a decoded public statement `decoded` and an extracted valid spend
witness `w : Wspend` satisfying `SpendRelation.Rspend decoded w`. -/
theorem not_rustFails_extracts_valid
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hno : ¬ AspisBlitzRustEmb.rustFails D d runs coins) :
    ∀ r ∈ runs, r.reply = true →
      ∃ decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact,
        ∃ w : Wspend,
          SemanticPublicWire.parsePublic (callerImage d r.context).statement.pubBytes = some decoded ∧
          Rspend decoded w := by
  intro r hr hacc
  have hnot : ¬ AspisRR.RoundKSC2.nodeFails D (rustRunView d r) coins := fun hf =>
    hno ⟨r, hr, hf⟩
  unfold AspisRR.RoundKSC2.nodeFails at hnot
  have hview_acc : (view (rustRunView d r)).2.2 = true := hacc
  have hsome : AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r)))
      coins ≠ none := by
    intro hnone
    exact hnot ⟨hview_acc, hnone⟩
  cases hex : AspisRR.RoundKS83.extractWords (view (rustRunView d r)).2.1.1
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view (rustRunView d r)))
      coins with
  | none => exact absurd hex hsome
  | some w =>
    obtain ⟨decoded, hdec, hrsp⟩ := extractWords_some_valid _ _ coins w hex
    exact ⟨decoded, w, hdec, hrsp⟩

/-! ## 3. Exact Field Matching Between Emitted `Withdrawal` Public and Extracted `Rspend` Witness -/

/-- Exact wire identification for an emitted `.Withdrawal p t` public statement whose
`absPublic` bytes parse via `SemanticPublicWire.parsePublic`. -/
theorem emitted_withdrawal_decoded_eq
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) (mpub : ModelPublic)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (hpub : absPublic (.Withdrawal p t) = .ok (some mpub))
    (hd : SemanticPublicWire.parsePublic mpub.pubBytes = some decoded) :
    decoded = SemanticPublicWire.toPublic (BindPublicEmission.withdrawalWire p t) ∧
    CanonM31 p.amount := by
  obtain ⟨out, hout, hbytes, _⟩ := SemanticTranscript.abstract_public_bytes (.Withdrawal p t) mpub hpub
  have hbytes' : mpub.pubBytes = out.val.map byteAbs := by
    rw [hbytes]
    simp only [codecModelBytes, alloc.vec.Vec.deref, Slice.from_val]
    apply List.map_congr_left
    intro b _
    apply Fin.ext
    rfl
  obtain ⟨hc, ht⟩ := public_withdrawal_canonical_from_success p t out hout
  obtain ⟨hlt, hfee⟩ := public_withdrawal_fee_from_success p t out hout
  obtain ⟨out', hout', hv⟩ := BindPublicEmission.public_withdrawal_model_bytes p t hc ht hfee hlt
  have eo : out = out' := core.result.Result.Ok.inj (Result.ok_injective (hout.symm.trans hout'))
  rw [eo, hv] at hbytes'
  rw [hbytes'] at hd
  obtain ⟨w, hw, ed⟩ := parsePublic_some_decode _ _ hd
  rw [SemanticPublicWireRoundTrip.decode_encode] at hw
  cases Option.some.inj hw
  refine ⟨ed.symm, ?_⟩
  apply hc p.amount
  simp

/-- Exact wire identification for an emitted `.Transfer p t` public statement. -/
theorem emitted_transfer_decoded_eq
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) (mpub : ModelPublic)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (hpub : absPublic (.Transfer p t) = .ok (some mpub))
    (hd : SemanticPublicWire.parsePublic mpub.pubBytes = some decoded) :
    decoded = SemanticPublicWire.toPublic (BindPublicEmission.transferWire p t) := by
  obtain ⟨out, hout, hbytes, _⟩ := SemanticTranscript.abstract_public_bytes (.Transfer p t) mpub hpub
  have hbytes' : mpub.pubBytes = out.val.map byteAbs := by
    rw [hbytes]
    simp only [codecModelBytes, alloc.vec.Vec.deref, Slice.from_val]
    apply List.map_congr_left
    intro b _
    apply Fin.ext
    rfl
  obtain ⟨hc, ht⟩ := public_transfer_canonical_from_success p t out hout
  obtain ⟨hlt, hfee⟩ := public_transfer_fee_from_success p t out hout
  obtain ⟨out', hout', hv⟩ := BindPublicEmission.public_transfer_model_bytes p t hc ht hfee hlt
  have eo : out = out' := core.result.Result.Ok.inj (Result.ok_injective (hout.symm.trans hout'))
  rw [eo, hv] at hbytes'
  rw [hbytes'] at hd
  obtain ⟨w, hw, ed⟩ := parsePublic_some_decode _ _ hd
  rw [SemanticPublicWireRoundTrip.decode_encode] at hw
  cases Option.some.inj hw
  exact ed.symm

private theorem nat_eq_of_m31Exact_eq {a b : Nat}
    (ha : a < 2147483647) (hb : b < 2147483647)
    (heq : (a : AspisV8R15.ExactTowerBase.M31Exact) = (b : AspisV8R15.ExactTowerBase.M31Exact)) :
    a = b := by
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  have hmod1 : a % AspisV8R15.ExactTowerBase.P = a := Nat.mod_eq_of_lt ha
  have hmod2 : b % AspisV8R15.ExactTowerBase.P = b := Nat.mod_eq_of_lt hb
  rw [hmod1, hmod2] at hval
  exact hval

/-- Every extracted valid spend witness `w : Wspend` for an emitted `.Withdrawal p t`
matches `p`'s exact withdrawal amount (`ℕ`), relayer fee (`ℕ`), integer conservation
(all `< 2^30`), nullifier, anchor root, asset id, and change commitment. -/
theorem withdrawal_witness_matches_emitted
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) (mpub : ModelPublic)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (w : Wspend)
    (hpub : absPublic (.Withdrawal p t) = .ok (some mpub))
    (hd : SemanticPublicWire.parsePublic mpub.pubBytes = some decoded)
    (hr : Rspend decoded w) :
    w.outputValue.val = p.amount.val ∧
    decoded.fee_amount.val = p.fee_amount.val ∧
    w.inputValue.val = w.outputValue.val + w.changeValue.val + p.fee_amount.val ∧
    w.inputValue.val < 2 ^ 30 ∧ w.outputValue.val < 2 ^ 30 ∧ w.changeValue.val < 2 ^ 30 ∧
    R0P.nullifierHash w.sk w.salt = absDigest p.nullifier ∧
    R0P.merkleRoot (R0P.noteCommitment (R0P.ownerKey w.sk) (w.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact)
      (absM31 p.asset_id) w.salt) w.path = absDigest p.anchor_root ∧
    changeCommitment decoded w = absDigest p.change_commitment := by
  obtain ⟨hdec, hcanon⟩ := emitted_withdrawal_decoded_eq p t mpub decoded hpub hd
  have hvar : decoded.variant = .withdrawal := by
    rw [hdec]; rfl
  have hwa : decoded.withdrawalAmount = some (absM31 p.amount) := by
    rw [hdec]; rfl
  have hfee_eq : decoded.fee_amount.val = p.fee_amount.val := by
    rw [hdec]
    rfl
  have hnull_eq : decoded.nullifier = absDigest p.nullifier := by
    rw [hdec]; rfl
  have hanc_eq : decoded.anchor = absDigest p.anchor_root := by
    rw [hdec]; rfl
  have hass_eq : decoded.assetId = absM31 p.asset_id := by
    rw [hdec]; rfl
  have hchg_eq : decoded.change = absDigest p.change_commitment := by
    rw [hdec]; rfl
  have hvout := hr.2.2.2.2.1
  unfold variantOutput at hvout
  rw [hvar, hwa] at hvout
  have hout_m31 : (w.outputValue.val : AspisV8R15.ExactTowerBase.M31Exact) = absM31 p.amount :=
    (Option.some.inj hvout).symm
  have hout_lt : w.outputValue.val < 2147483647 := by
    have := w.outputValue.isLt
    omega
  have hout_nat : w.outputValue.val = p.amount.val :=
    nat_eq_of_m31Exact_eq hout_lt hcanon hout_m31
  have hbounds := SpendRelation.integer_bounds decoded w hr
  have hnull_w : R0P.nullifierHash w.sk w.salt = absDigest p.nullifier := by
    rw [← hnull_eq, ← hr.2.1.nullifier]
  have hmem_w : R0P.merkleRoot (R0P.noteCommitment (R0P.ownerKey w.sk)
      (w.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact) (absM31 p.asset_id) w.salt) w.path =
      absDigest p.anchor_root := by
    rw [← hanc_eq, ← hass_eq, ← hr.2.1.membership]
  have hchg_w : changeCommitment decoded w = absDigest p.change_commitment := by
    rw [← hchg_eq, ← hr.2.2.2.1]
  refine ⟨hout_nat, hfee_eq, ?_, hbounds.1, hbounds.2.1, hbounds.2.2.1, hnull_w, hmem_w, hchg_w⟩
  rw [← hfee_eq]
  exact hbounds.2.2.2

#check @rust_campaign_soundness_strict_d4
#check @not_rustFails_extracts_valid
#check @emitted_withdrawal_decoded_eq
#check @withdrawal_witness_matches_emitted
#print axioms rust_campaign_soundness_strict_d4
#print axioms withdrawal_witness_matches_emitted

end AspisE2E.Verifier
end
