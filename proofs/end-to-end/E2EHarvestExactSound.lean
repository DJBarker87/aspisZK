import E2EPortHNightStage2Domain
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.CostK

open Aeneas Aeneas.Std AspisX1
open AspisRefine AspisRefine.Stage2
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc AspisBlitzRustClean
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.State.Runtime6
open AspisE2E.F16BoundCorollary AspisE2E.PoolLedgerRefinement

attribute [local instance] Classical.propDecidable


/-- Keep both collision terms and the true campaign envelope. No small
budget branch uses a unit-probability fallback before the final comparison. -/
def exactSoundCost (Q k : Nat) : ℚ :=
  6 * ((Q + (k+1)*1111 : Nat) : ℚ)^2 / (2:ℚ)^256 +
    BinCombinedMerkleCollision.kappa (Q + (k+1)*1111) +
    (Q:ℚ) * (9063 / (10000 * 2^105)) + (k:ℚ) * ((151 / 1000) / 2^100) +
    (k:ℚ) / 2^126 +
    (Q:ℚ) * (9063 / (10000 * 2^105)) + (k:ℚ) * ((151 / 1000) / 2^100) +
    BinCombinedMerkleCollision.kappa (Q + k*1111)

theorem rust_exact_sound
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤ exactSoundCost Q k := by
  by_cases hBox : ClaimsBoxOK
  · let X := (AspisRows40.Protocol.protocol D).extract
    rw [← rustCampaignMassF_callerFilter3_eq ContractReserve D d adv k g]
    have splitBound := rust_campaign_soundness_split_filter3_clean D X d ContractAny
      ContractReserve hBox adv k Q budget g
    have model := AspisRR.RoundKSC5.campaign_count_final D
      (AspisBlitzRustEmb.embed (paddedModelF callerFilter3 D d) adv (callerImage d))
      k Q (embed_reads_F callerFilter3 D d adv k Q budget)
    have cap := mul_le_mul_of_nonneg_left AspisNumeric.capMax_le_tight (Nat.cast_nonneg (α := ℚ) Q)
    have verifier : (k : ℚ) * AspisRowStarts40.verifierCharge40 ≤
        (k : ℚ) * ((151 / 1000 : ℚ) / (2 : ℚ) ^ 100) :=
      mul_le_mul_of_nonneg_left (by simpa only [div_div] using AspisNumeric.verifierCharge40_le)
        (Nat.cast_nonneg _)
    unfold exactSoundCost
    linarith only [splitBound, model, cap, verifier]
  · unfold AspisBlitzRustFinal.rustCampaignMass
    rw [rustCampaignMassF_eq_zero_of_not_claimsBoxOK hBox
          AspisBlitzRustConvW15.callerFilter2 D d adv k g]
    unfold exactSoundCost BinCombinedMerkleCollision.kappa
    positivity

open AspisE2E.PortH.Night
theorem badExtract_exact_on_superset
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (T : Finset Bytes) (sub : domV D d adv k ⊆ T) (g : Bytes → State) :
    campaignMass T g (BadExtractV D d adv k) ≤ exactSoundCost Q k := by
  let loss : (Bytes → State) → ℚ := fun H => mean
    (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (BadExtractV D d adv k H coins))
  unfold campaignMass
  simp only [extendWith_eq_ext]
  refine oracleDomain_bound sub loss g _ fun fallback => ?_
  have h := rust_exact_sound D d ContractAny ContractReserve adv k Q budget fallback
  rw [← campaignMass_eq_rustCampaignMass] at h
  simpa only [campaignMass, extendWith_eq_ext, loss] using h


#print axioms rust_exact_sound
#print axioms badExtract_exact_on_superset
end AspisE2E.CostK
