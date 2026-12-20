import E2ECostKArith
import E2EPoolCostF
import AspisBlitzRustCleanFinal

/-!
# E2ECostKBound — verifier soundness with its slack, discharged on the campaign space, and the
# conservation bound in one `k` (job cost-k, tasks 2 and 3)

1. `rust_campaign_soundness_slack`: the release unaided verifier campaign soundness, in the form that
   keeps the slack of `AspisE2E.Verifier.rust_campaign_soundness_strict_d4`:
   `rustCampaignMass D d adv k g ≤ epsSoundSlack Q k` for every `Q, k` (no `1 ≤ k` needed).
   Same hypotheses as `rust_campaign_soundness_strict_d4` (the two verifier contract rows and the
   adversary's query budget).
2. `campaignMass_eq_rustCampaignMass`: M-F1-7's `campaignMass` on `S = embDomainF callerFilter2 …`
   with `BadExtract = rustFails (campaignRunsV …)` IS M-F1-3's `rustCampaignMass` (the two
   `extendWith` copies are equal pointwise).  Hence H1a (`VerifierCampaignSoundnessStrictD4_HVZK`)
   is a theorem on this space (`verifierCampaignSoundness_discharged`), no longer a premise.
3. `e2e_conservation_one_k`: the M-F1-7 campaign conservation event (`¬ DebitsBacked ∨
   utxoConservationBad`) has mass `≤ e2eBoundSlack Q Q_P K` where `K` bounds both the verifier
   campaign length `kV` (M-F1-3) and the number `kP` of submitted Pool instructions (failure-aware
   account, M-F1-7); `e2e_conservation_D4` gives `≤ (Q + Q_P + K)/2^100` for all `Q, Q_P` and
   `1 ≤ K`, and `e2e_conservation_zero_query` gives `≤ 0.405 · 2^-100` at `(0, 0, 1)`.
-/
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

/-! ## 1. Verifier soundness with slack -/

theorem epsSoundSlack_nonneg (Q k : Nat) : 0 ≤ epsSoundSlack Q k := by
  unfold epsSoundSlack
  split_ifs <;> positivity

/-- Copy of the private `rustCampaignMass_le_one` of `E2EVerifierSoundness`. -/
theorem rustCampaignMass_le_one'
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

/-- Copy of the private `kappa_absorbed_le_linear` of `E2EVerifierSoundness`. -/
theorem kappa_absorbed_le_linear' (Q k : Nat) (hQ : Q ≤ 2 ^ 100) (hk : k ≤ 2 ^ 100) :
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

/-- **Verifier soundness with slack.**  Same statement as
`AspisE2E.Verifier.rust_campaign_soundness_strict_d4` with `epsSoundSlack Q k` in place of
`(Q + k)/2^100` (and without `1 ≤ k`).  The proof is the proof of `strict_d4` stopped before the
final absorption step. -/
theorem rust_campaign_soundness_slack
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤ epsSoundSlack Q k := by
  by_cases hBox : ClaimsBoxOK
  · let X := (AspisRows40.Protocol.protocol D).extract
    by_cases small : Q + k < 2 ^ 100
    · rw [epsSoundSlack_small small]
      rw [← rustCampaignMassF_callerFilter3_eq ContractReserve D d adv k g]
      have hQ : Q ≤ 2 ^ 100 := by omega
      have hkle : k ≤ 2 ^ 100 := by omega
      have hsplit := rust_campaign_soundness_split_filter3_clean D X d ContractAny
        ContractReserve hBox adv k Q budget g
      have hwin := AspisRR.RoundKSC5.campaign_bound_final D
        (AspisBlitzRustEmb.embed (paddedModelF callerFilter3 D d) adv (callerImage d))
        k Q hQ hkle (embed_reads_F callerFilter3 D d adv k Q budget)
      have hq0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
      have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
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
      have hkap := kappa_absorbed_le_linear' Q k hQ hkle
      have hrew : ((3 / 100 : ℚ) * Q + (152 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100 +
          (Q : ℚ) * ((3 / 100 : ℚ) / (2 : ℚ) ^ 100) +
          (k : ℚ) * ((151 / 1000 : ℚ) / (2 : ℚ) ^ 100) +
          ((1 / 1000 : ℚ) * Q + (1 / 1000 : ℚ) * k) / (2 : ℚ) ^ 100 =
          ((61 / 1000 : ℚ) * Q + (304 / 1000 : ℚ) * k + 1 / 10) / (2 : ℚ) ^ 100 := by ring
      linarith
    · rw [epsSoundSlack_big small]
      have h1 := rustCampaignMass_le_one' D d adv k g
      have h2' : (2 : ℚ) ^ 100 ≤ (Q : ℚ) + (k : ℚ) := by
        have : 2 ^ 100 ≤ Q + k := by omega
        exact_mod_cast this
      have h2 : (1 : ℚ) ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 := by
        rw [one_le_div (by positivity)]; exact h2'
      linarith
  · unfold AspisBlitzRustFinal.rustCampaignMass
    rw [rustCampaignMassF_eq_zero_of_not_claimsBoxOK hBox
          AspisBlitzRustConvW15.callerFilter2 D d adv k g]
    exact epsSoundSlack_nonneg Q k

/-! ## 2. The campaign space of M-F1-7 is the space of M-F1-3 -/

/-- M-F1-3's campaign runs (`AspisE2E.NativeJoin.campaignRuns`, restated without importing it). -/
def campaignRunsV (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State) :
    List (Submission Bytes State EntryContext Bool) :=
  shadow (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) (rustVerdict H) adv H k [] [] []

/-- M-F1-3's extraction failure event. -/
def BadExtractV (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) :
    (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop :=
  fun H coins => AspisBlitzRustEmb.rustFails D d (campaignRunsV D d adv k H) coins

/-- M-F1-3's sample domain. -/
abbrev domV (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) : Finset Bytes :=
  embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k

theorem extendWith_eq_ext (S : Finset Bytes) (h : {q // q ∈ S} → State) (g : Bytes → State) :
    AspisE2E.CampaignConservation.extendWith S h g = AspisRefine.Extension.extendWith S h g := by
  funext q
  unfold AspisE2E.CampaignConservation.extendWith AspisRefine.Extension.extendWith
  by_cases hq : q ∈ S
  · simp only [hq, _root_.dite_true]
  · simp only [hq, _root_.dite_false]

theorem campaignMass_eq_rustCampaignMass (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    campaignMass (domV D d adv k) g (BadExtractV D d adv k) =
      AspisBlitzRustFinal.rustCampaignMass D d adv k g := by
  unfold campaignMass AspisBlitzRustFinal.rustCampaignMass rustCampaignMassF BadExtractV campaignRunsV
  simp only [extendWith_eq_ext]

/-- **H1a discharged** (`VerifierCampaignSoundnessStrictD4_HVZK` was a named premise of the M-F1-7
campaign theorems). -/
theorem verifierCampaignSoundness_discharged
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    VerifierCampaignSoundnessStrictD4_HVZK (domV D d adv k) g (BadExtractV D d adv k) Q k := by
  unfold VerifierCampaignSoundnessStrictD4_HVZK
  rw [campaignMass_eq_rustCampaignMass]
  exact le_trans (rust_campaign_soundness_slack D d ContractAny ContractReserve adv k Q budget g)
    (epsSoundSlack_le_absorbed Q k hk)

/-- Slack form of the discharged H1a. -/
theorem verifierCampaignSoundness_slack
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    campaignMass (domV D d adv k) g (BadExtractV D d adv k) ≤ epsSoundSlack Q k := by
  rw [campaignMass_eq_rustCampaignMass]
  exact rust_campaign_soundness_slack D d ContractAny ContractReserve adv k Q budget g

theorem campaignMass_le_one (S : Finset Bytes) (g : Bytes → State)
    (E : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop) : campaignMass S g E ≤ 1 := by
  unfold campaignMass
  have h1 : mean (fun _ : {q // q ∈ S} → State => (1 : ℚ)) = 1 := mean_const 1
  rw [← h1]
  refine mean_mono fun h => ?_
  have h2 : mean (fun _ : GSConcreteByteDecoderBank.RawCoins => (1 : ℚ)) = 1 := mean_const 1
  rw [← h2]
  exact mean_mono fun coins => by unfold indicator; split_ifs <;> norm_num

/-! ## 3. Conservation in one `k`, with slack -/

/-- **Conservation bound in one `k`.**  `kV` is M-F1-3's campaign length (verifier executions),
`kP` the number of submitted Pool instructions (failure-aware account); `K` bounds both.  All other
hypotheses are those of `m_f1_7_campaign_conservation_relative`, with `S` and `BadExtract` fixed to
M-F1-3's domain and event (so H1a is not a hypothesis). -/
theorem e2e_conservation_one_k
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : AspisX2.PoolCellBytes)
    (cellLamports : AspisX2.PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes
      cellBytes cellLamports (initTx H) (rest H) (before H) (after H))
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hDebitsCovers : ∀ H coins, ¬ BadExtractV D d adv kV H coins → DebitsBacked H coins)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV)
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q_P kP Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) →
        collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage
        (projectF16Seq (hF16 H)) (extW H coins) →
        zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    campaignMass (domV D d adv kV) g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      e2eBoundSlack Q Q_P K := by
  have hRel := m_f1_7_campaign_conservation_relative_all (domV D d adv kV) g pool token system master
    masterBytes cellBytes cellLamports hChunks initTx rest before after hF15 hF16
    (BadExtractV D d adv kV) DebitsBacked extW hDebitsCovers hSpendCovers Q_P kP Q_P_tot hAcct
    collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero
  have hS := verifierCampaignSoundness_slack D d ContractAny ContractReserve adv kV Q budget g
  have hSK := epsSoundSlack_mono_k Q hkV hK
  have h2 := epsP2Coll_mono (Q1 := Q_P + 8064 * kP) (Q2 := Q_P + 8064 * K) (by omega)
  have h3 := epsZeroPreimage_mono (Q1 := Q_P + 8064 * kP) (Q2 := Q_P + 8064 * K) (by omega)
  unfold e2eBoundSlack
  linarith


/-! ## 4. D4 form, zero-query condition, and the trace bridge -/

/-- Any probability bounded by the slack bound is at most `(Q + Q_P + K)/2^100` (`1 ≤ K`):
in the regime `Q + K < 2^100`, `Q_P ≤ 2^100` by `e2eBoundSlack_le_D4`, otherwise the right side
is at least `1`. -/
theorem le_D4_of_le_slack {m : ℚ} (Q Q_P K : Nat) (hm1 : m ≤ 1) (hm : m ≤ e2eBoundSlack Q Q_P K)
    (hK : 1 ≤ K) : m ≤ ((Q : ℚ) + (Q_P : ℚ) + (K : ℚ)) / (2 : ℚ) ^ 100 := by
  by_cases hs : Q + K < 2 ^ 100 ∧ Q_P ≤ 2 ^ 100
  · exact le_trans hm (e2eBoundSlack_le_D4 Q Q_P K hs.1 hs.2 hK)
  · have hbig : 2 ^ 100 ≤ Q + Q_P + K := by
      rcases not_and_or.mp hs with h | h <;> omega
    have hbig' : (2 : ℚ) ^ 100 ≤ (Q : ℚ) + (Q_P : ℚ) + (K : ℚ) := by exact_mod_cast hbig
    have h1 : (1 : ℚ) ≤ ((Q : ℚ) + (Q_P : ℚ) + (K : ℚ)) / (2 : ℚ) ^ 100 := by
      rw [one_le_div (by positivity)]; exact hbig'
    linarith

/-- Zero-query condition: any probability bounded by the slack bound at `(0, 0, 1)` is at most
`0.405 · 2^-100 ≤ 2^-100`. -/
theorem le_zero_query_of_le_slack {m : ℚ} (hm : m ≤ e2eBoundSlack 0 0 1) :
    m ≤ (405 / 1000 : ℚ) / (2 : ℚ) ^ 100 ∧ m ≤ 1 / (2 : ℚ) ^ 100 :=
  ⟨le_trans hm e2eBoundSlack_zero_query, le_trans hm e2eBoundSlack_zero_query_le_2pow100⟩

/-- **D4 form of the conservation bound in one `k`**: for all `Q`, `Q_P` and `1 ≤ K`,
mass `≤ (Q + Q_P + K)/2^100`; at `(0, 0, 1)` this is `2^-100` (and the slack form gives
`0.405 · 2^-100`, `le_zero_query_of_le_slack`). -/
theorem e2e_conservation_D4
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (kV Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H kV [] [] ≤ Q)
    (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : AspisX2.PoolCellBytes)
    (cellLamports : AspisX2.PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes
      cellBytes cellLamports (initTx H) (rest H) (before H) (after H))
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hDebitsCovers : ∀ H coins, ¬ BadExtractV D d adv kV H coins → DebitsBacked H coins)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK (BadExtractV D d adv kV)
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q_P kP Q_P_tot : Nat)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P kP Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair (domV D d adv kV) g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) →
        collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair (domV D d adv kV) g) Q_P_tot
      epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage
        (projectF16Seq (hF16 H)) (extW H coins) →
        zeroPreFound (H, coins))
    (K : Nat) (hkV : kV ≤ K) (hkP : kP ≤ K) (hK : 1 ≤ K) :
    campaignMass (domV D d adv kV) g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      ((Q : ℚ) + (Q_P : ℚ) + (K : ℚ)) / (2 : ℚ) ^ 100 :=
  le_D4_of_le_slack Q Q_P K (campaignMass_le_one _ _ _)
    (e2e_conservation_one_k D d ContractAny ContractReserve adv kV Q budget g pool token system master masterBytes cellBytes
    cellLamports hChunks initTx rest before after hF15 hF16 DebitsBacked extW hDebitsCovers hSpendCovers
    Q_P kP Q_P_tot hAcct collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero K hkV hkP hK) hK

/-- The trace bridge: if M-F1-3's campaign length is at most the verifier executions of the
campaign trace and M-F1-7's `kP` at most its Pool instructions, both are at most the one `k`. -/
theorem one_k_of_trace (t : CampaignTrace) (hF : TraceFacts t) {kV kP : Nat}
    (hkV : kV ≤ kVerifier t) (hkP : kP ≤ kPool t) : kV ≤ kE2E t ∧ kP ≤ kE2E t :=
  ⟨le_trans hkV (kVerifier_le t hF), le_trans hkP (kPool_le t)⟩

#print axioms rust_campaign_soundness_slack
#print axioms campaignMass_eq_rustCampaignMass
#print axioms verifierCampaignSoundness_discharged
#print axioms e2e_conservation_one_k
#print axioms e2e_conservation_D4
#print axioms e2eBoundSlack_zero_query
#print axioms e2eBoundSlack_le_D4
#print axioms k_bridges
#print axioms AspisE2E.CampaignConservation.m_f1_7_campaign_conservation_unaided

end AspisE2E.CostK
