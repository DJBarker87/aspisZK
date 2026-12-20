import E2EPoolLedgerRefinement
import E2EExtractorCost
import E2EPoolCost
import E2EPoolCostF
import AspisV8R19.DuplexFrames
import AspisV8R19.SourceDuplexStep
import AspisV8R19.OracleResampling
import AspisV8R19.CausalFirstHitUnionBound
import GSConcreteByteDecoderBank
import BinCombinedMerkleCollision

/-!
# E2ECampaignConservation — M-F1-7 Phase C Campaign-Level Probability Assembly

Assembles the campaign-level UTXO value conservation theorem over the **EXACT SAME probability space
and extraction event** as M-F1-3 (`codex/e2e-f13-20261209` `871688573d4`:
`AspisE2E.NativeJoin.native_debits_backed_unaided`, `native_debits_backed_unaided_with_kappa`,
`AspisE2E.SplJoin.spl_debits_backed_unaided`, `spl_debits_backed_unaided_with_kappa`) —
**counting verifier soundness ONCE** across M-F1-3 and M-F1-7 (never twice):

$$\Pr_{(H, \mathrm{coins})}\!\big[\neg\mathrm{DebitsBacked}(H,\mathrm{coins}) \;\lor\;
  \mathrm{totalWithdrawn} + \mathrm{totalFees} + \mathrm{unspent} > \mathrm{totalDeposited}\big]
  \;\le\; \varepsilon_{\mathrm{sound}}(Q, k)
       + \varepsilon_{\mathrm{P2CR}}(Q_P + 8{,}064\,k)
       + \varepsilon_{\mathrm{zero}}(Q_P + 8{,}064\,k)$$

where:
- **Probability space (`campaignMass S g`)**: uniform SHA-256 random oracle on `h : {q // q ∈ S} → State`
  (extended by fallback `g : Bytes → State`, matching `AspisDigExtension.extendWith`) paired with
  uniform extractor randomness `coins : GSConcreteByteDecoderBank.RawCoins`, averaged via
  `AspisV8R19.OracleResampling.mean` and `AspisV8R19.CausalFirstHitUnionBound.indicator`.
  When `S = embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k`, `campaignMass S g` is
  **definitionally identical** to M-F1-3's `e2eNativeDebitsFailureMass`, `e2eSplDebitsFailureMass`,
  and `AspisBlitzRustFinal.rustCampaignMass`.
- **Soundness term (`ε_sound`, counted ONCE)**:
  - Absorbed form: `(Q + k) / 2^100 = (Q + k) · 2^-100`.
  - Unabsorbed form with `kappa`: `(Q + k) / 2^100 + kappa (Q + k * 1111) ≤ (1 + 2^-33) · (Q + k) · 2^-100`
    (for `Q, k ≤ 2^100`).
- **Adopted 3-primitive Poseidon2 CR term (`ε_P2CR = epsP2Coll`, owner adopted 9 Dec 2026)**:
  `epsP2Coll (Q_P + 8064 * k) ≤ (2^-20 · (Q_P + k)) · 2^-100` (for `Q_P, k ≤ 2^100`).
- **Separate ADOPTED zero-preimage term (`ε_zero = epsZeroPreimage`; owner, 9 Dec 2026 ~20:35 GMT, "Adopt now, remove later", retired in the Faerie Gold pin)**:
  `epsZeroPreimage (Q_P + 8064 * k) ≤ (2^-134 · (Q_P + k)) · 2^-100` (unconditional in `Q_P, k`).
- **Marker / double-spend term (`ε_marker = 0`)**:
  M-F1-5 (`PoolSeq4.pool_sequence_no_double_spend`, lifted unconditionally by
  `pool_nullifiers_nodup_refines`) proves `(ledgerNullifiers events).Nodup` deterministically on
  every oracle `H`; no marker collision term arises for conservation soundness.
- **Pool-side ledger refinement (`REFINE=PROVED`, `FP2=ADOPTED`)**:
  Discharged directly from M-F1-5 (`hF15`), M-F1-6 (`F16SequenceHyps` via
  `E2EF16BoundCorollary.checkpoint_tree_sequence_invariant_bound`), and ADOPTED
  `AspisContracts.CoreSliceIteratorModel.poolChunksM31_12` (18 Nov 2026, `OWNER-DECISIONS-20261118.md` §11).
- **"Waits for the HVZK root" named hypotheses** (all explicitly typed with exact references to
  M-F1-3 `871688573d4` and `docs/end-to-end/EXTRACTOR-COST.md` §7):
  1. `VerifierCampaignSoundnessStrictD4_HVZK` / `VerifierCampaignSoundnessWithKappa_HVZK`
  2. `SpendExtractionCoversTerminals_HVZK`
  3. `ExtractorPoseidon2QueryCostBound_HVZK`

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.CampaignConservation

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.State.Runtime6
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisR1
open AspisE2E.UtxoConservation AspisE2E.F16BoundCorollary AspisE2E.PoolLedgerRefinement

/-! ## 1. Exact M-F1-3 Probability Space (`extendWith`, `campaignMass`) -/

/-- Exact oracle extension matching `AspisRefine.Extension.extendWith` (`AspisDigExtension.lean:12`),
reproduced without importing the HVZK-dirty `AspisDigOracleDomain` cone. -/
def extendWith (S : Finset Bytes) (h : {q // q ∈ S} → State)
    (g : Bytes → State) (q : Bytes) : State :=
  if hq : q ∈ S then h ⟨q, hq⟩ else g q

/-- Exact M-F1-3 campaign probability measure over the uniform SHA-256 random oracle restricted to
`S : Finset Bytes` (extended by fallback `g : Bytes → State`) and uniform extractor coins
`coins : GSConcreteByteDecoderBank.RawCoins`.
Definitionally identical to `E2ENativeDebitsJoin.e2eNativeDebitsFailureMass`,
`E2ESplDebitsJoin.e2eSplDebitsFailureMass`, and `AspisBlitzRustFinal.rustCampaignMass` when
`S = embDomainF AspisBlitzRustConvW15.callerFilter2 D d adv k`. -/
def campaignMass (S : Finset Bytes) (g : Bytes → State)
    (E : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop) : ℚ :=
  mean (fun h : {q // q ∈ S} → State =>
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (E (extendWith S h g) coins)))

/-- Uncurried pair view of `campaignMass S g` on `Ω := (Bytes → State) × RawCoins`, for direct
instantiation of `Poseidon2CR3Bound` and `NoteCommitmentZeroPreimageBound`. -/
abbrev CampaignSample := (Bytes → State) × GSConcreteByteDecoderBank.RawCoins

def campaignMassPair (S : Finset Bytes) (g : Bytes → State)
    (E : CampaignSample → Prop) : ℚ :=
  campaignMass S g (fun H coins => E (H, coins))

private theorem mean_mono' {X : Type*} [Fintype X] {f g : X → ℚ}
    (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem mean_add' {X : Type*} [Fintype X] (f g : X → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

private theorem indicator_mono' {P Q : Prop} (h : P → Q) :
    indicator P ≤ indicator Q := by
  classical
  unfold indicator
  by_cases hp : P
  · simp [hp, h hp]
  · by_cases hq : Q <;> simp [hp, hq]

private theorem indicator_or_le' (P Q : Prop) :
    indicator (P ∨ Q) ≤ indicator P + indicator Q := by
  classical
  unfold indicator
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem campaignMass_mono (S : Finset Bytes) (g : Bytes → State)
    {E1 E2 : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop}
    (h : ∀ H coins, E1 H coins → E2 H coins) :
    campaignMass S g E1 ≤ campaignMass S g E2 := by
  unfold campaignMass
  exact mean_mono' fun hr => mean_mono' fun coins => indicator_mono' (h _ coins)

theorem campaignMass_union_le (S : Finset Bytes) (g : Bytes → State)
    (E1 E2 : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop) :
    campaignMass S g (fun H coins => E1 H coins ∨ E2 H coins) ≤
      campaignMass S g E1 + campaignMass S g E2 := by
  unfold campaignMass
  calc
    mean (fun hr : {q // q ∈ S} → State =>
        mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
          indicator (E1 (extendWith S hr g) coins ∨ E2 (extendWith S hr g) coins)))
      ≤ mean (fun hr : {q // q ∈ S} → State =>
          mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
            indicator (E1 (extendWith S hr g) coins) + indicator (E2 (extendWith S hr g) coins))) :=
        mean_mono' fun hr => mean_mono' fun coins => indicator_or_le' _ _
    _ = mean (fun hr : {q // q ∈ S} → State =>
          mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
            indicator (E1 (extendWith S hr g) coins)) +
          mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
            indicator (E2 (extendWith S hr g) coins))) := by
        apply mean_congr; intro hr; exact mean_add' _ _
    _ = campaignMass S g E1 + campaignMass S g E2 := mean_add' _ _

theorem campaignMassPair_subadditive (S : Finset Bytes) (g : Bytes → State) :
    ProbSubadditive (campaignMassPair S g) := by
  refine ⟨?_, ?_⟩
  · intro E1 E2 h
    exact campaignMass_mono S g (fun H coins h1 => h (H, coins) h1)
  · intro E1 E2
    exact campaignMass_union_le S g (fun H coins => E1 (H, coins)) (fun H coins => E2 (H, coins))

/-! ## 2. Named "Waits for the HVZK Root" Hypotheses (Exact References) -/

/-- **Waits for the HVZK root (Item H1a — Absorbed Soundness Bound)**:
Verifier campaign soundness bound `(Q + k) / 2^100` on M-F1-3's exact extraction failure event
`BadExtract` (`rustFails` on `codex/hvzk-pin-20261209` `e2463e06235`).
- Exact pin3 reference (`codex/e2e-f13-20261209` `871688573d4`):
  - `AspisE2E.Verifier.rust_campaign_soundness_strict_d4` (`proofs/end-to-end/E2EVerifierSoundness.lean`)
  - `AspisE2E.NativeJoin.native_debits_backed_unaided` (`proofs/end-to-end/E2ENativeDebitsJoin.lean:1750`)
  - `AspisE2E.SplJoin.spl_debits_backed_unaided` (`proofs/end-to-end/E2ESplDebitsJoin.lean:872`) -/
def VerifierCampaignSoundnessStrictD4_HVZK
    (S : Finset Bytes) (g : Bytes → State)
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (Q k : Nat) : Prop :=
  campaignMass S g BadExtract ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100

/-- **Waits for the HVZK root (Item H1b — Unabsorbed Soundness Bound with `kappa`)**:
Verifier campaign soundness bound `(Q + k) / 2^100 + kappa (Q + k * 1111)` on M-F1-3's exact
extraction failure event `BadExtract` (`rustFails` on `codex/hvzk-pin-20261209` `e2463e06235`).
- Exact pin3 reference (`codex/e2e-f13-20261209` `871688573d4`):
  - `AspisBlitzRustClean.rust_campaign_soundness_final` (`proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean:198-212`)
  - `AspisE2E.NativeJoin.native_debits_backed_unaided_with_kappa` (`proofs/end-to-end/E2ENativeDebitsJoin.lean:1785`)
  - `AspisE2E.SplJoin.spl_debits_backed_unaided_with_kappa` (`proofs/end-to-end/E2ESplDebitsJoin.lean:906`) -/
def VerifierCampaignSoundnessWithKappa_HVZK
    (S : Finset Bytes) (g : Bytes → State)
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (Q k : Nat) : Prop :=
  campaignMass S g BadExtract ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)

/-- **Waits for the HVZK root (Item H2 — M-F1-3 `hSpendValid` Extraction Coverage)**:
On every `(H, coins)` avoiding M-F1-3's extraction failure event `BadExtract H coins`
(`¬ rustFails H coins`), every `.terminal laneId pub` event in `events H` has a valid extracted
spend witness `w` satisfying `SpendRelationCore pub w` (`AspisR1.SpendRelation.Rspend` projected
to `E2EUtxoConservation.SpendRelationCore`).
- Exact pin3 reference (`codex/e2e-f13-20261209` `871688573d4`):
  - `AspisE2E.Verifier.not_rustFails_extracts_valid` (`proofs/end-to-end/E2EVerifierSoundness.lean`)
  - `AspisR1.GSByteJointSpendExtractor.returned_valid` (`proofs/foundations/core/GSByteJointSpendExtractor.lean:32-41`)
  - `AspisE2E.NativeJoin.oracle_step_backed_of_not_rustFails` (`E2ENativeDebitsJoin.lean:1403`)
  - `AspisE2E.SplJoin.oracle_spl_step_backed_of_not_rustFails` (`E2ESplDebitsJoin.lean`) -/
def SpendExtractionCoversTerminals_HVZK
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (events : (Bytes → State) → List LedgerEvent)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness) : Prop :=
  ∀ (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins),
    ¬ BadExtract H coins →
    ∀ (i : Nat) (hi : i < (events H).length) (laneId : Fin 8) (pub : R0P.Public M31),
      (events H)[i]'hi = .terminal laneId pub →
      ∃ w, extW H coins i = some w ∧ SpendRelationCore pub w

/-- **Item H3 — Poseidon2 query-cost bound (extractor term PROVED, Pool term PROVED; Phase E)**.
The conclusion `Q_P_tot ≤ Q_P + 8064 * k` (Phase D: `8081 * k` with an assumed `81` per Pool
transaction; Phase E: `64` per accepted Pool instruction, counted on the Aeneas Pool code) is derived from
`AspisE2E.PoolCost.QueryAccount.bound` (`E2EPoolCost.lean`, extractor term from `E2EExtractorCost.lean`): the extractor term is
the instrumented count of the real `GSByteJointSpendExtractor.extract` (`≤ 8000` per spend,
`extractP_snd_le_8000`), and the Pool term is the count of the counted mirror of the extracted Pool
code on each committed transaction (`PoolRun.count ≤ 64`, `E2EPoolCost.lean`).  The one modelling
hypothesis is the field `total_le` of the account (the reduction makes at most one oracle query per
permutation call executed by `A`, by the extractor and by the Pool). -/
def ExtractorPoseidon2QueryCostBound_HVZK (Q_P k Q_P_tot : Nat) : Prop :=
  Q_P_tot ≤ Q_P + 8064 * k

/-! ## 3. Monotonicity & Exact Per-Term `2^-100` Multiple Lemmas -/

theorem epsP2Coll_mono {Q1 Q2 : Nat} (h : Q1 ≤ Q2) :
    epsP2Coll Q1 ≤ epsP2Coll Q2 := by
  unfold epsP2Coll AspisE2E.MerkleForest.poseidon2BirthdayBound
  have hCast : (Q1 : ℚ) ≤ (Q2 : ℚ) := by exact_mod_cast h
  have hQ1 : (0 : ℚ) ≤ (Q1 : ℚ) := Nat.cast_nonneg _
  have hSq : (Q1 : ℚ) ^ 2 ≤ (Q2 : ℚ) ^ 2 := by nlinarith
  have hDen : (0 : ℚ) ≤ 2 * (AspisE2E.MerkleForest.poseidon2DigestCard : ℚ) := by positivity
  have hDiv := div_le_div_of_nonneg_right hSq hDen
  linarith

theorem epsZeroPreimage_mono {Q1 Q2 : Nat} (h : Q1 ≤ Q2) :
    epsZeroPreimage Q1 ≤ epsZeroPreimage Q2 := by
  unfold epsZeroPreimage poseidon2PreimageBound
  have hCast : (Q1 : ℚ) ≤ (Q2 : ℚ) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right hCast (by positivity)

/-- **Term 1a (`ε_sound`, absorbed)** as an exact multiple of `2^-100`:
`(Q + k) / 2^100 = (Q + k) · 2^-100`. -/
theorem epsSoundStrict_eq_2pow100 (Q k : Nat) :
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 =
      ((Q : ℚ) + (k : ℚ)) * (1 / (2 : ℚ) ^ 100) := by
  ring

/-- **Term 1b (`kappa (Q + k * 1111)` in unabsorbed `ε_sound`)** as an exact multiple of `2^-100`
when `Q ≤ 2^100` and `k ≤ 2^100`:
`kappa (Q + k * 1111) ≤ (2^-33 · (Q + k)) · 2^-100`. -/
theorem kappa_overhead_le_2pow100 (Q k : Nat) (hQ : Q ≤ 2 ^ 100) (hk : k ≤ 2 ^ 100) :
    BinCombinedMerkleCollision.kappa (Q + k * 1111) ≤
      ((1 / (2 : ℚ) ^ 33) * ((Q : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by
  unfold BinCombinedMerkleCollision.kappa
  let M : ℚ := ((Q + k * 1111 : Nat) : ℚ)
  have hMcast : M = (Q : ℚ) + 1111 * (k : ℚ) := by dsimp only [M]; push_cast; ring
  have hQle : (Q : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hQ
  have hKle : (k : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hk
  have hQnn : (0 : ℚ) ≤ (Q : ℚ) := Nat.cast_nonneg _
  have hKnn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
  have hMnn : (0 : ℚ) ≤ M := by rw [hMcast]; positivity
  have hM_le1 : M ≤ 1112 * (2 : ℚ) ^ 100 := by rw [hMcast]; linarith
  have hM_le2 : M ≤ 1111 * ((Q : ℚ) + (k : ℚ)) := by rw [hMcast]; linarith
  have hM_sq : M ^ 2 ≤ (1112 * (2 : ℚ) ^ 100) * (1111 * ((Q : ℚ) + (k : ℚ))) := by
    nlinarith
  have hConst : (6 : ℚ) * 1112 * 1111 ≤ (2 : ℚ) ^ 23 := by norm_num
  have hDen : (256 : ℚ) ^ 32 = (2 : ℚ) ^ 256 := by norm_num
  have hQk_nn : (0 : ℚ) ≤ (Q : ℚ) + (k : ℚ) := by positivity
  calc
    6 * M ^ 2 / (256 : ℚ) ^ 32
      = 6 * M ^ 2 / (2 : ℚ) ^ 256 := by rw [hDen]
    _ ≤ 6 * ((1112 * (2 : ℚ) ^ 100) * (1111 * ((Q : ℚ) + (k : ℚ)))) / (2 : ℚ) ^ 256 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith
    _ = ((6 * 1112 * 1111 : ℚ) * ((Q : ℚ) + (k : ℚ))) * (2 : ℚ) ^ 100 / (2 : ℚ) ^ 256 := by ring
    _ ≤ ((2 : ℚ) ^ 23 * ((Q : ℚ) + (k : ℚ))) * (2 : ℚ) ^ 100 / (2 : ℚ) ^ 256 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hMul := mul_le_mul_of_nonneg_right hConst hQk_nn
        exact mul_le_mul_of_nonneg_right hMul (by positivity)
    _ = ((1 / (2 : ℚ) ^ 33) * ((Q : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by ring

/-- **Term 2 (`ε_P2CR(Q_P + 8064·k)` = adopted `epsP2Coll (Q_P + 8064·k)`)** as an exact multiple
of `2^-100` when `Q_P ≤ 2^100` and `k ≤ 2^100`:
`epsP2Coll (Q_P + 8064 * k) ≤ (2^-20 · (Q_P + k)) · 2^-100`. -/
theorem epsP2Coll_with_extractor_overhead_le_2pow100 (Q_P k : Nat)
    (hQ : Q_P ≤ 2 ^ 100) (hk : k ≤ 2 ^ 100) :
    epsP2Coll (Q_P + 8064 * k) ≤
      ((1 / (2 : ℚ) ^ 20) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by
  have hFull := epsP2CR_with_extractor_overhead_le_2pow100 Q_P k hQ hk
  unfold epsP2CR at hFull
  have hm : epsP2Coll (Q_P + 8064 * k) ≤ epsP2Coll (Q_P + 8081 * k) :=
    epsP2Coll_mono (by omega)
  have hZeroNN : (0 : ℚ) ≤ epsZeroPreimage (Q_P + 8081 * k) := by
    unfold epsZeroPreimage poseidon2PreimageBound; positivity
  have hEq : (1 / (2 : ℚ) ^ 20) * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100) =
      ((1 / (2 : ℚ) ^ 20) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by ring
  linarith

/-- **Term 3 (`ε_zero(Q_P + 8064·k)` = separate ADOPTED `epsZeroPreimage (Q_P + 8064·k)`; owner 9 Dec 2026 ~20:35 GMT)** as an
exact multiple of `2^-100` (unconditional in `Q_P, k`):
`epsZeroPreimage (Q_P + 8064 * k) ≤ (2^-134 · (Q_P + k)) · 2^-100`. -/
theorem epsZero_with_extractor_overhead_as_2pow100 (Q_P k : Nat) :
    epsZeroPreimage (Q_P + 8064 * k) ≤
      ((1 / (2 : ℚ) ^ 134) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by
  have h := epsZeroPreimage_with_extractor_overhead_le_2pow100 Q_P k
  have hm : epsZeroPreimage (Q_P + 8064 * k) ≤ epsZeroPreimage (Q_P + 8081 * k) :=
    epsZeroPreimage_mono (by omega)
  have hEq : (1 / (2 : ℚ) ^ 134) * (((Q_P : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100) =
      ((1 / (2 : ℚ) ^ 134) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by ring
  linarith

/-! ## 4. Campaign-Level UTXO Conservation Theorems (Single Soundness Count with M-F1-3) -/

/-- The UTXO value conservation failure event at `(H, coins)` on projected Pool ledger `events H`:
`totalWithdrawn + totalFees + unspentValue > totalDeposited` (or with `unspentDistinctValue`). -/
def utxoConservationBad
    (events : (Bytes → State) → List LedgerEvent)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (H : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  totalWithdrawn (events H) + totalFees (events H) + unspentValue (events H) (extW H coins) >
    totalDeposited (events H) ∨
  totalWithdrawn (events H) + totalFees (events H) + unspentDistinctValue (events H) (extW H coins) >
    totalDeposited (events H)

/-- **Core Joint M-F1-3 + M-F1-7 Union Bound (`m_f1_7_campaign_conservation_relative`)**:
Over M-F1-3's exact probability space `campaignMass S g`, sharing ONE extraction failure event
`BadExtract` (`rustFails`) between M-F1-3 (`DebitsBacked`) and M-F1-7 (`SpendExtractionCoversTerminals_HVZK`),
with Pool-side refinement discharged directly from M-F1-5 (`hF15`, giving `ε_marker = 0`), M-F1-6
(`hF16`, via strengthened corollary `E2EF16BoundCorollary`), and ADOPTED `poolChunksM31_12`:

$$\Pr[\neg\mathrm{DebitsBacked} \;\lor\; \mathrm{utxoConservationBad}]
  \;\le\; \Pr[\mathrm{BadExtract}] + \mathrm{epsP2Coll}(Q_P + 8{,}064\,k) + \mathrm{epsZeroPreimage}(Q_P + 8{,}064\,k).$$

Verifier soundness (`BadExtract`) is counted **ONCE** for both M-F1-3 and M-F1-7. -/
theorem m_f1_7_campaign_conservation_relative
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    -- Adopted Rust core library row (18 Nov 2026, OWNER-DECISIONS-20261118.md §11):
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    -- Per-oracle committed Pool sequences:
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    -- Proved Pool-side M-F1-5 (deterministic → ε_marker = 0):
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    -- Proved Pool-side M-F1-6 (exact premises; REFINE items (a) & (b) closed):
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    -- Shared M-F1-3 extraction failure event & extracted spend witnesses:
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    -- M-F1-3 debit-backing covered by the SAME `¬ BadExtract` (no double-counting soundness):
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    -- Waits for HVZK root (Item H2): M-F1-3 extraction yields `SpendRelationCore` on `¬ BadExtract`:
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    -- Adversary & composed Poseidon2 query counts (Q_P adversary, k submissions, Q_P_tot reduction):
    (Q_P k Q_P_tot : Nat)
    -- Item H3 (Stage B1): extractor term PROVED on the real extractor (`E2EExtractorCost`); Pool term retained:
    (hAcct : AspisE2E.PoolCost.QueryAccount Q_P k Q_P_tot)
    -- Adopted 3-primitive Poseidon2 CR assumption (owner, 9 Dec 2026):
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    -- Separate ADOPTED zero-preimage hypothesis (owner, 9 Dec 2026 ~20:35 GMT: "Adopt now, remove later"):
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      campaignMass S g BadExtract +
      epsP2Coll (Q_P + 8064 * k) +
      epsZeroPreimage (Q_P + 8064 * k) := by
  have hCost : ExtractorPoseidon2QueryCostBound_HVZK Q_P k Q_P_tot := hAcct.bound
  have hSub : ∀ H coins,
      (¬ DebitsBacked H coins ∨
        utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) →
      (BadExtract H coins ∨ collFound (H, coins)) ∨ zeroPreFound (H, coins) := by
    intro H coins hBad
    by_cases hExt : BadExtract H coins
    · exact Or.inl (Or.inl hExt)
    · rcases hBad with hNoDeb | hConsBad
      · exact False.elim (hNoDeb (hDebitsCovers H coins hExt))
      · rcases pool_ledger_refinement_to_conservation hChunks (hF15 H) (hF16 H) (extW H coins)
            (hSpendCovers H coins hExt) with ⟨_, hLe1, hLe2, _⟩ | hColl | hZero
        · exfalso
          dsimp only [utxoConservationBad] at hConsBad
          rcases hConsBad with hGt1 | hGt2 <;> omega
        · exact Or.inl (Or.inr (hReduceColl H coins hColl))
        · exact Or.inr (hReduceZero H coins hZero)
  have h1 := campaignMass_mono S g hSub
  have h2 := campaignMass_union_le S g
    (fun H coins => BadExtract H coins ∨ collFound (H, coins))
    (fun H coins => zeroPreFound (H, coins))
  have h3 := campaignMass_union_le S g BadExtract (fun H coins => collFound (H, coins))
  have hCollLe : campaignMass S g (fun H coins => collFound (H, coins)) ≤ epsP2Coll (Q_P + 8064 * k) :=
    le_trans hP2Coll.2.2 (epsP2Coll_mono hCost)
  have hZeroLe : campaignMass S g (fun H coins => zeroPreFound (H, coins)) ≤ epsZeroPreimage (Q_P + 8064 * k) :=
    le_trans hZeroPre.2.2 (epsZeroPreimage_mono hCost)
  linarith

/-- **HEADLINE 1 — Campaign-Level M-F1-7 Theorem (Absorbed `ε_sound = (Q + k) / 2^100`)**:
Matches M-F1-3 `native_debits_backed_unaided` and `spl_debits_backed_unaided` on the SAME
probability space `campaignMass S g` and SAME extraction event `BadExtract` (`rustFails`),
counting soundness ONCE. -/
theorem m_f1_7_campaign_conservation_unaided
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q Q_P k Q_P_tot : Nat)
    -- Waits for HVZK root (Item H1a): absorbed M-F1-3 soundness bound `(Q + k) / 2^100`:
    (hSound : VerifierCampaignSoundnessStrictD4_HVZK S g BadExtract Q k)
    -- Item H3 (Stage B1): extractor term PROVED (`E2EExtractorCost`); Pool `≤ 81` per tx retained:
    (hAcct : AspisE2E.PoolCost.QueryAccount Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      epsP2Coll (Q_P + 8064 * k) +
      epsZeroPreimage (Q_P + 8064 * k) := by
  have hRel := m_f1_7_campaign_conservation_relative S g pool token system master masterBytes
    cellBytes cellLamports hChunks initTx rest before after hF15 hF16 BadExtract DebitsBacked
    extW hDebitsCovers hSpendCovers Q_P k Q_P_tot hAcct collFound hP2Coll hReduceColl
    zeroPreFound hZeroPre hReduceZero
  unfold VerifierCampaignSoundnessStrictD4_HVZK at hSound
  linarith [hRel, hSound]

/-- **HEADLINE 1 (`2^-100`-multiple form)**:
Shows EVERY term of `m_f1_7_campaign_conservation_unaided` explicitly as a multiple of `2^-100`
(for `Q_P ≤ 2^100, k ≤ 2^100`; `ε_marker = 0`):
- `ε_sound = (Q + k) · 2^-100`
- `ε_P2CR(Q_P + 8064k) ≤ (2^-20 · (Q_P + k)) · 2^-100`
- `ε_zero(Q_P + 8064k) ≤ (2^-134 · (Q_P + k)) · 2^-100` -/
theorem m_f1_7_campaign_conservation_unaided_2pow100
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q Q_P k Q_P_tot : Nat) (hQP : Q_P ≤ 2 ^ 100) (hk : k ≤ 2 ^ 100)
    (hSound : VerifierCampaignSoundnessStrictD4_HVZK S g BadExtract Q k)
    (hAcct : AspisE2E.PoolCost.QueryAccount Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      ((Q : ℚ) + (k : ℚ)) * (1 / (2 : ℚ) ^ 100) +
      ((1 / (2 : ℚ) ^ 20) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) +
      ((1 / (2 : ℚ) ^ 134) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by
  have hMain := m_f1_7_campaign_conservation_unaided S g pool token system master masterBytes
    cellBytes cellLamports hChunks initTx rest before after hF15 hF16 BadExtract DebitsBacked
    extW hDebitsCovers hSpendCovers Q Q_P k Q_P_tot hSound hAcct collFound hP2Coll hReduceColl
    zeroPreFound hZeroPre hReduceZero
  have hS := epsSoundStrict_eq_2pow100 Q k
  have hC := epsP2Coll_with_extractor_overhead_le_2pow100 Q_P k hQP hk
  have hZ := epsZero_with_extractor_overhead_as_2pow100 Q_P k
  linarith

/-- **HEADLINE 2 — Campaign-Level M-F1-7 Theorem (Unabsorbed `ε_sound = (Q + k)/2^100 + kappa(Q + 1111k)`)**:
Matches M-F1-3 `native_debits_backed_unaided_with_kappa` and `spl_debits_backed_unaided_with_kappa`
on the SAME probability space `campaignMass S g` and SAME extraction event `BadExtract` (`rustFails`),
counting soundness ONCE. -/
theorem m_f1_7_campaign_conservation_unaided_with_kappa
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q Q_P k Q_P_tot : Nat)
    -- Waits for HVZK root (Item H1b): unabsorbed M-F1-3 soundness bound with `kappa`:
    (hSound : VerifierCampaignSoundnessWithKappa_HVZK S g BadExtract Q k)
    -- Item H3 (Stage B1): extractor term PROVED (`E2EExtractorCost`); Pool `≤ 81` per tx retained:
    (hAcct : AspisE2E.PoolCost.QueryAccount Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      BinCombinedMerkleCollision.kappa (Q + k * 1111) +
      epsP2Coll (Q_P + 8064 * k) +
      epsZeroPreimage (Q_P + 8064 * k) := by
  have hRel := m_f1_7_campaign_conservation_relative S g pool token system master masterBytes
    cellBytes cellLamports hChunks initTx rest before after hF15 hF16 BadExtract DebitsBacked
    extW hDebitsCovers hSpendCovers Q_P k Q_P_tot hAcct collFound hP2Coll hReduceColl
    zeroPreFound hZeroPre hReduceZero
  unfold VerifierCampaignSoundnessWithKappa_HVZK at hSound
  linarith [hRel, hSound]

/-- **HEADLINE 2 (`2^-100`-multiple form)**:
Shows EVERY term of `m_f1_7_campaign_conservation_unaided_with_kappa` explicitly as a multiple of `2^-100`
(for `Q, Q_P, k ≤ 2^100`; `ε_marker = 0`):
- `ε_sound (with kappa) ≤ ((1 + 2^-33) · (Q + k)) · 2^-100`
- `ε_P2CR(Q_P + 8064k) ≤ (2^-20 · (Q_P + k)) · 2^-100`
- `ε_zero(Q_P + 8064k) ≤ (2^-134 · (Q_P + k)) · 2^-100` -/
theorem m_f1_7_campaign_conservation_unaided_with_kappa_2pow100
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q Q_P k Q_P_tot : Nat) (hQ : Q ≤ 2 ^ 100) (hQP : Q_P ≤ 2 ^ 100) (hk : k ≤ 2 ^ 100)
    (hSound : VerifierCampaignSoundnessWithKappa_HVZK S g BadExtract Q k)
    (hAcct : AspisE2E.PoolCost.QueryAccount Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      ((1 + 1 / (2 : ℚ) ^ 33) * ((Q : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) +
      ((1 / (2 : ℚ) ^ 20) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) +
      ((1 / (2 : ℚ) ^ 134) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by
  have hMain := m_f1_7_campaign_conservation_unaided_with_kappa S g pool token system master masterBytes
    cellBytes cellLamports hChunks initTx rest before after hF15 hF16 BadExtract DebitsBacked
    extW hDebitsCovers hSpendCovers Q Q_P k Q_P_tot hSound hAcct collFound hP2Coll hReduceColl
    zeroPreFound hZeroPre hReduceZero
  have hS := epsSoundStrict_eq_2pow100 Q k
  have hK := kappa_overhead_le_2pow100 Q k hQ hk
  have hC := epsP2Coll_with_extractor_overhead_le_2pow100 Q_P k hQP hk
  have hZ := epsZero_with_extractor_overhead_as_2pow100 Q_P k
  have hCombine : ((Q : ℚ) + (k : ℚ)) * (1 / (2 : ℚ) ^ 100) +
      ((1 / (2 : ℚ) ^ 33) * ((Q : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) =
      ((1 + 1 / (2 : ℚ) ^ 33) * ((Q : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by ring
  linarith

/-- **Standalone Pure-Conservation Corollary (Absorbed `ε_sound`)**:
Direct `Pr[totalWithdrawn + totalFees + unspent > totalDeposited]` form (`DebitsBacked := True`). -/
theorem m_f1_7_utxo_conservation_unaided
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q Q_P k Q_P_tot : Nat)
    (hSound : VerifierCampaignSoundnessStrictD4_HVZK S g BadExtract Q k)
    (hAcct : AspisE2E.PoolCost.QueryAccount Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (utxoConservationBad (fun H => projectF16Seq (hF16 H)) extW) ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      epsP2Coll (Q_P + 8064 * k) +
      epsZeroPreimage (Q_P + 8064 * k) := by
  have hJoint := m_f1_7_campaign_conservation_unaided S g pool token system master masterBytes
    cellBytes cellLamports hChunks initTx rest before after hF15 hF16 BadExtract
    (fun _ _ => True) extW (fun _ _ _ => trivial) hSpendCovers Q Q_P k Q_P_tot hSound hAcct
    collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero
  exact le_trans (campaignMass_mono S g (fun _ _ h => Or.inr h)) hJoint

/-! ## Failure-aware `QueryAccountAll` variants (`E2EPoolCostF`) -/

/-- **Core Joint M-F1-3 + M-F1-7 Union Bound (`m_f1_7_campaign_conservation_relative_all`)**:
Over M-F1-3's exact probability space `campaignMass S g`, sharing ONE extraction failure event
`BadExtract` (`rustFails`) between M-F1-3 (`DebitsBacked`) and M-F1-7 (`SpendExtractionCoversTerminals_HVZK`),
with Pool-side refinement discharged directly from M-F1-5 (`hF15`, giving `ε_marker = 0`), M-F1-6
(`hF16`, via strengthened corollary `E2EF16BoundCorollary`), and ADOPTED `poolChunksM31_12`:

$$\Pr[\neg\mathrm{DebitsBacked} \;\lor\; \mathrm{utxoConservationBad}]
  \;\le\; \Pr[\mathrm{BadExtract}] + \mathrm{epsP2Coll}(Q_P + 8{,}064\,k) + \mathrm{epsZeroPreimage}(Q_P + 8{,}064\,k).$$

Verifier soundness (`BadExtract`) is counted **ONCE** for both M-F1-3 and M-F1-7. -/
theorem m_f1_7_campaign_conservation_relative_all
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    -- Adopted Rust core library row (18 Nov 2026, OWNER-DECISIONS-20261118.md §11):
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    -- Per-oracle committed Pool sequences:
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    -- Proved Pool-side M-F1-5 (deterministic → ε_marker = 0):
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    -- Proved Pool-side M-F1-6 (exact premises; REFINE items (a) & (b) closed):
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    -- Shared M-F1-3 extraction failure event & extracted spend witnesses:
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    -- M-F1-3 debit-backing covered by the SAME `¬ BadExtract` (no double-counting soundness):
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    -- Waits for HVZK root (Item H2): M-F1-3 extraction yields `SpendRelationCore` on `¬ BadExtract`:
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    -- Adversary & composed Poseidon2 query counts (Q_P adversary, k submissions, Q_P_tot reduction):
    (Q_P k Q_P_tot : Nat)
    -- Item H3: extractor term PROVED (`E2EExtractorCost`); Pool term PROVED on every outcome of every
    -- submitted Pool instruction, accepted or not (`E2EPoolCostF`, job cost-k T09):
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P k Q_P_tot)
    -- Adopted 3-primitive Poseidon2 CR assumption (owner, 9 Dec 2026):
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    -- Separate ADOPTED zero-preimage hypothesis (owner, 9 Dec 2026 ~20:35 GMT: "Adopt now, remove later"):
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      campaignMass S g BadExtract +
      epsP2Coll (Q_P + 8064 * k) +
      epsZeroPreimage (Q_P + 8064 * k) := by
  have hCost : ExtractorPoseidon2QueryCostBound_HVZK Q_P k Q_P_tot := hAcct.bound hChunks
  have hSub : ∀ H coins,
      (¬ DebitsBacked H coins ∨
        utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) →
      (BadExtract H coins ∨ collFound (H, coins)) ∨ zeroPreFound (H, coins) := by
    intro H coins hBad
    by_cases hExt : BadExtract H coins
    · exact Or.inl (Or.inl hExt)
    · rcases hBad with hNoDeb | hConsBad
      · exact False.elim (hNoDeb (hDebitsCovers H coins hExt))
      · rcases pool_ledger_refinement_to_conservation hChunks (hF15 H) (hF16 H) (extW H coins)
            (hSpendCovers H coins hExt) with ⟨_, hLe1, hLe2, _⟩ | hColl | hZero
        · exfalso
          dsimp only [utxoConservationBad] at hConsBad
          rcases hConsBad with hGt1 | hGt2 <;> omega
        · exact Or.inl (Or.inr (hReduceColl H coins hColl))
        · exact Or.inr (hReduceZero H coins hZero)
  have h1 := campaignMass_mono S g hSub
  have h2 := campaignMass_union_le S g
    (fun H coins => BadExtract H coins ∨ collFound (H, coins))
    (fun H coins => zeroPreFound (H, coins))
  have h3 := campaignMass_union_le S g BadExtract (fun H coins => collFound (H, coins))
  have hCollLe : campaignMass S g (fun H coins => collFound (H, coins)) ≤ epsP2Coll (Q_P + 8064 * k) :=
    le_trans hP2Coll.2.2 (epsP2Coll_mono hCost)
  have hZeroLe : campaignMass S g (fun H coins => zeroPreFound (H, coins)) ≤ epsZeroPreimage (Q_P + 8064 * k) :=
    le_trans hZeroPre.2.2 (epsZeroPreimage_mono hCost)
  linarith

/-- **HEADLINE 1 — Campaign-Level M-F1-7 Theorem (Absorbed `ε_sound = (Q + k) / 2^100`)**:
Matches M-F1-3 `native_debits_backed_unaided` and `spl_debits_backed_unaided` on the SAME
probability space `campaignMass S g` and SAME extraction event `BadExtract` (`rustFails`),
counting soundness ONCE. -/
theorem m_f1_7_campaign_conservation_unaided_all
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q Q_P k Q_P_tot : Nat)
    -- Waits for HVZK root (Item H1a): absorbed M-F1-3 soundness bound `(Q + k) / 2^100`:
    (hSound : VerifierCampaignSoundnessStrictD4_HVZK S g BadExtract Q k)
    -- Item H3: extractor term PROVED (`E2EExtractorCost`); Pool term `≤ 64` per submitted instruction,
    -- every outcome (`E2EPoolCostF`, job cost-k T09):
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      epsP2Coll (Q_P + 8064 * k) +
      epsZeroPreimage (Q_P + 8064 * k) := by
  have hRel := m_f1_7_campaign_conservation_relative_all S g pool token system master masterBytes
    cellBytes cellLamports hChunks initTx rest before after hF15 hF16 BadExtract DebitsBacked
    extW hDebitsCovers hSpendCovers Q_P k Q_P_tot hAcct collFound hP2Coll hReduceColl
    zeroPreFound hZeroPre hReduceZero
  unfold VerifierCampaignSoundnessStrictD4_HVZK at hSound
  linarith [hRel, hSound]

/-- **HEADLINE 1 (`2^-100`-multiple form)**:
Shows EVERY term of `m_f1_7_campaign_conservation_unaided_all` explicitly as a multiple of `2^-100`
(for `Q_P ≤ 2^100, k ≤ 2^100`; `ε_marker = 0`):
- `ε_sound = (Q + k) · 2^-100`
- `ε_P2CR(Q_P + 8064k) ≤ (2^-20 · (Q_P + k)) · 2^-100`
- `ε_zero(Q_P + 8064k) ≤ (2^-134 · (Q_P + k)) · 2^-100` -/
theorem m_f1_7_campaign_conservation_unaided_2pow100_all
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q Q_P k Q_P_tot : Nat) (hQP : Q_P ≤ 2 ^ 100) (hk : k ≤ 2 ^ 100)
    (hSound : VerifierCampaignSoundnessStrictD4_HVZK S g BadExtract Q k)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      ((Q : ℚ) + (k : ℚ)) * (1 / (2 : ℚ) ^ 100) +
      ((1 / (2 : ℚ) ^ 20) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) +
      ((1 / (2 : ℚ) ^ 134) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by
  have hMain := m_f1_7_campaign_conservation_unaided_all S g pool token system master masterBytes
    cellBytes cellLamports hChunks initTx rest before after hF15 hF16 BadExtract DebitsBacked
    extW hDebitsCovers hSpendCovers Q Q_P k Q_P_tot hSound hAcct collFound hP2Coll hReduceColl
    zeroPreFound hZeroPre hReduceZero
  have hS := epsSoundStrict_eq_2pow100 Q k
  have hC := epsP2Coll_with_extractor_overhead_le_2pow100 Q_P k hQP hk
  have hZ := epsZero_with_extractor_overhead_as_2pow100 Q_P k
  linarith

/-- **HEADLINE 2 — Campaign-Level M-F1-7 Theorem (Unabsorbed `ε_sound = (Q + k)/2^100 + kappa(Q + 1111k)`)**:
Matches M-F1-3 `native_debits_backed_unaided_with_kappa` and `spl_debits_backed_unaided_with_kappa`
on the SAME probability space `campaignMass S g` and SAME extraction event `BadExtract` (`rustFails`),
counting soundness ONCE. -/
theorem m_f1_7_campaign_conservation_unaided_with_kappa_all
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q Q_P k Q_P_tot : Nat)
    -- Waits for HVZK root (Item H1b): unabsorbed M-F1-3 soundness bound with `kappa`:
    (hSound : VerifierCampaignSoundnessWithKappa_HVZK S g BadExtract Q k)
    -- Item H3: extractor term PROVED (`E2EExtractorCost`); Pool term `≤ 64` per submitted instruction,
    -- every outcome (`E2EPoolCostF`, job cost-k T09):
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      BinCombinedMerkleCollision.kappa (Q + k * 1111) +
      epsP2Coll (Q_P + 8064 * k) +
      epsZeroPreimage (Q_P + 8064 * k) := by
  have hRel := m_f1_7_campaign_conservation_relative_all S g pool token system master masterBytes
    cellBytes cellLamports hChunks initTx rest before after hF15 hF16 BadExtract DebitsBacked
    extW hDebitsCovers hSpendCovers Q_P k Q_P_tot hAcct collFound hP2Coll hReduceColl
    zeroPreFound hZeroPre hReduceZero
  unfold VerifierCampaignSoundnessWithKappa_HVZK at hSound
  linarith [hRel, hSound]

/-- **HEADLINE 2 (`2^-100`-multiple form)**:
Shows EVERY term of `m_f1_7_campaign_conservation_unaided_with_kappa_all` explicitly as a multiple of `2^-100`
(for `Q, Q_P, k ≤ 2^100`; `ε_marker = 0`):
- `ε_sound (with kappa) ≤ ((1 + 2^-33) · (Q + k)) · 2^-100`
- `ε_P2CR(Q_P + 8064k) ≤ (2^-20 · (Q_P + k)) · 2^-100`
- `ε_zero(Q_P + 8064k) ≤ (2^-134 · (Q_P + k)) · 2^-100` -/
theorem m_f1_7_campaign_conservation_unaided_with_kappa_2pow100_all
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (DebitsBacked : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hDebitsCovers : ∀ H coins, ¬ BadExtract H coins → DebitsBacked H coins)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q Q_P k Q_P_tot : Nat) (hQ : Q ≤ 2 ^ 100) (hQP : Q_P ≤ 2 ^ 100) (hk : k ≤ 2 ^ 100)
    (hSound : VerifierCampaignSoundnessWithKappa_HVZK S g BadExtract Q k)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (fun H coins =>
      ¬ DebitsBacked H coins ∨
      utxoConservationBad (fun H' => projectF16Seq (hF16 H')) extW H coins) ≤
      ((1 + 1 / (2 : ℚ) ^ 33) * ((Q : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) +
      ((1 / (2 : ℚ) ^ 20) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) +
      ((1 / (2 : ℚ) ^ 134) * ((Q_P : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by
  have hMain := m_f1_7_campaign_conservation_unaided_with_kappa_all S g pool token system master masterBytes
    cellBytes cellLamports hChunks initTx rest before after hF15 hF16 BadExtract DebitsBacked
    extW hDebitsCovers hSpendCovers Q Q_P k Q_P_tot hSound hAcct collFound hP2Coll hReduceColl
    zeroPreFound hZeroPre hReduceZero
  have hS := epsSoundStrict_eq_2pow100 Q k
  have hK := kappa_overhead_le_2pow100 Q k hQ hk
  have hC := epsP2Coll_with_extractor_overhead_le_2pow100 Q_P k hQP hk
  have hZ := epsZero_with_extractor_overhead_as_2pow100 Q_P k
  have hCombine : ((Q : ℚ) + (k : ℚ)) * (1 / (2 : ℚ) ^ 100) +
      ((1 / (2 : ℚ) ^ 33) * ((Q : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) =
      ((1 + 1 / (2 : ℚ) ^ 33) * ((Q : ℚ) + (k : ℚ))) * (1 / (2 : ℚ) ^ 100) := by ring
  linarith

/-- **Standalone Pure-Conservation Corollary (Absorbed `ε_sound`)**:
Direct `Pr[totalWithdrawn + totalFees + unspent > totalDeposited]` form (`DebitsBacked := True`). -/
theorem m_f1_7_utxo_conservation_unaided_all
    (S : Finset Bytes) (g : Bytes → State)
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (hChunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (initTx : (Bytes → State) → ObservedTransaction13)
    (rest : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → PhysicalAccountState)
    (hF15 : ∀ H, (committedNullifiers pool (initTx H :: rest H)).Nodup)
    (hF16 : ∀ H, F16SequenceHyps pool token system master masterBytes cellBytes cellLamports
      (initTx H) (rest H) (before H) (after H))
    (BadExtract : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (extW : (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Nat → Option SpendWitness)
    (hSpendCovers : SpendExtractionCoversTerminals_HVZK BadExtract
      (fun H => projectF16Seq (hF16 H)) extW)
    (Q Q_P k Q_P_tot : Nat)
    (hSound : VerifierCampaignSoundnessStrictD4_HVZK S g BadExtract Q k)
    (hAcct : AspisE2E.PoolCostF.QueryAccountAll Q_P k Q_P_tot)
    (collFound : CampaignSample → Prop)
    (hP2Coll : Poseidon2CR3Bound (campaignMassPair S g) Q_P_tot epsP2Coll collFound)
    (hReduceColl : ∀ H coins,
      SeqPoseidon2Collision (projectF16Seq (hF16 H)) (extW H coins) → collFound (H, coins))
    (zeroPreFound : CampaignSample → Prop)
    (hZeroPre : NoteCommitmentZeroPreimageBound (campaignMassPair S g) Q_P_tot epsZeroPreimage zeroPreFound)
    (hReduceZero : ∀ H coins,
      SeqNoteCommitmentZeroPreimage (projectF16Seq (hF16 H)) (extW H coins) → zeroPreFound (H, coins)) :
    campaignMass S g (utxoConservationBad (fun H => projectF16Seq (hF16 H)) extW) ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 +
      epsP2Coll (Q_P + 8064 * k) +
      epsZeroPreimage (Q_P + 8064 * k) := by
  have hJoint := m_f1_7_campaign_conservation_unaided_all S g pool token system master masterBytes
    cellBytes cellLamports hChunks initTx rest before after hF15 hF16 BadExtract
    (fun _ _ => True) extW (fun _ _ _ => trivial) hSpendCovers Q Q_P k Q_P_tot hSound hAcct
    collFound hP2Coll hReduceColl zeroPreFound hZeroPre hReduceZero
  exact le_trans (campaignMass_mono S g (fun _ _ h => Or.inr h)) hJoint

#print axioms campaignMass_mono
#print axioms campaignMass_union_le
#print axioms campaignMassPair_subadditive
#print axioms epsP2Coll_mono
#print axioms epsZeroPreimage_mono
#print axioms epsSoundStrict_eq_2pow100
#print axioms kappa_overhead_le_2pow100
#print axioms epsP2Coll_with_extractor_overhead_le_2pow100
#print axioms epsZero_with_extractor_overhead_as_2pow100
#print axioms m_f1_7_campaign_conservation_relative
#print axioms m_f1_7_campaign_conservation_unaided
#print axioms m_f1_7_campaign_conservation_unaided_2pow100
#print axioms m_f1_7_campaign_conservation_unaided_with_kappa
#print axioms m_f1_7_campaign_conservation_unaided_with_kappa_2pow100
#print axioms m_f1_7_utxo_conservation_unaided
#print axioms m_f1_7_campaign_conservation_relative_all
#print axioms m_f1_7_campaign_conservation_unaided_all
#print axioms m_f1_7_campaign_conservation_unaided_2pow100_all
#print axioms m_f1_7_campaign_conservation_unaided_with_kappa_all
#print axioms m_f1_7_campaign_conservation_unaided_with_kappa_2pow100_all
#print axioms m_f1_7_utxo_conservation_unaided_all

end AspisE2E.CampaignConservation
end
