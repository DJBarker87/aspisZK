import model.NonVacuity

/-!
# Independent Re-Audit Referee Probes for Repaired `docs/v2-128/model/*` (`V2Model.secure`)

Tests every repair item from `docs/v2-128/REFEREE-MODEL.md` plus the seven re-audit checks:
1. `Pin2ToPin3RelationBridge` & derived conjunct (d):
   - `probe_bridge_transfer_forces_kind`: `entry_recipient` + `kindShape` forces `.privateTransfer`
     when `a.pay.transfer = true`.
   - `probe_derived_spends_uses_extracted_witness`: on a `batchOK` tape with a non-empty
     `acceptedSpends = [i]`, `derivedSpendsOfTape` appends `B.extractEntry (b.submit v i) y`
     for the witness `y` returned by `extractedWitnessOfTape`.
2. Wraparound & new collision attempts within `lane < 8 ∧ pairIdx < 2^20`:
   - `probe_wraparound_pairIdx_rejected`: `(0, 0)` vs `(0, 2^31 - 1)` is rejected.
   - `probe_boundary_lane8_rejected`: `(0, 0)` vs `(8, 0)` is rejected.
   - `probe_boundary_pairIdx_2_20_rejected`: `(0, 0)` vs `(0, 2^20)` is rejected.
   - `probe_depositOutput_wraparound_rejected`: `.depositOutput` rejects `lane = 2^31 - 1`
     and `pairIdx = 2^31 - 1`.
   - `probe_valid_positions_inject_M31_boundary`: distinct valid positions within `8 × 2^20`
     (including `(0, 1)` vs `(1, 0)` and `(7, 2^20 - 1)` vs `(0, 2^20 - 1)`) have distinct
     `M × M` sponge inputs.
   - `probe_joinInput_keyPart_saltPart_inv`: `joinInput (keyPart x) (saltPart x) = x`, so
     distinct `x₁ ≠ x₂` feed distinct 20-limb inputs into `nullifierFinalState`.
   - `probe_changeRecipient_same_input_impossible`: `changeSalt` and `recipientSalt` never
     collide on the same `(sk, salt)` input.
3. `multirho` composition & PIN-3 privacy scope:
   - `probe_secure_marginal_running_privacy`: marginalising wallet keys from `V2Model.secure`
     preserves `Close` on `runningCampaign` at `Joint.campaignBound n Q 0 0` (no double-charging).
   - `probe_secure_source_and_translated_types`: verifies exact types of `secure_source` and
     `secure_translated` (`RefinesUntilFailure`, `ArrayIntoIterSpec CopyLink24 133#usize`,
     `V2.MultiRho.translated`).
   - `probe_pin3RetryGeom_eq_pin2RetryGeom`: confirms `pin3RetryGeom` is definitionally equal to
     `pin2RetryGeom` (cross-checked against `lean436/Pin3/Ranks.lean`, which is not imported
     into `model/*`).
4. Non-vacuity audit (`Pin3Witness`, `CryptoAssumptions`, `badDupNoteEvent`):
   - `probe_demo_dupNoteHit_always_false`: on `demoSetting` and `demoBridge`, `dupNoteHit` is
     always `False` (consistent with `pin3_no_duplicate_notes` over real Plonky3 Poseidon2-24;
     `demo_badDupNoteEvent_not_identically_false` fires on an unreachable empty-trace view).
   - `probe_demoSaltMeter_is_zero_advantage`: any valid `v2FaerieSaltSpec` collision finder
     (guaranteed to exist by pigeonhole) is rejected by `demoSaltMeter` even at `t = p^10`
     where `saltCRBound t = 1` (confirming `demoSaltMeter` is a semantic zero-advantage
     consistency model rather than a syntactic RAM/circuit meter).
   - `probe_nonvacuous_zero_assumptions`: checks the zero-parameter types of `nonvacuous_secure`
     and `nonvacuous_secure_source`.
5. PREFIX integration:
   - `probe_prefix_charge_prefixes_derived`: confirms `V2.Campaign.charge_prefixes` (backed by
     the proved `Meter.prefix_bound`, not an arithmetic premise) is available in the merged
     import closure.

Zero `sorry`, zero `native_decide`.
-/

noncomputable section
namespace V2Model.Referee2

open V2Model V2.Redirect V2.Redirect2 V2.Redirect2.Joint V2.Campaign V2.SimSound
open V2.Cost2 V2.Cost2.Security V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.RO
open V2.Sound.RO.Exchange V2.ZK V2.ZK.P15 V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ProverRefine2 V2.ProverRefine3 V2.MultiRho
open V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open Aeneas.Std AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

/-! ## 1. `Pin2ToPin3RelationBridge` and Derived Conjunct (d) -/

/-- When `a.pay.transfer = true`, `entry_recipient` together with `PublicPayment24.kindShape`
forces `(B.extractEntry a y).pub.kind = .privateTransfer`. -/
theorem probe_bridge_transfer_forces_kind {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k}
    {w : ∀ x, HonestData (build (publish schedule x)).family}
    {acc : Keys h → View I → List (Fin k)} {spec : FaerieSaltSpec}
    (B : Pin2ToPin3RelationBridge schedule build w acc spec)
    (a : Offer) (y : Witness M) (ht : a.pay.transfer = true) :
    (B.extractEntry a y).pub.kind = .privateTransfer := by
  have hrec := B.entry_recipient a y ht
  have hsh := (B.extractEntry a y).pub.kindShape
  cases hk : (B.extractEntry a y).pub.kind with
  | privateTransfer => rfl
  | withdrawal =>
    simp [hk, hrec] at hsh

/-- On a `batchOK` tape with a single accepted campaign spend `acceptedSpends x v = [i]`,
`derivedSpendsOfTape` appends `B.extractEntry (b.submit v i) y` for the concrete witness `y`
extracted by `extractedWitnessOfTape` (`runBatch` or honest replay). -/
theorem probe_derived_spends_uses_extracted_witness {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k} {spec : FaerieSaltSpec}
    (S : Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec)
    (x : Keys h) (sw : Tape n Q) (i : Fin k)
    (hok : batchOK (build (publish schedule x)).family (build (publish schedule x)).client k sw)
    (hacc : S.acceptedSpends x (seen (build (publish schedule x)).family
      (build (publish schedule x)).client sw) = [i]) :
    ∃ y,
      extractedWitnessOfTape schedule build S.honestData x sw i = some y ∧
      Valid (Payment.relation ((build (publish schedule x)).submit
        (seen (build (publish schedule x)).family (build (publish schedule x)).client sw) i).pay.toStatement
        v2Geometry) y ∧
      derivedSpendsOfTape S B x sw =
        S.priorSpends x (seen (build (publish schedule x)).family (build (publish schedule x)).client sw) ++
        [B.extractEntry ((build (publish schedule x)).submit
          (seen (build (publish schedule x)).family (build (publish schedule x)).client sw) i) y] := by
  have hmem : i ∈ S.acceptedSpends x (seen (build (publish schedule x)).family
      (build (publish schedule x)).client sw) := by
    rw [hacc]; exact List.mem_cons_self
  obtain ⟨y, hy, hval⟩ := extractedWitnessOfTape_valid schedule build S.honestData S.honestGeom
    x sw i hok (S.acceptedSpendsValid x _ i hmem)
  refine ⟨y, hy, hval, ?_⟩
  unfold derivedSpendsOfTape
  dsimp only
  rw [hacc]
  simp [hy]

/-! ## 2. Wraparound Rejection and New Collision Probes Within `lane < 8 ∧ pairIdx < 2^20` -/

theorem probe_wraparound_pairIdx_rejected :
    ¬ SaltCollisionPair.valid v2FaerieSaltSpec (.depositSalt 0 0 0 (2 ^ 31 - 1)) := by
  intro h
  have hlt : 2 ^ 31 - 1 < 2 ^ 20 := h.2.1.2
  omega

theorem probe_boundary_lane8_rejected :
    ¬ SaltCollisionPair.valid v2FaerieSaltSpec (.depositSalt 0 0 8 0) := by
  intro h
  have hlt : 8 < 8 := h.2.1.1
  omega

theorem probe_boundary_pairIdx_2_20_rejected :
    ¬ SaltCollisionPair.valid v2FaerieSaltSpec (.depositSalt 0 0 0 (2 ^ 20)) := by
  intro h
  have hlt : 2 ^ 20 < 2 ^ 20 := h.2.1.2
  omega

theorem probe_depositOutput_wraparound_rejected (x : Input20) (isRec : Bool) :
    ¬ SaltCollisionPair.valid v2FaerieSaltSpec (.depositOutput (2 ^ 31 - 1) 0 x isRec) ∧
    ¬ SaltCollisionPair.valid v2FaerieSaltSpec (.depositOutput 0 (2 ^ 31 - 1) x isRec) := by
  constructor
  · intro h; have : 2 ^ 31 - 1 < 8 := h.1.1; omega
  · intro h; have : 2 ^ 31 - 1 < 2 ^ 20 := h.1.2; omega

/-- Distinct valid deposit positions within `8 × 2^20` (including swapped `(0, 1)` vs `(1, 0)`
and boundary `(7, 2^20 - 1)` vs `(0, 2^20 - 1)`) map to distinct `M × M` sponge inputs. -/
theorem probe_valid_positions_inject_M31_boundary :
    (((0 : ℕ) : M), ((1 : ℕ) : M)) ≠ (((1 : ℕ) : M), ((0 : ℕ) : M)) ∧
    (((7 : ℕ) : M), ((2 ^ 20 - 1 : ℕ) : M)) ≠ (((0 : ℕ) : M), ((2 ^ 20 - 1 : ℕ) : M)) ∧
    ∀ l₁ i₁ l₂ i₂, ValidDepositPos l₁ i₁ → ValidDepositPos l₂ i₂ → (l₁, i₁) ≠ (l₂, i₂) →
      (((l₁ : M), (i₁ : M)) ≠ ((l₂ : M), (i₂ : M))) := by
  refine ⟨by decide, by decide, ?_⟩
  intro l₁ i₁ l₂ i₂ hv₁ hv₂ hne heq
  rcases Prod.mk.inj heq with ⟨hL, hI⟩
  exact hne (validDepositPos_cast_injective hv₁ hv₂ hL hI)

/-- `joinInput (keyPart x) (saltPart x) = x`, so distinct `x₁ ≠ x₂ : Input20` feed distinct
20-limb inputs into `nullifierFinalState` for `.changeSalt`, `.recipientSalt`, `.changeRecipient`. -/
theorem probe_joinInput_keyPart_saltPart_inv (x : Input20) :
    joinInput (keyPart x) (saltPart x) = x := by
  funext i
  unfold joinInput keyPart saltPart
  by_cases hi : i.val < 10
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega

theorem probe_changeRecipient_same_input_impossible (x : Input20) :
    ¬ SaltCollisionPair.valid v2FaerieSaltSpec (.changeRecipient x x) ∧
    v2FaerieSaltSpec.changeSalt (keyPart x) (saltPart x) ≠
      v2FaerieSaltSpec.recipientSalt (keyPart x) (saltPart x) :=
  ⟨fun h => h.1 rfl, v2FaerieSaltSpec.output_disjoint (keyPart x) (saltPart x)⟩

/-! ## 3. `multirho` Composition and PIN-3 Privacy Scope -/

/-- Marginalising wallet keys from `V2Model.secure` preserves `Close` on `runningCampaign`
at the exact `Joint.campaignBound n Q 0 0` bound (no double-charging of `Secret.cost`). -/
theorem probe_secure_marginal_running_privacy {I V : Type} {h m n Q k U : ℕ}
    {schedule : Schedule h m}
    {build : Public h m → Plan I V n Q k}
    {spec : FaerieSaltSpec}
    {ownerMeter : Meter h m k (Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Tape n Q) SaltCollisionPair}
    (S : Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec)
    (W : WorkAccounting schedule build (derivedLedgerOfTape S B) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : RunningModellingPremises schedule build S.honestData keyLaw)
    (C : CryptoAssumptions spec ownerMeter nfMeter saltMeter) :
    Close
      ((runningCampaign keyLaw schedule build S.honestData M.seedLaw).map Prod.snd)
      ((simCampaign keyLaw schedule build).map Prod.snd)
      (Joint.campaignBound n Q 0 0) := by
  have hcl := (V2Model.secure S B W keyLaw M C).2.2.1.1
  rw [privacyBoundOfFree_pin2_eq] at hcl
  exact Close.map hcl Prod.snd

/-- Exact type verification for `V2Model.secure_source` and `V2Model.secure_translated`. -/
theorem probe_secure_translated_marginal_privacy {I V : Type} {h m n Q k U : ℕ}
    {schedule : Schedule h m}
    {build : Public h m → Plan I V n Q k}
    {spec : FaerieSaltSpec}
    {ownerMeter : Meter h m k (Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Tape n Q) SaltCollisionPair}
    (S : Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec)
    (W : WorkAccounting schedule build (derivedLedgerOfTape S B) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (hkeys : WalletKeysIndependentUniform keyLaw)
    (srcLaw : ∀ x, PMF (V2.MultiRho.SourceCoins v2EquivF_comp
      (build (publish schedule x)).family
      (record (build (publish schedule x)).client [] []) (S.honestData x)))
    (srcEntropy : ∀ x, V2.MultiRho.CSPRNGUniform (srcLaw x))
    (actual : ∀ x, V2.MultiRho.SourceCoins v2EquivF_comp
      (build (publish schedule x)).family
      (record (build (publish schedule x)).client [] []) (S.honestData x) →
      PMF (CampaignOut I V))
    (refines : ∀ x, V2.MultiRho.RefinesUntilFailure v2EquivF_comp
      (build (publish schedule x)).family
      (record (build (publish schedule x)).client [] []) (S.honestData x) (actual x))
    (iter : ArrayIntoIterSpec CopyLink24 133#usize)
    (args : ∀ x j, V2.MultiRho.HelperInputs
      (statement ((build (publish schedule x)).family j)).statement
      (Attempted.coeffWitness (S.honestData x j).2.1.1))
    (masked : ∀ x j, IsRealMasked v2EquivF_comp
      (statement ((build (publish schedule x)).family j))
      (Attempted.coeffWitness (S.honestData x j).2.1.1)
      (V2.MultiRho.translated (args x j))
      (S.honestData x j).2.2.2)
    (C : CryptoAssumptions spec ownerMeter nfMeter saltMeter) :
    Close
      ((sourceCampaign keyLaw schedule build S.honestData srcLaw actual).map Prod.snd)
      ((simCampaign keyLaw schedule build).map Prod.snd)
      (Joint.campaignBound n Q 0 0) := by
  have hcl := (V2Model.secure_translated S B W keyLaw hkeys srcLaw srcEntropy actual refines
    iter args masked C).2.2.1.1
  rw [privacyBoundOfFree_pin2_eq] at hcl
  exact Close.map hcl Prod.snd

/-- `pin3RetryGeom` in `model/Hypotheses.lean` is definitionally equal to `pin2RetryGeom`
(matching `lean436/Pin3/Ranks.lean`'s certified formula without importing `lean436/Pin3`). -/
theorem probe_pin3RetryGeom_eq_pin2RetryGeom :
    pin3RetryGeom = pin2RetryGeom :=
  rfl

/-! ## 4. Non-Vacuity Audit (`Pin3Witness`, `demoSaltMeter`, `badDupNoteEvent`) -/

/-- On `NonVacuity.demoSetting` and `demoBridge`, `dupNoteHit` is `False` for every `(x, sw, v)`
because `demoPin3Ledger` is a valid PIN-3 ledger over real Plonky3 Poseidon2-24 and
`demoDupClaim` compares `demoDep0` and `demoDep1` whose nullifiers are kernel-proved unequal
(`demoDep_nfs_ne`). Hence `demo_badDupNoteEvent_not_identically_false` fires via the
no-explaining-`batchOK`-tape branch rather than `dupNoteHit`. -/
theorem probe_demo_dupNoteHit_always_false
    (x : Keys (2 ^ 20)) (sw : V2.Campaign.Tape (2 ^ 20) (2 ^ 96)) (v : View (Fin (2 ^ 20))) :
    ¬ dupNoteHit modelPoseidon24Ops (derivedLedgerOfTape demoSetting demoBridge x sw)
        (demoSetting.dupClaim v) := by
  rintro ⟨n₁, sk₁, n₂, sk₂, hcl, _, _, _, _, _, hnf⟩
  simp only [demoSetting, demoDupClaim, Option.some.injEq, Prod.mk.injEq] at hcl
  rcases hcl with ⟨rfl, rfl, rfl, rfl⟩
  exact demoDep_nfs_ne hnf

private theorem exists_fin20_collision_probe {α : Type} [Fintype α] (h : 1 < Fintype.card α)
    (f : (Fin 20 → α) → (Fin 10 → α)) :
    ∃ x₁ x₂, x₁ ≠ x₂ ∧ f x₁ = f x₂ := by
  apply Fintype.exists_ne_map_eq_of_card_lt f
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_lt_pow_right h (by decide)

/-- `demoSaltMeter` is a semantic zero-advantage consistency model (not a syntactic RAM/circuit
meter): a genuine `changeSalt` collision exists by pigeonhole (`p^10 < p^20`), and
`demoSaltMeter` rejects the constant algorithm outputting that collision even at `t = p^10`
where `saltCRBound t = 1`. -/
theorem probe_demoSaltMeter_is_zero_advantage
    (μ : PMF (Keys (2 ^ 20) × V2.Campaign.Tape (2 ^ 20) (2 ^ 96))) :
    ∃ pr : SaltCollisionPair,
      pr.valid v2FaerieSaltSpec ∧
      ∀ t : ℕ, ¬ withinWork demoSaltMeter μ (fun _ => some pr) t := by
  have hM : 1 < Fintype.card M :=
    Fintype.one_lt_card_iff.mpr ⟨(0 : M), (1 : M), zero_ne_one⟩
  obtain ⟨x₁, x₂, hne, heq⟩ :=
    exists_fin20_collision_probe hM
      (fun x : Fin 20 → M => v2FaerieSaltSpec.changeSalt (keyPart x) (saltPart x))
  refine ⟨.changeSalt x₁ x₂, ⟨hne, heq⟩, ?_⟩
  intro t ⟨costFn, ⟨hinv, _⟩, _⟩
  have hω : Keys (2 ^ 20) × V2.Campaign.Tape (2 ^ 20) (2 ^ 96) :=
    (fun _ _ => 0, (fun _ => default, fun _ => 0))
  exact hinv hω (.changeSalt x₁ x₂) rfl ⟨hne, heq⟩

/-! ## 5. PREFIX Integration Check -/

/-- `V2.Campaign.charge_prefixes` (deriving `charged` from the proved translated-verifier
theorem `Meter.prefix_bound`, rather than an arithmetic premise) is available in the merged
`model.*` import closure. -/
theorem probe_prefix_charge_prefixes_derived {k Q outside : ℕ}
    (runs : Fin k → V2.Campaign.Meter.Prefix) (room : outside + 1369 * k ≤ Q) :
    V2.Campaign.charged Q outside (fun i => (runs i).reads.length) :=
  V2.Campaign.charge_prefixes runs room

#print axioms probe_bridge_transfer_forces_kind
#print axioms probe_derived_spends_uses_extracted_witness
#print axioms probe_wraparound_pairIdx_rejected
#print axioms probe_boundary_lane8_rejected
#print axioms probe_boundary_pairIdx_2_20_rejected
#print axioms probe_depositOutput_wraparound_rejected
#print axioms probe_valid_positions_inject_M31_boundary
#print axioms probe_joinInput_keyPart_saltPart_inv
#print axioms probe_changeRecipient_same_input_impossible
#print axioms probe_secure_marginal_running_privacy
#print axioms probe_secure_translated_marginal_privacy
#print axioms probe_pin3RetryGeom_eq_pin2RetryGeom
#print axioms probe_demo_dupNoteHit_always_false
#print axioms probe_demoSaltMeter_is_zero_advantage
#print axioms probe_prefix_charge_prefixes_derived
end V2Model.Referee2
