import model5.Instance

/-!
# Verification Probes for `V2Model.Model5`

Independent self-checks covering every obligation from `REFEREE-MODEL4.md`:
1. Marginal privacy for `secure`, `secure_source`, and `secure_translated` (upgrading
   `ModelProbe2.lean:241` with ZERO `Pin2ToPin3RelationBridge`, ZERO `ArrayIntoIterSpec`,
   and ZERO `Faerie.LocalSteps`) against BOTH the witness-independent abort-matched
   simulator `simCampaign5` (`pin3PrivacyBound n Q 0 0`) and the unconditional
   non-aborting simulator `simCampaign5NoAbort` (`pin3PrivacyBound n Q 0 0 + q`).
2. Public-only dependence of `sentinelGood` on `publishPin3` (confirming `simCampaign5`
   uses no secret witness).
3. Compatibility with `probe_sentinel_zero_unsat`: row-1019 zero-lane-9 traces remain
   unsatisfiable while `sentinelGood` makes the `n >= 1` uniform-key interface inhabitable.
4. Real `n = 1, Q = 1287` frozen `5406a314` non-vacuity summary with non-empty
   `acceptedSpends = [0]`, kernel-proved acceptance, and exact numerical bounds.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5.Probe

open V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.IOP.Payment
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.SimSound3
open V2Model V2Model.Withdrawal V2Model.Model5 V2Model.Model5.ParametricWithdrawal
open V2Model.Model5.Replay V2Model.Model5.Instance
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Marginal privacy of `V2Model.Model5.secure` under both simulators. -/
theorem probe_model5_running_marginal {I V : Type} {h m n Q k U : ℕ}
    {d : Pin3Schedule h m}
    {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    {ownerMeter : MeterPin3 h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair}
    (S : Setting5 d goodKey build)
    (W : WorkAccounting5 d build (derivedLedgerOfTape5 S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : RunningModellingPremises5 d goodKey build S.honestData keyLaw)
    (C : CryptoAssumptions5 v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    Close ((runningCampaign5 keyLaw d goodKey build S.honestData M.seedLaw).map Prod.snd)
      ((simCampaign5 keyLaw d goodKey build).map Prod.snd)
      (Joint.campaignBound n Q 0 0) ∧
    Close ((runningCampaign5 keyLaw d goodKey build S.honestData M.seedLaw).map Prod.snd)
      ((simCampaign5NoAbort keyLaw d build).map Prod.snd)
      (Joint.campaignBound n Q 0 0 + sentinelAbortMass keyLaw goodKey) := by
  have h := (V2Model.Model5.secure S W keyLaw M C).2.2.1
  rw [← Live.pin3PrivacyBound_eq]
  exact ⟨Close.map h.1 Prod.snd, Close.map h.2 Prod.snd⟩

/-- Marginal privacy of `V2Model.Model5.secure_source` under both simulators. -/
theorem probe_model5_source_marginal {I V : Type} {h m n Q k U : ℕ}
    {d : Pin3Schedule h m}
    {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    {ownerMeter : MeterPin3 h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair}
    (S : Setting5 d goodKey build)
    (W : WorkAccounting5 d build (derivedLedgerOfTape5 S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : SourceModellingPremises5 d goodKey build S.honestData keyLaw)
    (C : CryptoAssumptions5 v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    Close ((sourceCampaign5 keyLaw d goodKey build S.honestData M.srcLaw M.actual).map Prod.snd)
      ((simCampaign5 keyLaw d goodKey build).map Prod.snd)
      (Joint.campaignBound n Q 0 0) ∧
    Close ((sourceCampaign5 keyLaw d goodKey build S.honestData M.srcLaw M.actual).map Prod.snd)
      ((simCampaign5NoAbort keyLaw d build).map Prod.snd)
      (Joint.campaignBound n Q 0 0 + sentinelAbortMass keyLaw goodKey) := by
  have h := (V2Model.Model5.secure_source S W keyLaw M C).2.2.1
  rw [← Live.pin3PrivacyBound_eq]
  exact ⟨Close.map h.1 Prod.snd, Close.map h.2 Prod.snd⟩

/-- Upgrades `ModelProbe2.lean:241` (`probe_secure_translated_marginal_privacy`) to
`V2Model.Model5.secure_translated`: ZERO `Pin2ToPin3RelationBridge`, ZERO `ArrayIntoIterSpec`,
and ZERO `Faerie.LocalSteps`. -/
theorem probe_model5_translated_marginal {I V : Type} {h m n Q k U : ℕ}
    {d : Pin3Schedule h m}
    {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    {ownerMeter : MeterPin3 h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair}
    (S : Setting5 d goodKey build)
    (W : WorkAccounting5 d build (derivedLedgerOfTape5 S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (hkeys : WalletKeysIndependentUniform keyLaw)
    (srcLaw : ∀ x (hx : goodKey x), PMF (V2.MultiRho3.SourceCoins v2EquivF_comp
      (build (publishPin3 d x)).family
      (record (build (publishPin3 d x)).client [] []) (S.honestData x hx)))
    (srcEntropy : ∀ x (hx : goodKey x), V2.MultiRho3.CSPRNGUniform (srcLaw x hx))
    (actual : ∀ x (hx : goodKey x), V2.MultiRho3.SourceCoins v2EquivF_comp
      (build (publishPin3 d x)).family
      (record (build (publishPin3 d x)).client [] []) (S.honestData x hx) →
      PMF (Live.CampaignOut I V))
    (refines : ∀ x (hx : goodKey x), V2.MultiRho3.RefinesUntilFailure v2EquivF_comp
      (build (publishPin3 d x)).family
      (record (build (publishPin3 d x)).client [] []) (S.honestData x hx) (actual x hx))
    (args : ∀ x (hx : goodKey x) j, Faerie.Inputs
      (statement ((build (publishPin3 d x)).family j)).statement
      (Attempted.coeffWitness (S.honestData x hx j).2.1.1))
    (masked : ∀ x (hx : goodKey x) j, IsRealMasked v2EquivF_comp
      (statement ((build (publishPin3 d x)).family j))
      (Attempted.coeffWitness (S.honestData x hx j).2.1.1)
      (Faerie.translated (args x hx j))
      (S.honestData x hx j).2.2.2)
    (C : CryptoAssumptions5 v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    Close ((sourceCampaign5 keyLaw d goodKey build S.honestData srcLaw actual).map Prod.snd)
      ((simCampaign5 keyLaw d goodKey build).map Prod.snd)
      (Joint.campaignBound n Q 0 0) ∧
    Close ((sourceCampaign5 keyLaw d goodKey build S.honestData srcLaw actual).map Prod.snd)
      ((simCampaign5NoAbort keyLaw d build).map Prod.snd)
      (Joint.campaignBound n Q 0 0 + sentinelAbortMass keyLaw goodKey) := by
  have h := (V2Model.Model5.secure_translated S W keyLaw hkeys srcLaw srcEntropy actual refines
    args masked C).2.2.1
  rw [← Live.pin3PrivacyBound_eq]
  exact ⟨Close.map h.1 Prod.snd, Close.map h.2 Prod.snd⟩

/-- `sentinelGood` depends exclusively on the published on-chain commitments `publishPin3 d x`,
so `simCampaign5` uses no secret witness. -/
theorem probe_sentinelGood_public_only {h m : ℕ} (d : Pin3Schedule h m) (x : Keys h) :
    sentinelGood d x ↔ sentinelGoodPublic d (publishPin3 d x) :=
  Iff.rfl

/-- Row-1019 zero-lane-9 traces remain unsatisfiable, while `sentinelGood` cleanly
isolates the inhabitable good-key subset without dropping uniform `keyLaw` averaging. -/
theorem probe_sentinel_zero_unsat_compatible (s : Payment.Statement) (w : Witness M)
    (h0 : V2Model.traceCellM w 1019 0 = 0 ∨ V2Model.traceCellM w 1019 2 = 0) :
    ¬ Valid (Pin3.relation s v2Geometry) w := by
  intro hv
  have hex := (Pin3.extractTrace hv).2
  rcases h0 with h | h
  · have h1 := hex.row1019_inputSentinelInv
    rw [h, zero_mul] at h1
    exact (by decide : (0 : M) ≠ 1) h1
  · have h2 := hex.row1019_firstOutputSentinelInv
    rw [h, zero_mul] at h2
    exact (by decide : (0 : M) ≠ 1) h2

/-- Real `n = 1, Q = 1287` frozen `5406a314` witness summary. -/
theorem probe_nonvacuous_n1_summary :
    setting5.acceptedSpends Withdrawal.testKeys Withdrawal.view = [0] ∧
    V2.Campaign.Pin3.accepts 1287 Withdrawal.view.1 Withdrawal.offer ∧
    sentinelGood withdrawalSchedule Withdrawal.testKeys ∧
    sentinelAbortMass keyLaw5 (sentinelGood withdrawalSchedule) < 1 ∧
    V2.Campaign.work 1 1287 1 1 = 99028673188 ∧
    (1588 : ℝ) / 2 ^ 133 < Live.modelBound 1 1287 1 1 1 1 ∧
    Live.modelBound 1 1287 1 1 1 1 < (1597 : ℝ) / 2 ^ 133 :=
  ⟨setting5_acceptedSpends_nonempty,
   withdrawal_accepts_proved,
   sentinelGood_testKeys,
   sentinelAbortMass_lt_one.2.2,
   withdrawal_instance_bounds.1,
   withdrawal_instance_bounds.2.2.1,
   withdrawal_instance_bounds.2.2.2⟩

#print axioms probe_model5_running_marginal
#print axioms probe_model5_source_marginal
#print axioms probe_model5_translated_marginal
#print axioms probe_sentinelGood_public_only
#print axioms probe_sentinel_zero_unsat_compatible
#print axioms probe_nonvacuous_n1_summary
#print axioms V2Model.Model5.secure
#print axioms V2Model.Model5.secure_source
#print axioms V2Model.Model5.secure_translated
#print axioms V2Model.Model5.HelperRefine.localSteps_proved
#print axioms V2Model.Model5.Replay.withdrawal_accepts_proved
#print axioms V2Model.Model5.Instance.nonvacuous_secure_translated
end V2Model.Model5.Probe
