import model.Hypotheses
import model.Bridge.Ledger
import Helper
import priv3.Secure
/-!
# Composed Model-Level Security Theorems for Aspis V2 (`V2Model.secure_bridge_pin2`)

Establishes composed model-level security theorems for Aspis V2 across a campaign of `n`
honest payments, `k` submitted proofs, and `Q` shared random-oracle queries against ONE
unrestricted adaptive attacker on ONE joint probability space:

* `V2Model.secure_bridge_pin2` on `runningCampaign` (composing refereed `multirho/RunningPrivacy.lean`
  with 32-byte per-payment master seeds, `CSPRNGUniform`, lazy 8-attempt stopping,
  `rolling 8250` running counter, and `ProverRefine2.rustActOf`, standard axioms only);
* `V2Model.secure_source_pin2` on `sourceCampaign` (composing refereed `multirho/Aborts.lean`
  `sourcePrivacy` under `RefinesUntilFailure`, permitting arbitrary continuation after
  `.failedSeed`, standard axioms only);
* `V2Model.secure_translated_pin2` on `sourceCampaign` (composing refereed `multirho/Helper.lean`
  `translatedEq` / `ownerSourcePrivacy` with Aeneas-translated
  `AspisV2Prover...build_copy_helper_f5w24`, `prover_host` axiom profile);
* `V2Model.secure_pin2` on `realCampaign` (the accepted PIN-2 specialisation establishing
  (a), (b), and (c) without `FaerieSaltCR`, preserved verbatim).

The running theorem uses the 139-link verifier for submissions and
PIN-3 witnesses for replays. The source and translation variants retain
their conditional PIN-2 statements. See BRIDGE.md for the distinction.

In `V2Model.secure_conditional`, `V2Model.secure_source_pin2`, and `V2Model.secure_translated_pin2`:
* **(a) Knowledge soundness / no unearned acceptance**: except with probability
  `min 1 (overhead n Q)`, every accepted submission `i : Fin k` has a valid spend witness
  recovered by honest replay or the `Cost3`-metered byte extractor `runBatch`
  (`BCH25_Theorem_4_6 G` discharged via `BCHLink.Proximity.v2_proximity`).
* **(b) No redirect of any honest proof**: for ANY same-nullifier redirect predicate,
  redirect probability is bounded by `min 1 (overhead n Q + ownerBound + crBound)` with
  zero residual remainder.
* **(c) Campaign privacy**: `multirho` running-counter / conditional-implementation privacy
  on the full observable output (`Close μ_run μ_sim (privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0)`),
  paired with the PIN-3 8,246-cell rank-certified privacy bound
  `pin3PrivacyBound n Q 0 0 ≤ privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0` (matching
  `docs/v2-128/lean436/Pin3/` and `PIN3-RANK.md`: 130.242762 bits at `n = k = p = 2^20, Q = 2^96`).
* **(d) DERIVED PIN-3 Faerie Gold no empty-slot commitment & no duplicate notes**:
  derived directly from `derivedLedgerOfTape` (pool deposits + prior spends + witnesses
  extracted by `runBatch` / honest replay, bridged to the PIN-3 139-link AIR by the single
  explicit open obligation `Pin2ToPin3RelationBridge`, NOT hidden in `Setting`), bounded by
  `min 1 (overhead n Q + crBound + saltCRBound)`.
* **(e) Combined unified bound**: the union `(a) ∨ (b) ∨ (d)` is bounded by
  `min 1 (modelBound n Q k U h m)` with zero double-counting of `overhead` or `crBound`.

Zero `sorry`, zero `native_decide`.
-/

noncomputable section
namespace V2Model

open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.PrivateDraws
open V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ProverRefine2 V2.ProverRefine3 V2.MultiRho
open V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open Aeneas.Std AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

attribute [local irreducible] V2.Redirect2.publish v2Geometry v2EquivF_comp simWorldLaw modelPoseidon24Ops

/-! ## 1. Joint Probability Spaces (`runningCampaign`, `sourceCampaign`, `realCampaign`, `simCampaign`) -/

/-- Full observable campaign output: `(sha256_trace, honest_queries, distinguisher_output)`. -/
abbrev CampaignOut (I V : Type) := Exchange.Trace × List I × V

/-- Multi-payment seeded running-counter campaign distribution on ONE joint probability space
(composing `V2.MultiRho.runWith traceOrder`): sample `h` wallet keys `x ~ keyLaw`, sample
shared oracle table + `n` independent 32-byte master seeds via `seedLaw x`, and run the
adaptive attacker against the running-counter seeded prover with `ProverRefine2.rustActOf`. -/
def runningCampaign {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Schedule h m)
    (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (seedLaw : ∀ x, PMF (V2.MultiRho.Randomness
      (V2.MultiRho.universeFor V2.MultiRho.traceOrder v2EquivF_comp
        (build (publish d x)).family (w x)
        (record (build (publish d x)).client [] [])) n)) :
    PMF (Keys h × CampaignOut I V) :=
  keyLaw.bind fun x =>
    let b := build (publish d x)
    (V2.MultiRho.runWith V2.MultiRho.traceOrder v2EquivF_comp b.family (w x)
      (record b.client [] []) (seedLaw x)).map fun out => (x, out)

/-- Conditional implementation campaign distribution on ONE joint probability space
(composing `V2.MultiRho.SourceCoins` + `actual` under `RefinesUntilFailure`): permits
arbitrary implementation continuation after `.failedSeed`. -/
def sourceCampaign {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Schedule h m)
    (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (srcLaw : ∀ x, PMF (V2.MultiRho.SourceCoins v2EquivF_comp
      (build (publish d x)).family
      (record (build (publish d x)).client [] []) (w x)))
    (actual : ∀ x, V2.MultiRho.SourceCoins v2EquivF_comp
      (build (publish d x)).family
      (record (build (publish d x)).client [] []) (w x) →
      PMF (CampaignOut I V)) :
    PMF (Keys h × CampaignOut I V) :=
  keyLaw.bind fun x =>
    ((srcLaw x).bind (actual x)).map fun out => (x, out)

/-- Real campaign distribution using `Wire.real` (preserved intact for `V2Model.secure_pin2`). -/
def realCampaign {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Schedule h m)
    (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family) :
    PMF (Keys h × CampaignOut I V) :=
  keyLaw.bind fun x =>
    let b := build (publish d x)
    (Wire.real v2EquivF_comp b.family (w x) (record b.client [] [])).map fun out => (x, out)

/-- Witness-independent simulated campaign distribution on the EXACT same sample space
`Keys h × CampaignOut I V`: replaces the real prover by the lazy simulator `Wire.interact`
without touching any secret witness `w x`. -/
def simCampaign {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Schedule h m)
    (build : Public h m → Plan I V n Q k) :
    PMF (Keys h × CampaignOut I V) :=
  keyLaw.bind fun x =>
    let b := build (publish d x)
    (Wire.interact v2EquivF_comp b.family (record b.client [] []) start).map fun out => (x, out)

/-! ## 2. Probability-Space Projections, Generic Simulation Transport, and Redirect Extraction -/

/-- Joint campaign distribution for any per-key campaign law `dist : Keys h → PMF (CampaignOut I V)`. -/
def jointCampaign {I V : Type} {h : ℕ} (keyLaw : PMF (Keys h))
    (dist : Keys h → PMF (CampaignOut I V)) : PMF (Keys h × CampaignOut I V) :=
  keyLaw.bind fun x => (dist x).map fun out => (x, out)

theorem mass_jointCampaign_of_iff {I V : Type} {h : ℕ}
    (keyLaw : PMF (Keys h)) (dist : Keys h → PMF (CampaignOut I V))
    (E : Keys h × CampaignOut I V → Prop) (ev : Keys h → View I → Prop)
    (hiff : ∀ p, E p ↔ ev p.1 (projectView p.2)) :
    mass (jointCampaign keyLaw dist) E =
      jointMass keyLaw (fun x => (dist x).map projectView) ev := by
  have heq : E = fun p => ev p.1 (projectView p.2) := funext fun p => propext (hiff p)
  rw [heq]
  unfold jointMass jointCampaign V2.Campaign.mass
  congr 1
  rw [PMF.map_bind, PMF.map_bind]
  apply congrArg (PMF.bind keyLaw)
  funext x
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

/-- Any event on `Keys h × View I` lifted to `realCampaign` via `projectView` has exact
probability equal to `jointMass` over `realView`. -/
theorem mass_realCampaign_view {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Schedule h m)
    (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (ev : Keys h → View I → Prop) :
    mass (realCampaign keyLaw d build w) (fun p => ev p.1 (projectView p.2)) =
      jointMass keyLaw (fun x => realView (build (publish d x)).family
        (build (publish d x)).client (w x)) ev :=
  mass_jointCampaign_of_iff keyLaw
    (fun x => Wire.real v2EquivF_comp (build (publish d x)).family (w x)
      (record (build (publish d x)).client [] []))
    (fun p => ev p.1 (projectView p.2)) ev (fun _ => Iff.rfl)

/-- Propositional-equivalence variant of `mass_realCampaign_view`. -/
theorem mass_realCampaign_of_iff {I V : Type} {h m n Q k : ℕ}
    (keyLaw : PMF (Keys h)) (d : Schedule h m)
    (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (E : Keys h × CampaignOut I V → Prop)
    (ev : Keys h → View I → Prop)
    (hiff : ∀ p, E p ↔ ev p.1 (projectView p.2)) :
    mass (realCampaign keyLaw d build w) E =
      jointMass keyLaw (fun x => realView (build (publish d x)).family
        (build (publish d x)).client (w x)) ev :=
  mass_jointCampaign_of_iff keyLaw
    (fun x => Wire.real v2EquivF_comp (build (publish d x)).family (w x)
      (record (build (publish d x)).client [] []))
    E ev hiff

/-- `mass (simTapeJoint keyLaw n Q) E` equals `avg` over `Keys h` under uniform independent keys. -/
theorem mass_simTapeJoint_eq_avg {h n Q : ℕ} {keyLaw : PMF (Keys h)}
    (hkeys : WalletKeysIndependentUniform keyLaw)
    (ev : Keys h → Tape n Q → Prop) :
    mass (simTapeJoint keyLaw n Q) (fun p => ev p.1 p.2) =
      avg (fun x => mass (simWorldLaw v2EquivF_comp n Q) (ev x)) :=
  jointMass_eq_avg hkeys (fun _ => simWorldLaw v2EquivF_comp n Q) ev

private theorem combineStore_empty_start :
    combineStore (traceStore []) start = start := by
  funext k
  unfold combineStore traceStore start
  simp [List.lookup]

/-- Generic simulation-extractability transport: ANY campaign distribution `realDist` within
`Joint.campaignBound n Q 0 0` of `Wire.interact` (in particular `runningCampaign` via
`V2.MultiRho.runningPrivacy` and `sourceCampaign` via `V2.MultiRho.sourcePrivacy`) lifts
any view predicate `P : View I → Prop` to `simWorldLaw` with `batchOK` at additive cost
`overhead n Q`. -/
theorem simulate_of_close {I V : Type} {n Q : ℕ}
    (family : I → PublicPayment) (client : Client I V n Q) (k : ℕ)
    (realDist : PMF (CampaignOut I V))
    (hpriv : Close realDist (Wire.interact v2EquivF_comp family (record client [] []) start)
      (Joint.campaignBound n Q 0 0))
    (P : View I → Prop) :
    mass (realDist.map projectView) P ≤
      mass (simWorldLaw v2EquivF_comp n Q)
        (fun sw => P (seen family client sw) ∧ batchOK family client k sw) +
      overhead n Q := by
  have priv := Close.map hpriv projectView
  have disj : DisjointDom (traceStore []) start := fun _ h => by
    unfold traceStore at h; simp [List.lookup] at h
  have tx0 : TxOnly family start [] [] := fun _ h => by unfold start at h; simp at h
  have cp := Close_interact_coupled v2EquivF_comp family client [] start [] [] [] disj tx0
  rw [combineStore_empty_start] at cp
  let μ := simWorldLaw v2EquivF_comp n Q
  have eq : coupledInteract v2EquivF_comp family client [] start [] [] [] =
      μ.map (fun sw => (sim family client sw).toSimState) := by
    rw [coupledInteract_eq_simTape_exec]
    unfold μ simWorldLaw
    rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ω
    rw [PMF.map_comp]; rfl
  have h1 : mass (realDist.map projectView) P ≤ mass μ (fun sw => P (seen family client sw)) +
      (Joint.campaignBound n Q 0 0 + 1124 * (n : ℝ) * ((Q : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ)) := by
    have h := priv.trans cp (PMF.pure ∘ fun v => decide (P v))
    rw [eq, PMF.map_comp] at h
    rw [add_comm]
    apply sub_le_iff_le_add.mp
    change |mass (realDist.map projectView) P -
      mass (μ.map ((fun st => (st.tr_ask, st.qs)) ∘ fun sw => (sim family client sw).toSimState)) P| ≤ _ at h
    unfold V2.Campaign.mass at h
    rw [PMF.map_comp, PMF.map_comp] at h
    unfold V2.Campaign.mass
    rw [PMF.map_comp]
    simpa only [List.length_nil, Nat.cast_zero, zero_add, Function.comp_def, V2.Campaign.seen] using!
      (abs_sub_le_iff.mp h).1
  have tx := prob_txDigestHit_le v2EquivF_comp family client
  rw [eq, PMF.map_comp] at tx
  have h2 := splitMass μ (fun sw => P (seen family client sw))
    (fun sw => P (seen family client sw) ∧ batchOK family client k sw)
    (fun sw => TxDigestHit (sim family client sw).toSimState ∨ missing family client sw)
    (fun sw hp => or_iff_not_imp_right.mpr fun hn =>
      ⟨hp, allBatches family client k sw (fun h => hn (.inl h)) (fun h => hn (.inr h))⟩)
  have h3 := (splitMass μ _ (fun sw => TxDigestHit (sim family client sw).toSimState)
      (missing family client) (fun _ h => h)).trans (add_le_add tx (missingMass family client))
  unfold overhead
  refine h1.trans ((add_le_add_left (h2.trans (add_le_add_right h3 _)) _).trans_eq ?_)
  unfold μ V2.Campaign.mass
  ring

/-- Generalised same-nullifier redirect extraction: for ANY redirect predicate `tgt` whose
matched offers share the disclosed payment's nullifier, `diverted` on a simulator tape
deterministically implies `hit` (nullifier opening). -/
theorem general_diverted_hit {I V : Type} {n Q k : ℕ}
    (family : I → PublicPayment) (client : Client I V n Q)
    (submit : View I → Fin k → Offer) (tgt : I → Offer → Prop)
    (hsame : ∀ j a, tgt j a → a.pay.nullifier = (family j).data.nullifier)
    (sw : Tape n Q)
    (hdiv : diverted family client submit tgt sw) :
    hit family client submit sw := by
  obtain ⟨ok, i, acc, fr, j, hj, htgt⟩ := hdiv
  let v := seen family client sw
  let z := (sim family client sw).tr_pure_final
  have batch := ok 1 (by have := i.isLt; omega) (fun _ => submit v i) (fun _ => ⟨fr, acc⟩)
  obtain ⟨_, y, got, valid, _⟩ := batch.1 0
  have eq : (runBatch z (submit v)).val i = some y := by
    rw [runBatch, V2.Cost.CostM.bind_val, V2.Cost.CostM.tabM_val] at got ⊢
    exact got
  refine ⟨j, hj, i, V2.Redirect.opening y, congrArg (Option.map V2.Redirect.opening) eq,
    (opened valid).trans (hsame j (submit v i) htgt)⟩

private theorem onSupport {A : Type} (law : PMF A) (B C : A → Prop)
    (sub : ∀ a ∈ law.support, B a → C a) : mass law B ≤ mass law C := by
  unfold V2.Campaign.mass yes
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_le_tsum
  intro a
  by_cases nz : law a = 0
  · simp [nz]
  by_cases b : B a
  · simp [b, sub a nz b]
  · simp [b]

/-! ## 3. Bad Events on the Single Joint Probability Space -/

/-- Event (a): soundness / extraction failure on any campaign distribution. -/
def badSoundEvent {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family) :
    Keys h × CampaignOut I V → Prop :=
  fun p =>
    let b := build (publish d p.1)
    ¬ V2.Campaign.explained b.family b.client b.submit (w p.1) (projectView p.2)

/-- Event (b): fresh same-nullifier redirect of an honest payment. -/
def badRedirectEvent {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (tgt : Keys h → I → Offer → Prop) :
    Keys h × CampaignOut I V → Prop :=
  fun p =>
    let b := build (publish d p.1)
    redirect (Q := Q) b.family b.submit (tgt p.1) (projectView p.2)

/-- Derived PIN-3 Faerie Gold safety of an observed view `v`: there exists a `batchOK`
simulator tape `sw ∈ simWorldLaw.support` producing `v` whose **derived** campaign ledger
`L = derivedLedgerOfTape S B x sw` (built from pool deposits, prior proved spends, and
extracted accepted-spend witnesses) satisfies `LedgerValid (pin3Profile ...) L`,
`NoEmptyCommitment modelPoseidon24Ops L`, and `¬ dupNoteHit modelPoseidon24Ops L (S.dupClaim v)`. -/
def derivedPin3Safe {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k} {spec : FaerieSaltSpec}
    (S : Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec)
    (x : Keys h) (v : View I) : Prop :=
  let b := build (publish schedule x)
  ∃ sw : Tape n Q,
    sw ∈ (simWorldLaw v2EquivF_comp n Q).support ∧
    seen b.family b.client sw = v ∧
    batchOK b.family b.client k sw ∧
    LedgerValid (pin3Profile modelPoseidon24Ops spec) (derivedLedgerOfTape S B x sw) ∧
    NoEmptyCommitment modelPoseidon24Ops (derivedLedgerOfTape S B x sw) ∧
    ¬ dupNoteHit modelPoseidon24Ops (derivedLedgerOfTape S B x sw) (S.dupClaim v)

/-- Event (d): DERIVED Faerie Gold failure (either no `batchOK` explaining tape exists, or
every explaining tape's derived PIN-3 ledger fails `NoEmptyCommitment` or suffers an
attacker-exhibited duplicate-nullifier note pair `dupNoteHit`). -/
def badDupNoteEvent {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k} {spec : FaerieSaltSpec}
    (S : Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec) :
    Keys h × CampaignOut I V → Prop :=
  fun p => ¬ derivedPin3Safe S B p.1 (projectView p.2)

/-- On every non-`badSoundEvent` outcome, every accepted submission `i : Fin k` admits a
valid `Payment.relation` spend witness (from `V2.Campaign.explained_valid`). -/
theorem no_unearned_acceptance_of_explained {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (p : Keys h × CampaignOut I V)
    (hok : ¬ badSoundEvent d build w p) (i : Fin k)
    (hacc : accepts Q (projectView p.2).1 ((build (publish d p.1)).submit (projectView p.2) i)) :
    ∃ y, Valid (Payment.relation ((build (publish d p.1)).submit (projectView p.2) i).pay.toStatement
      v2Geometry) y :=
  explained_valid _ _ _ (w p.1) (projectView p.2) (Classical.not_not.mp hok) i hacc

/-- On every non-`badDupNoteEvent` outcome, an explaining `batchOK` tape produces a derived
PIN-3 ledger satisfying `LedgerValid`, `NoEmptyCommitment`, and `¬ dupNoteHit`. -/
theorem derived_pin3_of_not_badDupNote {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k} {spec : FaerieSaltSpec}
    (S : Setting schedule build spec)
    (B : Pin2ToPin3RelationBridge schedule build S.honestData S.acceptedSpends spec)
    (p : Keys h × CampaignOut I V)
    (hok : ¬ badDupNoteEvent S B p) :
    ∃ sw : Tape n Q,
      sw ∈ (simWorldLaw v2EquivF_comp n Q).support ∧
      seen (build (publish schedule p.1)).family (build (publish schedule p.1)).client sw =
        projectView p.2 ∧
      batchOK (build (publish schedule p.1)).family (build (publish schedule p.1)).client k sw ∧
      LedgerValid (pin3Profile modelPoseidon24Ops spec) (derivedLedgerOfTape S B p.1 sw) ∧
      NoEmptyCommitment modelPoseidon24Ops (derivedLedgerOfTape S B p.1 sw) ∧
      ¬ dupNoteHit modelPoseidon24Ops (derivedLedgerOfTape S B p.1 sw)
        (S.dupClaim (projectView p.2)) :=
  Classical.not_not.mp hok

/-! ## 4. Shared Core Proof for Any Privacy-Close Campaign Distribution -/

private theorem secure_of_close {I V : Type} {h m n Q k U : ℕ}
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
    (dist : Keys h → PMF (CampaignOut I V))
    (hpriv : ∀ x,
      Close (dist x)
        (Wire.interact v2EquivF_comp (build (publish schedule x)).family
          (record (build (publish schedule x)).client [] []) start)
        (Joint.campaignBound n Q 0 0))
    (C : CryptoAssumptions spec ownerMeter nfMeter saltMeter) :
    let μ_real := jointCampaign keyLaw dist
    let μ_sim := simCampaign keyLaw schedule build
    let t := work n Q k U
    -- (a) Knowledge soundness / no unearned acceptance
    (mass μ_real (badSoundEvent schedule build S.honestData) ≤ min 1 (overhead n Q)) ∧
    -- (b) No redirect of any honest proof (general same-nullifier predicate, remainder = 0)
    (mass μ_real (badRedirectEvent schedule build S.redirectTarget) ≤
      min 1 (overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ))) ∧
    -- (c) Campaign privacy (full observable output) + PIN-3 8,246-cell certified privacy bound
    (Close μ_real μ_sim (privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
      pin3PrivacyBound n Q 0 0 ≤ privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
    -- (d) DERIVED PIN-3 no empty-slot commitment & no duplicate notes
    (mass μ_real (badDupNoteEvent S B) ≤
      min 1 (overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ))) ∧
    -- (e) Combined union event bounded by ONE unified bound (no double-counting)
    (mass μ_real (fun p =>
        badSoundEvent schedule build S.honestData p ∨
        badRedirectEvent schedule build S.redirectTarget p ∨
        badDupNoteEvent S B p) ≤
      min 1 (modelBound n Q k U h m)) := by
  intro μ_real μ_sim t
  let μ := simWorldLaw v2EquivF_comp n Q
  let P : Keys h → Plan I V n Q k := fun x => build (publish schedule x)
  have hlinks : covers schedule build :=
    covers_of_openings schedule build S.honestData S.honestLink
  -- Reduction probability bounds from the three named cryptographic assumptions:
  have hOwner :
      avg (fun x => mass μ (fun sw => guessed x (algorithm build (publish schedule x) sw))) ≤
        (ownerBound t h m : ℝ) :=
    C.ownerNfPre schedule μ (algorithm build) t
      (chargedAll schedule build ownerMeter U W.ownerAccounted)
  have hNf :
      avg (fun x => mass μ (fun sw =>
        ∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)) ≤
        (crBound t : ℝ) := by
    rw [← mass_simTapeJoint_eq_avg hkeys]
    exact C.nullifierCR (simTapeJoint keyLaw n Q)
      (nfReduction schedule build S.dupClaim) t (W.nfAccounted keyLaw)
  have hSalt :
      avg (fun x => mass μ (fun sw =>
        ∃ pr, saltReduction schedule build (derivedLedgerOfTape S B) S.dupClaim (x, sw) = some pr ∧
          pr.valid spec)) ≤
        (saltCRBound t : ℝ) := by
    rw [← mass_simTapeJoint_eq_avg hkeys]
    exact C.faerieSaltCR (simTapeJoint keyLaw n Q)
      (saltReduction schedule build (derivedLedgerOfTape S B) S.dupClaim) t (W.saltAccounted keyLaw)
  -- Per-key deterministic reductions on `batchOK` simulator tapes in `μ.support`:
  have hRedirStep : ∀ x sw,
      redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x)
        (seen (P x).family (P x).client sw) →
      batchOK (P x).family (P x).client k sw →
      guessed x (algorithm build (publish schedule x) sw) ∨
      (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) := by
    intro x sw hred hok
    have hhit := general_diverted_hit (P x).family (P x).client (P x).submit (S.redirectTarget x)
      (S.redirectTarget_same_nullifier x) sw ⟨hok, hred⟩
    rcases hit_game schedule build hlinks x sw hhit with hg | hcl
    · exact Or.inl hg
    · exact Or.inr (nfReduction_of_clash schedule build S.dupClaim x sw hcl)
  have hDupStep : ∀ x sw, sw ∈ μ.support →
      ¬ derivedPin3Safe S B x (seen (P x).family (P x).client sw) →
      batchOK (P x).family (P x).client k sw →
      (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) ∨
      (∃ pr, saltReduction schedule build (derivedLedgerOfTape S B) S.dupClaim (x, sw) = some pr ∧
        pr.valid spec) := by
    intro x sw hsup hunsafe hok
    have hL := derivedLedgerOfTape_pin3_valid S B x sw hok
    have hnoemp := pin3_no_empty_commitment modelPoseidon24Ops spec _ hL
    have hhit : dupNoteHit modelPoseidon24Ops (derivedLedgerOfTape S B x sw)
        (S.dupClaim (seen (P x).family (P x).client sw)) := by
      by_contra hno
      exact hunsafe ⟨sw, hsup, rfl, hok, hL, hnoemp, hno⟩
    exact dupHit_gives_reduction spec schedule build (derivedLedgerOfTape S B) S.dupClaim x sw hL hhit
  -- Assemble all five conjuncts:
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Knowledge soundness / no unearned acceptance
    dsimp only [μ_real]
    rw [mass_jointCampaign_of_iff keyLaw dist
        (badSoundEvent schedule build S.honestData)
        (fun x v => ¬ V2.Campaign.explained (P x).family (P x).client (P x).submit (S.honestData x) v)
        (fun _ => Iff.rfl)]
    rw [jointMass_eq_avg hkeys]
    refine le_min
      ((avg_mono (fun x => yes_le_one _)).trans_eq (avg_const 1)) ?_
    refine (avg_mono fun x => ?_).trans_eq (avg_const (overhead n Q))
    refine (simulate_of_close (P x).family (P x).client k (dist x) (hpriv x) _).trans ?_
    have hsub : mass μ (fun sw =>
        ¬ explained (P x).family (P x).client (P x).submit (S.honestData x)
          (seen (P x).family (P x).client sw) ∧
        batchOK (P x).family (P x).client k sw) ≤ mass μ (fun _ => False) :=
      onSupport μ _ _ fun sw hsup ⟨hns, hok⟩ =>
        hns ⟨replayValid (P x).family (P x).submit (S.honestData x) (S.honestGeom x) _,
          sw, hsup, rfl, hok⟩
    have h0 : mass μ (fun _ => False) = 0 := by
      unfold V2.Campaign.mass yes; simp
    linarith
  · -- (b) No redirect of any honest proof
    dsimp only [μ_real]
    rw [mass_jointCampaign_of_iff keyLaw dist
        (badRedirectEvent schedule build S.redirectTarget)
        (fun x v => redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v)
        (fun _ => Iff.rfl)]
    rw [jointMass_eq_avg hkeys]
    refine le_min ((avg_mono (fun x => yes_le_one _)).trans_eq (avg_const 1)) ?_
    have hper : ∀ x,
        mass ((dist x).map projectView)
          (fun v => redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v) ≤
        mass μ (fun sw => guessed x (algorithm build (publish schedule x) sw)) +
        mass μ (fun sw => ∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) +
        overhead n Q := by
      intro x
      refine (simulate_of_close (P x).family (P x).client k (dist x) (hpriv x) _).trans ?_
      refine add_le_add ?_ le_rfl
      exact splitMass μ _ _ _ fun sw h => hRedirStep x sw h.1 h.2
    have havg := (avg_mono hper).trans_eq (by rw [avg_add, avg_add, avg_const])
    linarith
  · -- (c) Campaign privacy on the full observable output + PIN-3 certified privacy bound
    refine ⟨?_, pin3PrivacyBound_le_pin2 n Q 0 0⟩
    rw [privacyBoundOfFree_pin2_eq]
    unfold μ_real μ_sim jointCampaign simCampaign
    refine PrivateDraws.constant keyLaw _ _ fun x => ?_
    exact Close.map (hpriv x) (fun out => (x, out))
  · -- (d) DERIVED PIN-3 no empty-slot commitment & no duplicate notes
    dsimp only [μ_real]
    rw [mass_jointCampaign_of_iff keyLaw dist
        (badDupNoteEvent S B)
        (fun x v => ¬ derivedPin3Safe S B x v)
        (fun _ => Iff.rfl)]
    rw [jointMass_eq_avg hkeys]
    refine le_min ((avg_mono (fun x => yes_le_one _)).trans_eq (avg_const 1)) ?_
    have hper : ∀ x,
        mass ((dist x).map projectView)
          (fun v => ¬ derivedPin3Safe S B x v) ≤
        mass μ (fun sw => ∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) +
        mass μ (fun sw =>
          ∃ pr, saltReduction schedule build (derivedLedgerOfTape S B) S.dupClaim (x, sw) = some pr ∧
            pr.valid spec) +
        overhead n Q := by
      intro x
      refine (simulate_of_close (P x).family (P x).client k (dist x) (hpriv x) _).trans ?_
      refine add_le_add ?_ le_rfl
      have hsub :
          mass μ (fun sw => ¬ derivedPin3Safe S B x (seen (P x).family (P x).client sw) ∧
            batchOK (P x).family (P x).client k sw) ≤
          mass μ (fun sw =>
            (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) ∨
            (∃ pr, saltReduction schedule build (derivedLedgerOfTape S B) S.dupClaim (x, sw) = some pr ∧
              pr.valid spec)) :=
        onSupport μ _ _ fun sw hsup ⟨hunsafe, hok⟩ => hDupStep x sw hsup hunsafe hok
      exact hsub.trans (splitMass μ _ _ _ fun _ h => h)
    have havg := (avg_mono hper).trans_eq (by rw [avg_add, avg_add, avg_const])
    linarith
  · -- (e) Combined union event bounded by ONE unified bound `modelBound`
    dsimp only [μ_real]
    rw [mass_jointCampaign_of_iff keyLaw dist
        (fun p =>
          badSoundEvent schedule build S.honestData p ∨
          badRedirectEvent schedule build S.redirectTarget p ∨
          badDupNoteEvent S B p)
        (fun x v =>
          ¬ V2.Campaign.explained (P x).family (P x).client (P x).submit (S.honestData x) v ∨
          redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v ∨
          ¬ derivedPin3Safe S B x v)
        (fun _ => Iff.rfl)]
    rw [jointMass_eq_avg hkeys]
    refine le_min ((avg_mono (fun x => yes_le_one _)).trans_eq (avg_const 1)) ?_
    have hper : ∀ x,
        mass ((dist x).map projectView)
          (fun v =>
            ¬ explained (P x).family (P x).client (P x).submit (S.honestData x) v ∨
            redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v ∨
            ¬ derivedPin3Safe S B x v) ≤
        mass μ (fun sw => guessed x (algorithm build (publish schedule x) sw)) +
        mass μ (fun sw => ∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) +
        mass μ (fun sw =>
          ∃ pr, saltReduction schedule build (derivedLedgerOfTape S B) S.dupClaim (x, sw) = some pr ∧
            pr.valid spec) +
        overhead n Q := by
      intro x
      refine (simulate_of_close (P x).family (P x).client k (dist x) (hpriv x) _).trans ?_
      refine add_le_add ?_ le_rfl
      have hsub :
          mass μ (fun sw =>
            (¬ explained (P x).family (P x).client (P x).submit (S.honestData x)
                (seen (P x).family (P x).client sw) ∨
              redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x)
                (seen (P x).family (P x).client sw) ∨
              ¬ derivedPin3Safe S B x (seen (P x).family (P x).client sw)) ∧
            batchOK (P x).family (P x).client k sw) ≤
          mass μ (fun sw =>
            (guessed x (algorithm build (publish schedule x) sw) ∨
              (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)) ∨
            (∃ pr, saltReduction schedule build (derivedLedgerOfTape S B) S.dupClaim (x, sw) = some pr ∧
              pr.valid spec)) := by
        refine onSupport μ _ _ fun sw hsup ⟨hbad, hok⟩ => ?_
        have hexp : explained (P x).family (P x).client (P x).submit (S.honestData x)
            (seen (P x).family (P x).client sw) :=
          ⟨replayValid (P x).family (P x).submit (S.honestData x) (S.honestGeom x) _,
            sw, hsup, rfl, hok⟩
        rcases hbad with hns | hred | hdup
        · exact absurd hexp hns
        · exact Or.inl (hRedirStep x sw hred hok)
        · rcases hDupStep x sw hsup hdup hok with hnf | hs
          · exact Or.inl (Or.inr hnf)
          · exact Or.inr hs
      refine hsub.trans ?_
      have h1 := splitMass μ _
        (fun sw => guessed x (algorithm build (publish schedule x) sw) ∨
          (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid))
        (fun sw =>
          ∃ pr, saltReduction schedule build (derivedLedgerOfTape S B) S.dupClaim (x, sw) = some pr ∧
            pr.valid spec)
        (fun _ h => h)
      have h2 := splitMass μ
        (fun sw => guessed x (algorithm build (publish schedule x) sw) ∨
          (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid))
        (fun sw => guessed x (algorithm build (publish schedule x) sw))
        (fun sw => ∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)
        (fun _ h => h)
      linarith
    have havg := (avg_mono hper).trans_eq (by rw [avg_add, avg_add, avg_add, avg_const])
    unfold modelBound
    linarith

/-! ## 5. Main Composed Model-Level Security Theorems (`secure`, `secure_source_pin2`, `secure_translated_pin2`) -/

/-- **Legacy conditional theorem (`V2Model.secure_conditional`)**: ONE composed model-level security theorem for
Aspis V2 on the `multirho` running-counter seeded probability space `runningCampaign`
(32-byte per-payment master seeds, `CSPRNGUniform`, lazy 8-attempt stopping, `rolling 8250`
counter, `ProverRefine2.rustActOf`), with conjunct (d) **derived** from extracted witnesses
via `Pin2ToPin3RelationBridge`, `WorkAccounting` separated from `Setting`, and standard
axioms only. -/
theorem secure_conditional {I V : Type} {h m n Q k U : ℕ}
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
    let μ_run := runningCampaign keyLaw schedule build S.honestData M.seedLaw
    let μ_sim := simCampaign keyLaw schedule build
    let t := work n Q k U
    -- (a) Knowledge soundness / no unearned acceptance
    (mass μ_run (badSoundEvent schedule build S.honestData) ≤ min 1 (overhead n Q)) ∧
    -- (b) No redirect of any honest proof (general same-nullifier predicate, remainder = 0)
    (mass μ_run (badRedirectEvent schedule build S.redirectTarget) ≤
      min 1 (overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ))) ∧
    -- (c) multirho running-counter campaign privacy + PIN-3 8,246-cell certified privacy bound
    (Close μ_run μ_sim (privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
      pin3PrivacyBound n Q 0 0 ≤ privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
    -- (d) DERIVED PIN-3 no empty-slot commitment & no duplicate notes
    (mass μ_run (badDupNoteEvent S B) ≤
      min 1 (overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ))) ∧
    -- (e) Combined union event bounded by ONE unified bound (no double-counting)
    (mass μ_run (fun p =>
        badSoundEvent schedule build S.honestData p ∨
        badRedirectEvent schedule build S.redirectTarget p ∨
        badDupNoteEvent S B p) ≤
      min 1 (modelBound n Q k U h m)) :=
  secure_of_close S B W keyLaw M.keysUniform
    (fun x => V2.MultiRho.runWith V2.MultiRho.traceOrder v2EquivF_comp
      (build (publish schedule x)).family (S.honestData x)
      (record (build (publish schedule x)).client [] []) (M.seedLaw x))
    (fun x => V2.MultiRho.runningPrivacy v2EquivF_comp
      (build (publish schedule x)).family (S.honestData x)
      (record (build (publish schedule x)).client [] []) (M.seedLaw x) (M.seedEntropy x)
      Q 0 0 (by omega) (M.rustMasked x))
    C

/-- **Conditional Implementation Security (`V2Model.secure_source_pin2`)**: composes refereed
`V2.MultiRho.sourcePrivacy` (allowing arbitrary continuation after `.failedSeed` under
`RefinesUntilFailure`) into the full five-conjunct composed model-level security theorem
on `sourceCampaign`, with standard axioms only. -/
theorem secure_source_pin2 {I V : Type} {h m n Q k U : ℕ}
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
    (M : SourceModellingPremises schedule build S.honestData keyLaw)
    (C : CryptoAssumptions spec ownerMeter nfMeter saltMeter) :
    let μ_src := sourceCampaign keyLaw schedule build S.honestData M.srcLaw M.actual
    let μ_sim := simCampaign keyLaw schedule build
    let t := work n Q k U
    (mass μ_src (badSoundEvent schedule build S.honestData) ≤ min 1 (overhead n Q)) ∧
    (mass μ_src (badRedirectEvent schedule build S.redirectTarget) ≤
      min 1 (overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ))) ∧
    (Close μ_src μ_sim (privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
      pin3PrivacyBound n Q 0 0 ≤ privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
    (mass μ_src (badDupNoteEvent S B) ≤
      min 1 (overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ))) ∧
    (mass μ_src (fun p =>
        badSoundEvent schedule build S.honestData p ∨
        badRedirectEvent schedule build S.redirectTarget p ∨
        badDupNoteEvent S B p) ≤
      min 1 (modelBound n Q k U h m)) :=
  secure_of_close S B W keyLaw M.keysUniform
    (fun x => (M.srcLaw x).bind (M.actual x))
    (fun x => V2.MultiRho.sourcePrivacy v2EquivF_comp
      (build (publish schedule x)).family
      (record (build (publish schedule x)).client [] []) (S.honestData x)
      (M.srcLaw x) (M.srcEntropy x) (M.actual x) (M.refines x)
      Q 0 0 (by omega) (M.rustMasked x))
    C

/-- **Translated Copy-Helper Composed Security (`V2Model.secure_translated_pin2`)**: composes
refereed `V2.MultiRho.translatedEq` / `V2.MultiRho.ownerSourcePrivacy` (replacing abstract
`rustActOf` by the Aeneas-translated Rust helper `AspisV2Prover...build_copy_helper_f5w24`)
into the full five-conjunct composed model-level security theorem on `sourceCampaign`
(`prover_host` axiom profile). -/
theorem secure_translated_pin2 {I V : Type} {h m n Q k U : ℕ}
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
    let μ_src := sourceCampaign keyLaw schedule build S.honestData srcLaw actual
    let μ_sim := simCampaign keyLaw schedule build
    let t := work n Q k U
    (mass μ_src (badSoundEvent schedule build S.honestData) ≤ min 1 (overhead n Q)) ∧
    (mass μ_src (badRedirectEvent schedule build S.redirectTarget) ≤
      min 1 (overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ))) ∧
    (Close μ_src μ_sim (privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
      pin3PrivacyBound n Q 0 0 ≤ privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
    (mass μ_src (badDupNoteEvent S B) ≤
      min 1 (overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ))) ∧
    (mass μ_src (fun p =>
        badSoundEvent schedule build S.honestData p ∨
        badRedirectEvent schedule build S.redirectTarget p ∨
        badDupNoteEvent S B p) ≤
      min 1 (modelBound n Q k U h m)) :=
  secure_source_pin2 S B W keyLaw
    { keysUniform := hkeys
      srcLaw := srcLaw
      srcEntropy := srcEntropy
      actual := actual
      refines := refines
      rustMasked := fun x j => by
        rw [← V2.MultiRho.translatedEq iter (args x j)]
        exact masked x j }
    C

/-! ## 6. PIN-2 Specialisation (`V2Model.secure_pin2`: Accepted Theorem Preserved Intact) -/

/-- Specialisation of the composed model-level theorem to the current `V2-PIN-2` spend
relation: proves (a) knowledge soundness, (b) no redirect for any same-nullifier predicate,
and (c) campaign privacy on `realCampaign` using only `OwnerNfPre` and `V2.Redirect2.NullifierCR`
(no `FaerieSaltCR` required). Conclusion (d) is explicitly refuted for PIN-2 by
`V2Model.pin2_duplicate_salt_counterexample_v2`. -/
theorem secure_pin2 {I V : Type} {h m n Q k U : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (tgt : Keys h → I → Offer → Prop)
    (htgt : ∀ x j a, tgt x j a → a.pay.nullifier = ((build (publish d x)).family j).data.nullifier)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (geom : ∀ x j, (w x j).1 = v2Geometry)
    (link : ∀ x j, ∃ l, opening (w x j).2.1.val = input d x l)
    (meter : Meter h m k (Tape n Q))
    (paid : accounted d build meter U)
    (keyLaw : PMF (Keys h))
    (M : ModellingPremises d build w keyLaw)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    let μ_real := realCampaign keyLaw d build w
    let μ_sim := simCampaign keyLaw d build
    (mass μ_real (badSoundEvent d build w) ≤ min 1 (overhead n Q)) ∧
    (mass μ_real (fun p => badSoundEvent d build w p ∨ badRedirectEvent d build tgt p) ≤
      min 1 (pin2ModelBound n Q k U h m)) ∧
    Close μ_real μ_sim (privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) := by
  intro μ_real μ_sim
  let μ := simWorldLaw v2EquivF_comp n Q
  let P : Keys h → Plan I V n Q k := fun x => build (publish d x)
  have hlinks := covers_of_openings d build w link
  have hopen := opening_probability d build meter U hlinks paid pre cr
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Knowledge soundness
    dsimp only [μ_real]
    rw [mass_realCampaign_of_iff keyLaw d build w
        (badSoundEvent d build w)
        (fun x v => ¬ V2.Campaign.explained (P x).family (P x).client (P x).submit (w x) v)
        (fun _ => Iff.rfl)]
    rw [jointMass_eq_avg M.keysUniform]
    refine le_min ((avg_mono (fun x => yes_le_one _)).trans_eq (avg_const 1)) ?_
    refine (avg_mono fun x => ?_).trans_eq (avg_const (overhead n Q))
    exact ((V2.Campaign.sound (P x).family (P x).client (P x).submit (tgt x)
      (w x) (M.active x) (M.realWitnesses x) (geom x)
      0 0 (fun _ => False) (V2.Campaign.Checks.noViolation _ _ _ _)).2.1).trans (min_le_right _ _)
  · -- (a) ∨ (b) combined
    dsimp only [μ_real]
    rw [mass_realCampaign_of_iff keyLaw d build w
        (fun p => badSoundEvent d build w p ∨ badRedirectEvent d build tgt p)
        (fun x v => ¬ V2.Campaign.explained (P x).family (P x).client (P x).submit (w x) v ∨
          redirect (Q := Q) (P x).family (P x).submit (tgt x) v)
        (fun _ => Iff.rfl)]
    rw [jointMass_eq_avg M.keysUniform]
    refine le_min ((avg_mono (fun x => yes_le_one _)).trans_eq (avg_const 1)) ?_
    have hper : ∀ x,
        mass (realView (P x).family (P x).client (w x))
          (fun v => ¬ explained (P x).family (P x).client (P x).submit (w x) v ∨
            redirect (Q := Q) (P x).family (P x).submit (tgt x) v) ≤
        mass μ (W d build x) + overhead n Q := by
      intro x
      refine (simulate (P x).family (P x).client k (w x) (M.active x)
        (M.realWitnesses x) _).trans ?_
      refine add_le_add (onSupport μ _ _ fun sw hsup ⟨hbad, hok⟩ => ?_) le_rfl
      have hexp : explained (P x).family (P x).client (P x).submit (w x)
          (seen (P x).family (P x).client sw) :=
        ⟨replayValid (P x).family (P x).submit (w x) (geom x) _, sw, hsup, rfl, hok⟩
      exact general_diverted_hit (P x).family (P x).client (P x).submit (tgt x) (htgt x) sw
        ⟨hok, hbad.resolve_left fun no => no hexp⟩
    have havg := (avg_mono hper).trans_eq (by rw [avg_add, avg_const])
    unfold pin2ModelBound
    linarith
  · -- (c) Campaign privacy
    rw [privacyBoundOfFree_pin2_eq]
    unfold μ_real μ_sim realCampaign simCampaign
    refine PrivateDraws.constant keyLaw _ _ fun x => ?_
    exact Close.map (campaignPrivacy v2EquivF_comp (P x).family (w x) (M.active x)
      (record (P x).client [] []) Q 0 0 (by omega) (M.realWitnesses x)) (fun out => (x, out))

#print axioms mass_realCampaign_view
#print axioms mass_simTapeJoint_eq_avg
#print axioms simulate_of_close
#print axioms general_diverted_hit
#print axioms no_unearned_acceptance_of_explained
#print axioms derived_pin3_of_not_badDupNote
#print axioms secure_conditional
#print axioms secure_source_pin2
#print axioms secure_translated_pin2
#print axioms secure_pin2

/- PIN-3 uses the same privacy coupling and joint probability space.
We specialise the reductions to the new acceptance predicate. -/
namespace Bridge

theorem simulate_of_close {I V : Type} {n Q : ℕ}
    (family : I → PublicPayment) (client : Client I V n Q) (k : ℕ)
    (realDist : PMF (CampaignOut I V))
    (hpriv : Close realDist (Wire.interact v2EquivF_comp family (record client [] []) start)
      (Joint.campaignBound n Q 0 0))
    (P : View I → Prop) :
    mass (realDist.map projectView) P ≤
      mass (simWorldLaw v2EquivF_comp n Q)
        (fun sw => P (seen family client sw) ∧ V2.Campaign.Pin3.batchOK family client k sw) +
      overhead n Q := by
  have priv := Close.map hpriv projectView
  have disj : DisjointDom (traceStore []) start := fun _ h => by
    unfold traceStore at h; simp [List.lookup] at h
  have tx0 : TxOnly family start [] [] := fun _ h => by unfold start at h; simp at h
  have cp := Close_interact_coupled v2EquivF_comp family client [] start [] [] [] disj tx0
  rw [combineStore_empty_start] at cp
  let μ := simWorldLaw v2EquivF_comp n Q
  have eq : coupledInteract v2EquivF_comp family client [] start [] [] [] =
      μ.map (fun sw => (sim family client sw).toSimState) := by
    rw [coupledInteract_eq_simTape_exec]
    unfold μ simWorldLaw
    rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ω
    rw [PMF.map_comp]; rfl
  have h1 : mass (realDist.map projectView) P ≤ mass μ (fun sw => P (seen family client sw)) +
      (Joint.campaignBound n Q 0 0 + 1124 * (n : ℝ) * ((Q : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ)) := by
    have h := priv.trans cp (PMF.pure ∘ fun v => decide (P v))
    rw [eq, PMF.map_comp] at h
    rw [add_comm]
    apply sub_le_iff_le_add.mp
    change |mass (realDist.map projectView) P -
      mass (μ.map ((fun st => (st.tr_ask, st.qs)) ∘ fun sw => (sim family client sw).toSimState)) P| ≤ _ at h
    unfold V2.Campaign.mass at h
    rw [PMF.map_comp, PMF.map_comp] at h
    unfold V2.Campaign.mass
    rw [PMF.map_comp]
    simpa only [List.length_nil, Nat.cast_zero, zero_add, Function.comp_def, V2.Campaign.seen] using!
      (abs_sub_le_iff.mp h).1
  have tx := prob_txDigestHit_le v2EquivF_comp family client
  rw [eq, PMF.map_comp] at tx
  have h2 := splitMass μ (fun sw => P (seen family client sw))
    (fun sw => P (seen family client sw) ∧ V2.Campaign.Pin3.batchOK family client k sw)
    (fun sw => TxDigestHit (sim family client sw).toSimState ∨ V2.Campaign.Pin3.missing family client sw)
    (fun sw hp => or_iff_not_imp_right.mpr fun hn =>
      ⟨hp, V2.Campaign.Pin3.allBatches family client k sw (fun h => hn (.inl h)) (fun h => hn (.inr h))⟩)
  have h3 := (splitMass μ _ (fun sw => TxDigestHit (sim family client sw).toSimState)
      (V2.Campaign.Pin3.missing family client) (fun _ h => h)).trans (add_le_add tx (V2.Campaign.Pin3.missingMass family client))
  unfold overhead
  refine h1.trans ((add_le_add_left (h2.trans (add_le_add_right h3 _)) _).trans_eq ?_)
  unfold μ V2.Campaign.mass
  ring

theorem general_diverted_hit {I V : Type} {n Q k : ℕ}
    (family : I → PublicPayment) (client : Client I V n Q)
    (submit : View I → Fin k → Offer) (tgt : I → Offer → Prop)
    (hsame : ∀ j a, tgt j a → a.pay.nullifier = (family j).data.nullifier)
    (sw : Tape n Q)
    (hdiv : V2.Campaign.Pin3.diverted family client submit tgt sw) :
    hit family client submit sw := by
  obtain ⟨ok, i, acc, fr, j, hj, htgt⟩ := hdiv
  let v := seen family client sw
  let z := (sim family client sw).tr_pure_final
  have batch := ok 1 (by have := i.isLt; omega) (fun _ => submit v i) (fun _ => ⟨fr, acc⟩)
  obtain ⟨_, y, got, valid, _⟩ := batch.1 0
  have eq : (runBatch z (submit v)).val i = some y := by
    rw [runBatch, V2.Cost.CostM.bind_val, V2.Cost.CostM.tabM_val] at got ⊢
    exact got
  refine ⟨j, hj, i, V2.Redirect.opening y, congrArg (Option.map V2.Redirect.opening) eq,
    (opened valid.1).trans (hsame j (submit v i) htgt)⟩

/-! ## 3. Bad Events on the Single Joint Probability Space -/

def badSoundEvent {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family) :
    Keys h × CampaignOut I V → Prop :=
  fun p =>
    let b := build (publish d p.1)
    ¬ V2.Campaign.Pin3.explained b.family b.client b.submit (w p.1) (projectView p.2)

def badRedirectEvent {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (tgt : Keys h → I → Offer → Prop) :
    Keys h × CampaignOut I V → Prop :=
  fun p =>
    let b := build (publish d p.1)
    V2.Campaign.Pin3.redirect (Q := Q) b.family b.submit (tgt p.1) (projectView p.2)

def derivedPin3Safe {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k}
    (S : Setting schedule build)
    (x : Keys h) (v : View I) : Prop :=
  let b := build (publish schedule x)
  ∃ sw : Tape n Q,
    sw ∈ (simWorldLaw v2EquivF_comp n Q).support ∧
    seen b.family b.client sw = v ∧
    V2.Campaign.Pin3.batchOK b.family b.client k sw ∧
    LedgerValid (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) (derivedLedgerOfTape S x sw) ∧
    NoEmptyCommitment modelPoseidon24Ops (derivedLedgerOfTape S x sw) ∧
    ¬ dupNoteHit modelPoseidon24Ops (derivedLedgerOfTape S x sw) (S.dupClaim v)

def badDupNoteEvent {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k}
    (S : Setting schedule build) :
    Keys h × CampaignOut I V → Prop :=
  fun p => ¬ derivedPin3Safe S p.1 (projectView p.2)

theorem no_unearned_acceptance_of_explained {I V : Type} {h m n Q k : ℕ}
    (d : Schedule h m) (build : Public h m → Plan I V n Q k)
    (w : ∀ x, HonestData (build (publish d x)).family)
    (p : Keys h × CampaignOut I V)
    (hok : ¬ badSoundEvent d build w p) (i : Fin k)
    (hacc : V2.Campaign.Pin3.accepts Q (projectView p.2).1 ((build (publish d p.1)).submit (projectView p.2) i)) :
    ∃ y, Pin3AirRelation ((build (publish d p.1)).submit (projectView p.2) i).pay.toStatement
      v2Geometry y :=
  V2.Campaign.Pin3.explained_valid _ _ _ (w p.1) (projectView p.2) (Classical.not_not.mp hok) i hacc

theorem derived_pin3_of_not_badDupNote {I V : Type} {h m n Q k : ℕ}
    {schedule : Schedule h m} {build : Public h m → Plan I V n Q k}
    (S : Setting schedule build)
    (p : Keys h × CampaignOut I V)
    (hok : ¬ badDupNoteEvent S p) :
    ∃ sw : Tape n Q,
      sw ∈ (simWorldLaw v2EquivF_comp n Q).support ∧
      seen (build (publish schedule p.1)).family (build (publish schedule p.1)).client sw =
        projectView p.2 ∧
      V2.Campaign.Pin3.batchOK (build (publish schedule p.1)).family (build (publish schedule p.1)).client k sw ∧
      LedgerValid (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) (derivedLedgerOfTape S p.1 sw) ∧
      NoEmptyCommitment modelPoseidon24Ops (derivedLedgerOfTape S p.1 sw) ∧
      ¬ dupNoteHit modelPoseidon24Ops (derivedLedgerOfTape S p.1 sw)
        (S.dupClaim (projectView p.2)) :=
  Classical.not_not.mp hok

/-! ## 4. Shared Core Proof for Any Privacy-Close Campaign Distribution -/

private theorem secure_of_close {I V : Type} {h m n Q k U : ℕ}
    {schedule : Schedule h m}
    {build : Public h m → Plan I V n Q k}
    {ownerMeter : Meter h m k (Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Tape n Q) SaltCollisionPair}
    (S : Setting schedule build)
    (W : WorkAccounting schedule build (derivedLedgerOfTape S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (hkeys : WalletKeysIndependentUniform keyLaw)
    (dist : Keys h → PMF (CampaignOut I V))
    (hpriv : ∀ x,
      Close (dist x)
        (Wire.interact v2EquivF_comp (build (publish schedule x)).family
          (record (build (publish schedule x)).client [] []) start)
        (Joint.campaignBound n Q 0 0))
    (C : CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    let μ_real := jointCampaign keyLaw dist
    let μ_sim := simCampaign keyLaw schedule build
    let t := work n Q k U
    -- (a) Knowledge soundness / no unearned acceptance
    (mass μ_real (badSoundEvent schedule build S.honestData) ≤ min 1 (overhead n Q)) ∧
    -- (b) No redirect of any honest proof (general same-nullifier predicate, remainder = 0)
    (mass μ_real (badRedirectEvent schedule build S.redirectTarget) ≤
      min 1 (overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ))) ∧
    -- (c) Campaign privacy (full observable output) + PIN-3 8,246-cell numerical comparison
    (Close μ_real μ_sim (privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
      pin3PrivacyBound n Q 0 0 ≤ privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
    -- (d) PIN-3 empty-slot exclusion and duplicate-note bound
    (mass μ_real (badDupNoteEvent S) ≤
      min 1 (overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ))) ∧
    -- (e) Joint upper bound
    (mass μ_real (fun p =>
        badSoundEvent schedule build S.honestData p ∨
        badRedirectEvent schedule build S.redirectTarget p ∨
        badDupNoteEvent S p) ≤
      min 1 (modelBound n Q k U h m)) := by
  intro μ_real μ_sim t
  let μ := simWorldLaw v2EquivF_comp n Q
  let P : Keys h → Plan I V n Q k := fun x => build (publish schedule x)
  have hlinks : covers schedule build :=
    covers_of_openings schedule build S.honestData S.honestLink
  -- Reduction probability bounds from the three named cryptographic assumptions:
  have hOwner :
      avg (fun x => mass μ (fun sw => guessed x (algorithm build (publish schedule x) sw))) ≤
        (ownerBound t h m : ℝ) :=
    C.ownerNfPre schedule μ (algorithm build) t
      (chargedAll schedule build ownerMeter U W.ownerAccounted)
  have hNf :
      avg (fun x => mass μ (fun sw =>
        ∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)) ≤
        (crBound t : ℝ) := by
    rw [← mass_simTapeJoint_eq_avg hkeys]
    exact C.nullifierCR (simTapeJoint keyLaw n Q)
      (nfReduction schedule build S.dupClaim) t (W.nfAccounted keyLaw)
  have hSalt :
      avg (fun x => mass μ (fun sw =>
        ∃ pr, saltReduction schedule build (derivedLedgerOfTape S) S.dupClaim (x, sw) = some pr ∧
          pr.valid v2FaerieSaltSpec)) ≤
        (saltCRBound t : ℝ) := by
    rw [← mass_simTapeJoint_eq_avg hkeys]
    exact C.faerieSaltCR (simTapeJoint keyLaw n Q)
      (saltReduction schedule build (derivedLedgerOfTape S) S.dupClaim) t (W.saltAccounted keyLaw)
  -- Per-key deterministic reductions on `V2.Campaign.Pin3.batchOK` simulator tapes in `μ.support`:
  have hRedirStep : ∀ x sw,
      V2.Campaign.Pin3.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x)
        (seen (P x).family (P x).client sw) →
      V2.Campaign.Pin3.batchOK (P x).family (P x).client k sw →
      guessed x (algorithm build (publish schedule x) sw) ∨
      (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) := by
    intro x sw hred hok
    have hhit := general_diverted_hit (P x).family (P x).client (P x).submit (S.redirectTarget x)
      (S.redirectTarget_same_nullifier x) sw ⟨hok, hred⟩
    rcases hit_game schedule build hlinks x sw hhit with hg | hcl
    · exact Or.inl hg
    · exact Or.inr (nfReduction_of_clash schedule build S.dupClaim x sw hcl)
  have hDupStep : ∀ x sw, sw ∈ μ.support →
      ¬ derivedPin3Safe S x (seen (P x).family (P x).client sw) →
      V2.Campaign.Pin3.batchOK (P x).family (P x).client k sw →
      (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) ∨
      (∃ pr, saltReduction schedule build (derivedLedgerOfTape S) S.dupClaim (x, sw) = some pr ∧
        pr.valid v2FaerieSaltSpec) := by
    intro x sw hsup hunsafe hok
    have hL := derivedLedgerOfTape_pin3_valid S x sw hok
    have hnoemp := pin3_no_empty_commitment modelPoseidon24Ops v2FaerieSaltSpec _ hL
    have hhit : dupNoteHit modelPoseidon24Ops (derivedLedgerOfTape S x sw)
        (S.dupClaim (seen (P x).family (P x).client sw)) := by
      by_contra hno
      exact hunsafe ⟨sw, hsup, rfl, hok, hL, hnoemp, hno⟩
    exact dupHit_gives_reduction v2FaerieSaltSpec schedule build (derivedLedgerOfTape S) S.dupClaim x sw hL hhit
  -- Assemble all five conjuncts:
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Knowledge soundness / no unearned acceptance
    dsimp only [μ_real]
    rw [mass_jointCampaign_of_iff keyLaw dist
        (badSoundEvent schedule build S.honestData)
        (fun x v => ¬ V2.Campaign.Pin3.explained (P x).family (P x).client (P x).submit (S.honestData x) v)
        (fun _ => Iff.rfl)]
    rw [jointMass_eq_avg hkeys]
    refine le_min
      ((avg_mono (fun x => yes_le_one _)).trans_eq (avg_const 1)) ?_
    refine (avg_mono fun x => ?_).trans_eq (avg_const (overhead n Q))
    refine (simulate_of_close (P x).family (P x).client k (dist x) (hpriv x) _).trans ?_
    have hsub : mass μ (fun sw =>
        ¬ V2.Campaign.Pin3.explained (P x).family (P x).client (P x).submit (S.honestData x)
          (seen (P x).family (P x).client sw) ∧
        V2.Campaign.Pin3.batchOK (P x).family (P x).client k sw) ≤ mass μ (fun _ => False) :=
      onSupport μ _ _ fun sw hsup ⟨hns, hok⟩ =>
        hns ⟨V2.Campaign.Pin3.replayValid (P x).family (P x).submit (S.honestData x) (S.honestGeom x) (S.honestExtra x) _,
          sw, hsup, rfl, hok⟩
    have h0 : mass μ (fun _ => False) = 0 := by
      unfold V2.Campaign.mass yes; simp
    linarith
  · -- (b) No redirect of any honest proof
    dsimp only [μ_real]
    rw [mass_jointCampaign_of_iff keyLaw dist
        (badRedirectEvent schedule build S.redirectTarget)
        (fun x v => V2.Campaign.Pin3.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v)
        (fun _ => Iff.rfl)]
    rw [jointMass_eq_avg hkeys]
    refine le_min ((avg_mono (fun x => yes_le_one _)).trans_eq (avg_const 1)) ?_
    have hper : ∀ x,
        mass ((dist x).map projectView)
          (fun v => V2.Campaign.Pin3.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v) ≤
        mass μ (fun sw => guessed x (algorithm build (publish schedule x) sw)) +
        mass μ (fun sw => ∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) +
        overhead n Q := by
      intro x
      refine (simulate_of_close (P x).family (P x).client k (dist x) (hpriv x) _).trans ?_
      refine add_le_add ?_ le_rfl
      exact splitMass μ _ _ _ fun sw h => hRedirStep x sw h.1 h.2
    have havg := (avg_mono hper).trans_eq (by rw [avg_add, avg_add, avg_const])
    linarith
  · -- (c) Campaign privacy on the full observable output + PIN-3 certified privacy bound
    refine ⟨?_, pin3PrivacyBound_le_pin2 n Q 0 0⟩
    rw [privacyBoundOfFree_pin2_eq]
    unfold μ_real μ_sim jointCampaign simCampaign
    refine PrivateDraws.constant keyLaw _ _ fun x => ?_
    exact Close.map (hpriv x) (fun out => (x, out))
  · -- (d) PIN-3 empty-slot exclusion and duplicate-note bound
    dsimp only [μ_real]
    rw [mass_jointCampaign_of_iff keyLaw dist
        (badDupNoteEvent S)
        (fun x v => ¬ derivedPin3Safe S x v)
        (fun _ => Iff.rfl)]
    rw [jointMass_eq_avg hkeys]
    refine le_min ((avg_mono (fun x => yes_le_one _)).trans_eq (avg_const 1)) ?_
    have hper : ∀ x,
        mass ((dist x).map projectView)
          (fun v => ¬ derivedPin3Safe S x v) ≤
        mass μ (fun sw => ∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) +
        mass μ (fun sw =>
          ∃ pr, saltReduction schedule build (derivedLedgerOfTape S) S.dupClaim (x, sw) = some pr ∧
            pr.valid v2FaerieSaltSpec) +
        overhead n Q := by
      intro x
      refine (simulate_of_close (P x).family (P x).client k (dist x) (hpriv x) _).trans ?_
      refine add_le_add ?_ le_rfl
      have hsub :
          mass μ (fun sw => ¬ derivedPin3Safe S x (seen (P x).family (P x).client sw) ∧
            V2.Campaign.Pin3.batchOK (P x).family (P x).client k sw) ≤
          mass μ (fun sw =>
            (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) ∨
            (∃ pr, saltReduction schedule build (derivedLedgerOfTape S) S.dupClaim (x, sw) = some pr ∧
              pr.valid v2FaerieSaltSpec)) :=
        onSupport μ _ _ fun sw hsup ⟨hunsafe, hok⟩ => hDupStep x sw hsup hunsafe hok
      exact hsub.trans (splitMass μ _ _ _ fun _ h => h)
    have havg := (avg_mono hper).trans_eq (by rw [avg_add, avg_add, avg_const])
    linarith
  · -- (e) Combined union event bounded by ONE unified bound `modelBound`
    dsimp only [μ_real]
    rw [mass_jointCampaign_of_iff keyLaw dist
        (fun p =>
          badSoundEvent schedule build S.honestData p ∨
          badRedirectEvent schedule build S.redirectTarget p ∨
          badDupNoteEvent S p)
        (fun x v =>
          ¬ V2.Campaign.Pin3.explained (P x).family (P x).client (P x).submit (S.honestData x) v ∨
          V2.Campaign.Pin3.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v ∨
          ¬ derivedPin3Safe S x v)
        (fun _ => Iff.rfl)]
    rw [jointMass_eq_avg hkeys]
    refine le_min ((avg_mono (fun x => yes_le_one _)).trans_eq (avg_const 1)) ?_
    have hper : ∀ x,
        mass ((dist x).map projectView)
          (fun v =>
            ¬ V2.Campaign.Pin3.explained (P x).family (P x).client (P x).submit (S.honestData x) v ∨
            V2.Campaign.Pin3.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v ∨
            ¬ derivedPin3Safe S x v) ≤
        mass μ (fun sw => guessed x (algorithm build (publish schedule x) sw)) +
        mass μ (fun sw => ∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) +
        mass μ (fun sw =>
          ∃ pr, saltReduction schedule build (derivedLedgerOfTape S) S.dupClaim (x, sw) = some pr ∧
            pr.valid v2FaerieSaltSpec) +
        overhead n Q := by
      intro x
      refine (simulate_of_close (P x).family (P x).client k (dist x) (hpriv x) _).trans ?_
      refine add_le_add ?_ le_rfl
      have hsub :
          mass μ (fun sw =>
            (¬ V2.Campaign.Pin3.explained (P x).family (P x).client (P x).submit (S.honestData x)
                (seen (P x).family (P x).client sw) ∨
              V2.Campaign.Pin3.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x)
                (seen (P x).family (P x).client sw) ∨
              ¬ derivedPin3Safe S x (seen (P x).family (P x).client sw)) ∧
            V2.Campaign.Pin3.batchOK (P x).family (P x).client k sw) ≤
          mass μ (fun sw =>
            (guessed x (algorithm build (publish schedule x) sw) ∨
              (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)) ∨
            (∃ pr, saltReduction schedule build (derivedLedgerOfTape S) S.dupClaim (x, sw) = some pr ∧
              pr.valid v2FaerieSaltSpec)) := by
        refine onSupport μ _ _ fun sw hsup ⟨hbad, hok⟩ => ?_
        have hexp : V2.Campaign.Pin3.explained (P x).family (P x).client (P x).submit (S.honestData x)
            (seen (P x).family (P x).client sw) :=
          ⟨V2.Campaign.Pin3.replayValid (P x).family (P x).submit (S.honestData x) (S.honestGeom x) (S.honestExtra x) _,
            sw, hsup, rfl, hok⟩
        rcases hbad with hns | hred | hdup
        · exact absurd hexp hns
        · exact Or.inl (hRedirStep x sw hred hok)
        · rcases hDupStep x sw hsup hdup hok with hnf | hs
          · exact Or.inl (Or.inr hnf)
          · exact Or.inr hs
      refine hsub.trans ?_
      have h1 := splitMass μ _
        (fun sw => guessed x (algorithm build (publish schedule x) sw) ∨
          (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid))
        (fun sw =>
          ∃ pr, saltReduction schedule build (derivedLedgerOfTape S) S.dupClaim (x, sw) = some pr ∧
            pr.valid v2FaerieSaltSpec)
        (fun _ h => h)
      have h2 := splitMass μ
        (fun sw => guessed x (algorithm build (publish schedule x) sw) ∨
          (∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid))
        (fun sw => guessed x (algorithm build (publish schedule x) sw))
        (fun sw => ∃ pr, nfReduction schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)
        (fun _ h => h)
      linarith
    have havg := (avg_mono hper).trans_eq (by rw [avg_add, avg_add, avg_add, avg_const])
    unfold modelBound
    linarith

#print axioms no_unearned_acceptance_of_explained
#print axioms derived_pin3_of_not_badDupNote
end Bridge

/-- Running campaign with PIN-3 submissions, honest PIN-3 replay and
the concrete capacity-based salt schedule. -/
theorem secure_bridge_pin2 {I V : Type} {h m n Q k U : ℕ}
    {schedule : Schedule h m}
    {build : Public h m → Plan I V n Q k}
    {ownerMeter : Meter h m k (Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Tape n Q) SaltCollisionPair}
    (S : Bridge.Setting schedule build)
    (W : WorkAccounting schedule build (Bridge.derivedLedgerOfTape S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : RunningModellingPremises schedule build S.honestData keyLaw)
    (C : CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    let μ_run := runningCampaign keyLaw schedule build S.honestData M.seedLaw
    let μ_sim := simCampaign keyLaw schedule build
    let t := work n Q k U
    -- (a) Knowledge soundness / no unearned acceptance
    (mass μ_run (Bridge.badSoundEvent schedule build S.honestData) ≤ min 1 (overhead n Q)) ∧
    -- (b) No redirect of any honest proof (general same-nullifier predicate, remainder = 0)
    (mass μ_run (Bridge.badRedirectEvent schedule build S.redirectTarget) ≤
      min 1 (overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ))) ∧
    -- (c) multirho running-counter campaign privacy + PIN-3 8,246-cell numerical comparison
    (Close μ_run μ_sim (privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
      pin3PrivacyBound n Q 0 0 ≤ privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) ∧
    -- (d) PIN-3 empty-slot exclusion and duplicate-note bound
    (mass μ_run (Bridge.badDupNoteEvent S) ≤
      min 1 (overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ))) ∧
    -- (e) Joint upper bound
    (mass μ_run (fun p =>
        Bridge.badSoundEvent schedule build S.honestData p ∨
        Bridge.badRedirectEvent schedule build S.redirectTarget p ∨
        Bridge.badDupNoteEvent S p) ≤
      min 1 (modelBound n Q k U h m)) :=
  Bridge.secure_of_close S W keyLaw M.keysUniform
    (fun x => V2.MultiRho.runWith V2.MultiRho.traceOrder v2EquivF_comp
      (build (publish schedule x)).family (S.honestData x)
      (record (build (publish schedule x)).client [] []) (M.seedLaw x))
    (fun x => V2.MultiRho.runningPrivacy v2EquivF_comp
      (build (publish schedule x)).family (S.honestData x)
      (record (build (publish schedule x)).client [] []) (M.seedLaw x) (M.seedEntropy x)
      Q 0 0 (by omega) (M.rustMasked x))
    C

#print axioms secure_bridge_pin2
end V2Model
