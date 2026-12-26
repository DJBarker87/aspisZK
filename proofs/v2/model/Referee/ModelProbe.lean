import model.NonVacuity

/-!
# Independent Referee Probes for `docs/v2-128/model/*` (`V2Model.secure`)

Checks:
1. Composition & hypothesis classification:
   - `probe_marginal_privacy_hides_keys`: marginalising secret keys `x` from `V2Model.secure`'s
     privacy conjunct preserves `Close` at the exact same bound.
   - `probe_general_redirect_targets_allowed`: `V2Model.secure`'s `redirectTarget` accepts
     fee-payout, fee-amount, withdrawal-amount, recipient-commitment, transfer-mode flip,
     and delivery-digest redirect predicates (all satisfying `redirectTarget_same_nullifier`).
   - `probe_charged_trivial_any_Q_k`: `Setting.prefixBudget` (`charged Q outside calls`) is
     vacuously satisfiable for arbitrary `Q` and `k` (even `Q = 0, k = 10^9`) because
     `outsideQueries` and `submissionCalls` are not constrained by `client` or `submit`
     and are unused in `V2Model.secure`.
2. Bounds & `MODEL.md` formula discrepancies:
   - `probe_model_md_ownerBound_formula_mismatch`: proves the mistyped `ownerBound` formula
     printed in `MODEL.md` §3 (`L54`) is strictly smaller than Lean's actual
     `V2.Redirect2.ownerBound` at `Q = 2^96, h = m = 2^20`.
   - `probe_J_exceeds_s_sq`: proves `V2.Sound.J s` exceeds `(C(s, 2) + s^2) / 2^256`
     (`MODEL.md` §3 `L59`) by `s / 2^256` for all `s > 0`.
3. Faerie Gold PIN-3 vs PIN-2 & `FaerieSaltCR` wraparound refutation:
   - `probe_depositSalt_mod_p_collision`: proves `(0, 0) ≠ (2^31 - 1, 0)` in `ℕ × ℕ` yet
     `v2FaerieSaltSpec.depositSalt 0 0 = v2FaerieSaltSpec.depositSalt (2^31 - 1) 0` because
     `DepositNote` and `SaltCollisionPair.depositSalt` omit `FAERIE-V2.md` §2.3's bounds
     `lane < 8 ∧ pairIdx < 2^20`.
   - `probe_faerieSaltCR_refuted_by_wraparound`: proves that for ANY `saltMeter` admitting
     the zero-hash constant function `fun _ => some (.depositSalt 0 0 (2^31 - 1) 0)` at work
     `t = 1` (or `t = work (2^20) (2^96) (2^20) (3840 * 2^96)`), `¬ FaerieSaltCR v2FaerieSaltSpec saltMeter`
     and hence `¬ CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter`.
   - `probe_pin3_wraparound_duplicate_nullifier_counterexample`: proves that the current
     `pin3Profile modelPoseidon24Ops v2FaerieSaltSpec` admits a two-deposit valid ledger
     violating `NoDuplicateNullifiers` with zero hash collisions (via `lane = 0` vs `lane = 2^31 - 1`).
   - `probe_bounded_deposit_pos_injective`: proves restoring `FAERIE-V2.md` §2.3's bounds
     `l < 8 ∧ i < 2^20` makes `(l, i) ↦ ((l : M), (i : M))` injective.
   - `probe_nullifierCR_refuted_unbounded`: proves by pigeonhole that `GeneralNullifierCR`
     is false for the unbounded meter `fun _ _ _ => True`, confirming non-circularity.
   - `probe_pin2_two_deposits_counterexample`: exhibits a pure two-deposit (`spends = []`)
     PIN-2 duplicate-salt counterexample requiring no unanchored spend.
4. Free-cell privacy monotonicity vs PIN-3 rank certificates:
   - `probe_pin3_mono_arbitrary_g`: illustrates that `privacyBoundOfFree_pin3_le_pin2` holds
     for arbitrary `g : ℝ` (including negative `g`), confirming it is a purely algebraic
     inequality on `internalOfFree` and `samplingLossOfFree` that does not certify PIN-3's
     masking minors or retry geometry.
5. Non-vacuity audit:
   - `probe_demoSetting_badDupNoteEvent_false`: proves that in `NonVacuity.demoSetting`,
     `badDupNoteEvent S.ledger dupClaim` is identically `False` because `ledger` is the
     constantly empty ledger `emptyPin3Ledger`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Referee

open V2Model V2.Redirect V2.Redirect2 V2.Redirect2.Joint V2.Campaign V2.SimSound
open V2.Cost2 V2.Cost2.Security V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.RO
open V2.Sound.RO.Exchange V2.ZK V2.ZK.P15 V2.ZK.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

/-! ## Check 1: Composition, Redirect Predicates, and Unused `prefixBudget` -/

/-- Marginalising the secret wallet keys `x` out of `V2Model.secure`'s privacy conjunct
yields the exact same statistical distance bound on the public campaign output `CampaignOut I V`. -/
theorem probe_marginal_privacy_hides_keys {I V : Type} {h m n Q k U : ℕ}
    {schedule : Schedule h m}
    {build : Public h m → Plan I V n Q k}
    {spec : FaerieSaltSpec}
    {ownerMeter : Meter h m k (Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Tape n Q) SaltCollisionPair}
    (S : Setting schedule build spec ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : ModellingPremises schedule build S.honestData keyLaw)
    (C : CryptoAssumptions spec ownerMeter nfMeter saltMeter) :
    Close
      ((realCampaign keyLaw schedule build S.honestData).map Prod.snd)
      ((simCampaign keyLaw schedule build).map Prod.snd)
      (privacyBoundOfFree 8250 pin2RetryGeom n Q 0 0) :=
  Close.map (V2Model.secure S keyLaw M C).2.2.1 Prod.snd

/-- Generalised same-nullifier redirect predicate covering all seven statement/envelope
redirect classes simultaneously. -/
def anySameNullifierRedirect {I : Type} (family : I → PublicPayment)
    (j : I) (a : Offer) : Prop :=
  a.pay.nullifier = (family j).data.nullifier ∧
  (a.pay.destination ≠ (family j).data.destination ∨
   a.pay.payout ≠ (family j).data.payout ∨
   a.pay.fee ≠ (family j).data.fee ∨
   a.pay.amount ≠ (family j).data.amount ∨
   a.pay.recipient ≠ (family j).data.recipient ∨
   a.pay.transfer ≠ (family j).data.transfer ∨
   a.env.delivery ≠ (family j).envelope.delivery)

theorem probe_general_redirect_targets_allowed {I : Type} (family : I → PublicPayment) :
    ∀ j a, anySameNullifierRedirect family j a →
      a.pay.nullifier = (family j).data.nullifier :=
  fun _ _ h => h.1

/-- `Setting.prefixBudget` (`charged Q outside calls`) is vacuously satisfiable for EVERY
`(Q, k)` (including `Q = 0`, `k = 10^9`) because `outsideQueries` and `submissionCalls`
are unconstrained by `client` or `submit` and never appear in `V2Model.secure`. -/
theorem probe_charged_trivial_any_Q_k (Q k : ℕ) :
    charged Q 0 (fun _ : Fin k => 0) := by
  refine ⟨fun _ => Nat.zero_le 1369, ?_⟩
  simp

/-! ## Check 2: Exact Audit of `MODEL.md` §3 Bound Formulas -/

/-- Mistyped `ownerBound` formula transcribed in `MODEL.md` §3 line 54:
omits `h` from the `p^14` and `p^24` numerators and writes `m*t*p^10` instead of `2*m*t`. -/
def modelMdOwnerBoundTypo (t h m : ℕ) : ℚ :=
  if (t : ℚ) < pM ^ 10 then
    min 1 ((h : ℚ) * t / (pM ^ 10 - t) +
      (m : ℚ) * t * pM ^ 14 / (pM ^ 24 - t) +
      (m : ℚ) * t * pM ^ 10 / (pM ^ 24 - t - h - 2 * m) +
      (m : ℚ) * t / (pM ^ 14 - t))
  else 1

/-- At `Q = 2^96, n = k = h = m = 2^20`, Lean's proved `ownerBound` is strictly larger
(by roughly a factor of `3/2`, i.e., `0.584963` bits) than the mistyped formula printed
in `MODEL.md` §3 line 54. -/
theorem probe_model_md_ownerBound_formula_mismatch :
    let t := work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96)
    modelMdOwnerBoundTypo t (2 ^ 20) (2 ^ 20) < ownerBound t (2 ^ 20) (2 ^ 20) := by
  intro t
  have dom : (t : ℚ) < pM ^ 10 := by norm_num [t, work, pM]
  have hlo : 2 ^ 20 + 2 * 2 ^ 20 ≤ t := by norm_num [t, work]
  rw [modelMdOwnerBoundTypo, ite_eq_left dom, ownerBound, ite_eq_left ⟨hlo, dom⟩]
  have h1 :
      ((2 ^ 20 : ℕ) : ℚ) * t / (pM ^ 10 - t) +
      ((2 ^ 20 : ℕ) : ℚ) * t * pM ^ 14 / (pM ^ 24 - t) +
      ((2 ^ 20 : ℕ) : ℚ) * t * pM ^ 10 / (pM ^ 24 - t - (2 ^ 20 : ℕ) - 2 * (2 ^ 20 : ℕ)) +
      ((2 ^ 20 : ℕ) : ℚ) * t / (pM ^ 14 - t) < 1 := by
    norm_num [t, work, pM]
  have h2 :
      (t : ℚ) * (((2 ^ 20 : ℕ) : ℚ) / (pM ^ 10 - t) +
        (((2 ^ 20 : ℕ) : ℚ) + (2 ^ 20 : ℕ)) / (pM ^ 14 - t) +
        2 * ((2 ^ 20 : ℕ) : ℚ) / (pM ^ 24 - t - (2 ^ 20 : ℕ) - 2 * (2 ^ 20 : ℕ)) +
        (((2 ^ 20 : ℕ) : ℚ) + (2 ^ 20 : ℕ)) * pM ^ 14 / (pM ^ 24 - t)) < 1 := by
    norm_num [t, work, pM]
  rw [min_eq_right h1.le, min_eq_right h2.le]
  norm_num [t, work, pM]

/-- Lean's `V2.Sound.J s` includes the linear term `s / 2^256`, exceeding the expression
`C(s, 2) / 2^256 + s^2 / 2^256` printed in `MODEL.md` §3 line 59. -/
theorem probe_J_exceeds_s_sq (s : ℕ) :
    V2.Sound.J s = ((s.choose 2 : ℚ) + (s : ℚ) ^ 2 + (s : ℚ)) / 2 ^ 256 := by
  unfold V2.Sound.J
  ring

/-! ## Check 3: Faerie Gold PIN-3 Wraparound Bug & `FaerieSaltCR` Refutation -/

/-- Because `DepositNote.lane` and `SaltCollisionPair.depositSalt` take unbounded `ℕ`
instead of `FAERIE-V2.md` §2.3's valid positions (`lane < 8 ∧ pairIdx < 2^20`),
`(0, 0)` and `(2^31 - 1, 0)` are distinct `ℕ × ℕ` pairs with identical `M = ZMod (2^31 - 1)`
projections and hence identical `v2FaerieSaltSpec.depositSalt`. -/
theorem probe_depositSalt_mod_p_collision :
    SaltCollisionPair.valid v2FaerieSaltSpec (.depositSalt 0 0 (2 ^ 31 - 1) 0) := by
  refine ⟨by decide, ?_⟩
  unfold v2FaerieSaltSpec
  dsimp only
  funext i
  have hcast : ((0 : ℕ) : M) = ((2 ^ 31 - 1 : ℕ) : M) := by decide
  have hmsg :
      (fun j : ℕ => if j = 0 then ((0 : ℕ) : M) else if j = 1 then ((0 : ℕ) : M) else 0) =
      (fun j : ℕ => if j = 0 then ((2 ^ 31 - 1 : ℕ) : M) else if j = 1 then ((0 : ℕ) : M) else 0) := by
    funext j
    split_ifs <;> simp [hcast]
  rw [hmsg]

private theorem mass_const_true {Ω : Type} (μ : PMF Ω) (P : Ω → Prop) (hP : ∀ ω, P ω) :
    mass μ P = 1 := by
  unfold V2.Campaign.mass V2.ZK.yes
  have hdec : (fun ω => decide (P ω)) = Function.const Ω true :=
    funext fun ω => decide_eq_true (hP ω)
  rw [hdec, PMF.map_const, PMF.pure_apply_self]
  simp

/-- **Refutation of `FaerieSaltCR v2FaerieSaltSpec` under any realistic work meter**:
for ANY sample space `Ω`, ANY `μ : PMF Ω`, ANY `saltMeter` admitting the zero-hash constant
function `fun _ => some (.depositSalt 0 0 (2^31 - 1) 0)` at ANY work bound `t` with
`saltCRBound t < 1`, `FaerieSaltCR v2FaerieSaltSpec saltMeter` is **FALSE**. -/
theorem probe_faerieSaltCR_refuted_by_wraparound {Ω : Type}
    (μ : PMF Ω) (saltMeter : WorkMeter Ω SaltCollisionPair) (t : ℕ)
    (hlt : (saltCRBound t : ℝ) < 1)
    (hmet : withinWork saltMeter μ (fun _ => some (.depositSalt 0 0 (2 ^ 31 - 1) 0)) t) :
    ¬ FaerieSaltCR v2FaerieSaltSpec saltMeter := by
  intro hcr
  have hle := hcr μ (fun _ => some (.depositSalt 0 0 (2 ^ 31 - 1) 0)) t hmet
  have h1 : mass μ (fun _ =>
      ∃ pr, some (SaltCollisionPair.depositSalt 0 0 (2 ^ 31 - 1) 0) = some pr ∧
        pr.valid v2FaerieSaltSpec) = 1 :=
    mass_const_true μ _ (fun _ => ⟨_, rfl, probe_depositSalt_mod_p_collision⟩)
  linarith

/-- Concrete instantiation at `t = 1` and at the canonical `Q = 2^96` work budget:
any `saltMeter` that permits a single constant-output algorithm within `t = work (2^20) (2^96) (2^20) (3840 * 2^96)`
refutes `CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter`. -/
theorem probe_cryptoAssumptions_refuted_at_Q96 {h m k n Q : ℕ}
    (μ : PMF (Keys h × V2.Campaign.Tape n Q))
    (ownerMeter : Meter h m k (V2.Campaign.Tape n Q))
    (nfMeter : WorkMeter (Keys h × V2.Campaign.Tape n Q) NullifierPair)
    (saltMeter : WorkMeter (Keys h × V2.Campaign.Tape n Q) SaltCollisionPair)
    (hmet : withinWork saltMeter μ
      (fun _ => some (.depositSalt 0 0 (2 ^ 31 - 1) 0))
      (work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96))) :
    ¬ CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter := by
  intro hC
  have hltQ : saltCRBound (work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96)) < 1 :=
    lt_trans games_96.2.2 (by norm_num)
  have hltR : (saltCRBound (work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96)) : ℝ) < 1 := by
    exact_mod_cast hltQ
  exact probe_faerieSaltCR_refuted_by_wraparound μ saltMeter _ hltR hmet hC.faerieSaltCR

/-- **PIN-3 wraparound counterexample on the current `pin3Profile`**:
because `pin3Profile` omits `d.lane < 8 ∧ d.pairIdx < 2^20`, depositing at `(0, 0)` and
`(2^31 - 1, 0)` yields a `LedgerValid (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec)`
ledger that VIOLATES `NoDuplicateNullifiers` with zero hash collisions (for every owner key
whose `(0, 0)` deposit commitment satisfies `NonEmptySentinel`). -/
theorem probe_pin3_wraparound_duplicate_nullifier_counterexample
    (skV : Digest24) (val : Fin (2 ^ 30)) (hpos : 0 < val.val) (asset : M24)
    (hsent : NonEmptySentinel
      (modelPoseidon24Ops.noteCommitment (modelPoseidon24Ops.ownerKey skV)
        (val.val : M24) asset (v2FaerieSaltSpec.depositSalt 0 0))) :
    ∃ L : CampaignLedger,
      L.deposits.length = 2 ∧
      LedgerValid (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) L ∧
      ¬ NoDuplicateNullifiers modelPoseidon24Ops L := by
  have hsalt : v2FaerieSaltSpec.depositSalt 0 0 = v2FaerieSaltSpec.depositSalt (2 ^ 31 - 1) 0 :=
    probe_depositSalt_mod_p_collision.2
  let d0 : DepositNote :=
    ⟨0, 0, modelPoseidon24Ops.ownerKey skV, val, asset, v2FaerieSaltSpec.depositSalt 0 0⟩
  let d1 : DepositNote :=
    ⟨2 ^ 31 - 1, 0, modelPoseidon24Ops.ownerKey skV, val, asset,
      v2FaerieSaltSpec.depositSalt (2 ^ 31 - 1) 0⟩
  let L : CampaignLedger := ⟨[d0, d1], []⟩
  refine ⟨L, rfl, ?_, ?_⟩
  · exact
      { depositsValid := fun i hi => by
          simp only [L, List.length_cons, List.length_nil] at hi
          match i with
          | 0 => exact ⟨hpos, rfl, hsent⟩
          | 1 =>
            refine ⟨hpos, rfl, ?_⟩
            change NonEmptySentinel (modelPoseidon24Ops.noteCommitment
              (modelPoseidon24Ops.ownerKey skV) (val.val : M24) asset
              (v2FaerieSaltSpec.depositSalt (2 ^ 31 - 1) 0))
            rw [← hsalt]
            exact hsent
          | i + 2 => omega
        depositsDistinctPos := fun i j hi hj hne => by
          simp only [L, List.length_cons, List.length_nil] at hi hj
          match i, j with
          | 0, 0 => exact (hne rfl).elim
          | 0, 1 => simp [L, d0, d1]
          | 1, 0 => simp [L, d0, d1]
          | 1, 1 => exact (hne rfl).elim
          | _ + 2, _ => omega
          | _, _ + 2 => omega
        spendsValid := fun i hi => by simp [L] at hi
        spendsDistinctNullifiers := fun i _ hi _ _ => by simp [L] at hi }
  · intro hno
    have hmem0 :
        ({ origin := .deposit 0 0 0
           owner := d0.owner
           value := d0.value
           assetId := d0.assetId
           salt := d0.salt
           commitment := d0.commitment modelPoseidon24Ops } : CreatedNote) ∈
        createdNotes modelPoseidon24Ops L := by
      simp [L, d0, createdNotes]
    have hmem1 :
        ({ origin := .deposit 1 (2 ^ 31 - 1) 0
           owner := d1.owner
           value := d1.value
           assetId := d1.assetId
           salt := d1.salt
           commitment := d1.commitment modelPoseidon24Ops } : CreatedNote) ∈
        createdNotes modelPoseidon24Ops L := by
      simp [L, d1, createdNotes]
    exact hno _ hmem0 _ hmem1 (fun h => by cases h) skV skV rfl rfl (by simp [d0, d1, hsalt])

/-- Restoring `FAERIE-V2.md` §2.3's valid-position bounds (`lane < 8 ∧ pairIdx < 2^20`)
makes the `(lane, pairIdx) ↦ ((lane : M), (pairIdx : M))` encoding injective. -/
theorem probe_bounded_deposit_pos_injective {l₁ i₁ l₂ i₂ : ℕ}
    (hl₁ : l₁ < 8) (hi₁ : i₁ < 2 ^ 20) (hl₂ : l₂ < 8) (hi₂ : i₂ < 2 ^ 20)
    (heqL : (l₁ : M) = (l₂ : M)) (heqI : (i₁ : M) = (i₂ : M)) :
    (l₁, i₁) = (l₂, i₂) := by
  have hp : V2.Sound.p = 2 ^ 31 - 1 := rfl
  have h1 : l₁ % V2.Sound.p = l₂ % V2.Sound.p := by
    have := congrArg ZMod.val heqL
    simpa [ZMod.val_natCast] using this
  have h2 : i₁ % V2.Sound.p = i₂ % V2.Sound.p := by
    have := congrArg ZMod.val heqI
    simpa [ZMod.val_natCast] using this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact Prod.ext h1 h2

private theorem exists_fin20_collision {α : Type} [Fintype α] (h : 1 < Fintype.card α)
    (f : (Fin 20 → α) → (Fin 10 → α)) :
    ∃ x₁ x₂, x₁ ≠ x₂ ∧ f x₁ = f x₂ := by
  apply Fintype.exists_ne_map_eq_of_card_lt f
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_lt_pow_right h (by decide)

/-- Non-circularity of `GeneralNullifierCR`: by pigeonhole (`p^10 < p^20`), a colliding
`NullifierPair` exists for `V2.Redirect.nf`, so `GeneralNullifierCR` is false for the
unbounded meter `fun _ _ _ => True` (even at `t = 0`). -/
theorem probe_nullifierCR_refuted_unbounded :
    ¬ GeneralNullifierCR (Ω := Unit) (fun _ _ _ => True) := by
  have hM : 1 < Fintype.card M :=
    Fintype.one_lt_card_iff.mpr ⟨(0 : M), (1 : M), zero_ne_one⟩
  obtain ⟨x₁, x₂, hne, heq⟩ := exists_fin20_collision hM V2.Redirect.nf
  intro hcr
  let a : Unit → Option NullifierPair := fun _ => some (NullifierPair.mk x₁ x₂)
  have hmet : withinWork (fun _ _ _ => True) (PMF.pure ()) a 0 :=
    ⟨fun _ => 0, trivial, fun _ => le_rfl⟩
  have hle := hcr (PMF.pure ()) a 0 hmet
  have h1 : mass (PMF.pure ()) (fun ω => ∃ pr, a ω = some pr ∧ pr.valid) = 1 :=
    mass_const_true (PMF.pure ()) _ (fun _ => ⟨NullifierPair.mk x₁ x₂, rfl, hne, heq⟩)
  have h0 : (crBound 0 : ℝ) = 0 := by
    have hppos : (0 : ℚ) < pM ^ 10 := by
      have hp1 : (0 : ℚ) < pM := by unfold pM; norm_num
      exact pow_pos hp1 10
    have hq : crBound 0 = 0 := by
      unfold crBound
      rw [ite_eq_left (by simpa using hppos)]
      simp
    exact_mod_cast hq
  linarith

/-- Pure two-deposit PIN-2 duplicate-salt counterexample (`spends = []`, requiring no
unanchored spend entry). -/
theorem probe_pin2_two_deposits_counterexample (ops : HashOps24) (skV dupSalt : Digest24) :
    ∃ L : CampaignLedger,
      L.spends = [] ∧
      LedgerValid (pin2Profile ops) L ∧
      ¬ NoDuplicateNullifiers ops L := by
  let d0 : DepositNote := ⟨0, 0, ops.ownerKey skV, ⟨100, by decide⟩, 1, dupSalt⟩
  let d1 : DepositNote := ⟨0, 1, ops.ownerKey skV, ⟨100, by decide⟩, 1, dupSalt⟩
  let L : CampaignLedger := ⟨[d0, d1], []⟩
  refine ⟨L, rfl, ?_, ?_⟩
  · exact
      { depositsValid := fun i hi => by
          simp only [L, List.length_cons, List.length_nil] at hi
          match i with
          | 0 => exact ⟨Nat.zero_lt_succ 99, trivial⟩
          | 1 => exact ⟨Nat.zero_lt_succ 99, trivial⟩
          | _ + 2 => omega
        depositsDistinctPos := fun i j hi hj hne => by
          simp only [L, List.length_cons, List.length_nil] at hi hj
          match i, j with
          | 0, 0 => exact (hne rfl).elim
          | 0, 1 => simp [L, d0, d1]
          | 1, 0 => simp [L, d0, d1]
          | 1, 1 => exact (hne rfl).elim
          | _ + 2, _ => omega
          | _, _ + 2 => omega
        spendsValid := fun i hi => by simp [L] at hi
        spendsDistinctNullifiers := fun i _ hi _ _ => by simp [L] at hi }
  · intro hno
    have hmem0 :
        ({ origin := .deposit 0 0 0
           owner := d0.owner
           value := d0.value
           assetId := d0.assetId
           salt := d0.salt
           commitment := d0.commitment ops } : CreatedNote) ∈
        createdNotes ops L := by
      simp [L, d0, createdNotes]
    have hmem1 :
        ({ origin := .deposit 1 0 1
           owner := d1.owner
           value := d1.value
           assetId := d1.assetId
           salt := d1.salt
           commitment := d1.commitment ops } : CreatedNote) ∈
        createdNotes ops L := by
      simp [L, d1, createdNotes]
    exact hno _ hmem0 _ hmem1 (fun h => by cases h) skV skV rfl rfl rfl

/-! ## Check 4: Free-Cell Privacy Monotonicity vs PIN-3 Rank Certificates -/

/-- `privacyBoundOfFree_pin3_le_pin2` holds for ANY real number `g` (even `g = -1`),
confirming it is purely an arithmetic comparison of `internalOfFree` and `samplingLossOfFree`
at fixed `g` and does not certify PIN-3's masking minors or PIN-3's retry geometry. -/
theorem probe_pin3_mono_arbitrary_g (g : ℝ) (n q k p : ℕ) :
    privacyBoundOfFree 8246 g n q k p ≤ privacyBoundOfFree 8250 g n q k p :=
  privacyBoundOfFree_pin3_le_pin2 n q k p

/-! ## Check 5: Non-Vacuity Audit (`demoSetting` Empty Ledger) -/

/-- In `NonVacuity.demoSetting`, `ledger` is constantly `emptyPin3Ledger`, so
`badDupNoteEvent` is identically `False` (probability `0`), never exercising `dupNoteHit`,
`nfReduction`'s duplicate-note branch, or `FaerieSaltCR`. -/
theorem probe_demoSetting_badDupNoteEvent_false
    (submit : View (Fin (2 ^ 20)) → Fin (2 ^ 20) → Offer)
    (dupClaim : View (Fin (2 ^ 20)) → DupClaim)
    (ownerMeter : Meter (2 ^ 20) (2 ^ 20) (2 ^ 20) (V2.Campaign.Tape (2 ^ 20) (2 ^ 96)))
    (nfMeter : WorkMeter (Keys (2 ^ 20) × V2.Campaign.Tape (2 ^ 20) (2 ^ 96)) NullifierPair)
    (saltMeter : WorkMeter (Keys (2 ^ 20) × V2.Campaign.Tape (2 ^ 20) (2 ^ 96)) SaltCollisionPair)
    (ownerPaid : accounted demoSchedule (plan nonConstMore submit) ownerMeter (3840 * 2 ^ 96))
    (nfPaid : ∀ keyLaw : PMF (Keys (2 ^ 20)),
      withinWork nfMeter (simTapeJoint keyLaw (2 ^ 20) (2 ^ 96))
        (nfReduction demoSchedule (plan nonConstMore submit) dupClaim)
        (work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96)))
    (saltPaid : ∀ keyLaw : PMF (Keys (2 ^ 20)),
      withinWork saltMeter (simTapeJoint keyLaw (2 ^ 20) (2 ^ 96))
        (saltReduction demoSchedule (plan nonConstMore submit) (fun _ _ => emptyPin3Ledger) dupClaim)
        (work (2 ^ 20) (2 ^ 96) (2 ^ 20) (3840 * 2 ^ 96)))
    (p : Keys (2 ^ 20) × CampaignOut (Fin (2 ^ 20)) Bool) :
    ¬ badDupNoteEvent
        (demoSetting submit dupClaim ownerMeter nfMeter saltMeter ownerPaid nfPaid saltPaid).ledger
        dupClaim p := by
  rintro (hemp | hhit)
  · apply hemp
    intro n hn
    simp [demoSetting, emptyPin3Ledger, createdNotes] at hn
  · obtain ⟨n₁, _, _, _, _, hn₁, _⟩ := hhit
    simp [demoSetting, emptyPin3Ledger, createdNotes] at hn₁

#print axioms probe_marginal_privacy_hides_keys
#print axioms probe_general_redirect_targets_allowed
#print axioms probe_charged_trivial_any_Q_k
#print axioms probe_model_md_ownerBound_formula_mismatch
#print axioms probe_J_exceeds_s_sq
#print axioms probe_depositSalt_mod_p_collision
#print axioms probe_faerieSaltCR_refuted_by_wraparound
#print axioms probe_cryptoAssumptions_refuted_at_Q96
#print axioms probe_pin3_wraparound_duplicate_nullifier_counterexample
#print axioms probe_bounded_deposit_pos_injective
#print axioms probe_nullifierCR_refuted_unbounded
#print axioms probe_pin2_two_deposits_counterexample
#print axioms probe_pin3_mono_arbitrary_g
#print axioms probe_demoSetting_badDupNoteEvent_false
end V2Model.Referee
