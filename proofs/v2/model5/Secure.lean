import model5.Guard

/-!
# Repaired PIN-3 Composed Security Theorems (`V2Model.Model5`)

Proves the repaired composed security theorems addressing `REFEREE-MODEL4.md` §6:
1. `V2Model.Model5.secure` (running-counter seeded prover)
2. `V2Model.Model5.secure_source` (conditional implementation prover under `RefinesUntilFailure`)

Both theorems retain uniform `keyLaw` averaging (`WalletKeysIndependentUniform keyLaw`),
publish the actual PIN-3 on-chain derived-salt commitments (`PublicPin3` + `OwnerNfPrePin3`),
guard honest witnesses by `goodKey : Keys h → Prop`, emit explicit `Outcome.sentinelAbort`
when `¬ goodKey x`, and establish:
- Exact safety bounds (a) soundness, (b) redirect, (d) empty-slot + duplicate-note, and
  (e1) joint safety union with ZERO abort degradation (because `sentinelAbort` fails closed
  without accepting any spend);
- Exact abort probability `mass μ isAbort = sentinelAbortMass keyLaw goodKey` and
  (e2) safety-or-abort union bounded by `min 1 (modelBound n Q k U h m + sentinelAbortMass)`;
- Both privacy guarantees: (c1) `Close μ μ_sim (pin3PrivacyBound n Q 0 0)` against the
  abort-matched simulator `simCampaign5` (witness-independent when `goodKey` depends only
  on `publishPin3`, e.g. `sentinelGood`), and (c2) `Close μ μ_sim_noAbort
  (pin3PrivacyBound n Q 0 0 + sentinelAbortMass keyLaw goodKey)` against the unconditional
  non-aborting simulator `simCampaign5NoAbort`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5

open V2.Redirect V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.SimSound3 V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open PMF
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

private theorem mass_nonneg_pmf {α : Type} (μ : PMF α) (P : α → Prop) : 0 ≤ mass μ P := by
  unfold V2.Campaign.mass V2.ZK.yes
  exact ENNReal.toReal_nonneg

private theorem onSupport5 {A : Type} (law : PMF A) (B C : A → Prop)
    (sub : ∀ a ∈ law.support, B a → C a) : mass law B ≤ mass law C := by
  unfold V2.Campaign.mass V2.ZK.yes
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_le_tsum
  intro a
  by_cases nz : law a = 0
  · simp [nz]
  by_cases b : B a
  · simp [b, sub a nz b]
  · simp [b]

private theorem mass_le_one {α : Type} (μ : PMF α) (P : α → Prop) : mass μ P ≤ 1 := by
  unfold V2.Campaign.mass V2.ZK.yes
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one (μ.map fun a => decide (P a)) true)

private theorem mass_or_abort {I V : Type} {h : ℕ}
    (keyLaw : PMF (Keys h)) (goodKey : Keys h → Prop)
    (dist : ∀ x, goodKey x → PMF (Live.CampaignOut I V))
    (E : Keys h × Outcome I V → Prop) (bound : ℝ)
    (hE : mass (jointCampaign5 keyLaw goodKey dist) E ≤ bound) :
    mass (jointCampaign5 keyLaw goodKey dist) (fun p => E p ∨ isAbort p) ≤
      min 1 (bound + sentinelAbortMass keyLaw goodKey) := by
  refine le_min (mass_le_one _ _) ?_
  have hsplit := splitMass (jointCampaign5 keyLaw goodKey dist)
    (fun p => E p ∨ isAbort p) E isAbort (fun _ h => h)
  rw [mass_jointCampaign5_abort] at hsplit
  linarith

/-- Shared core proof for any `GoodKey`-guarded PIN-3 campaign distribution whose
good-key branches are `pin3PrivacyBound n Q 0 0`-close to `Wire.interact`. -/
theorem secure5_of_close {I V : Type} {h m n Q k U : ℕ}
    {schedule : Pin3Schedule h m}
    {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    {ownerMeter : MeterPin3 h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair}
    (S : Setting5 schedule goodKey build)
    (W : WorkAccounting5 schedule build (derivedLedgerOfTape5 S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (hkeys : WalletKeysIndependentUniform keyLaw)
    (dist : ∀ x, goodKey x → PMF (Live.CampaignOut I V))
    (hpriv : ∀ x (hx : goodKey x),
      Close (dist x hx)
        (Wire.interact v2EquivF_comp (build (publishPin3 schedule x)).family
          (record (build (publishPin3 schedule x)).client [] []) start)
        (pin3PrivacyBound n Q 0 0))
    (C : CryptoAssumptions5 v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    let μ_real := jointCampaign5 keyLaw goodKey dist
    let μ_sim := simCampaign5 keyLaw schedule goodKey build
    let μ_sim_noAbort := simCampaign5NoAbort keyLaw schedule build
    let q := sentinelAbortMass keyLaw goodKey
    let t := work n Q k U
    -- (a) Knowledge soundness / no unearned acceptance (+ abort-inclusive variant)
    (mass μ_real (badSoundEvent5 S) ≤ min 1 (Live.overhead n Q) ∧
      mass μ_real (fun p => badSoundEvent5 S p ∨ isAbort p) ≤ min 1 (Live.overhead n Q + q)) ∧
    -- (b) No redirect of any honest proof (+ abort-inclusive variant)
    (mass μ_real (badRedirectEvent5 S) ≤
        min 1 (Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ)) ∧
      mass μ_real (fun p => badRedirectEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ) + q)) ∧
    -- (c) PIN-3 privacy (abort-matched simulator AND unconditional non-aborting simulator)
    (Close μ_real μ_sim (pin3PrivacyBound n Q 0 0) ∧
      Close μ_real μ_sim_noAbort (pin3PrivacyBound n Q 0 0 + q)) ∧
    -- (d) PIN-3 empty-slot exclusion and duplicate-note bound (+ abort-inclusive variant)
    (mass μ_real (badDupNoteEvent5 S) ≤
        min 1 (Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ)) ∧
      mass μ_real (fun p => badDupNoteEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ) + q)) ∧
    -- (e) Joint safety bound, joint safety-or-abort bound, and exact abort mass
    (mass μ_real (fun p => badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p) ≤
        min 1 (Live.modelBound n Q k U h m) ∧
      mass μ_real (fun p =>
          badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.modelBound n Q k U h m + q) ∧
      mass μ_real isAbort = q) := by
  intro μ_real μ_sim μ_sim_noAbort q t
  let μ := simWorldLaw v2EquivF_comp n Q
  let P : Keys h → Live.Plan I V n Q k := fun x => build (publishPin3 schedule x)
  have hprivJoint : ∀ x (hx : goodKey x),
      Close (dist x hx)
        (Wire.interact v2EquivF_comp (P x).family (record (P x).client [] []) start)
        (Joint.campaignBound n Q 0 0) := fun x hx => by
    rw [← Live.pin3PrivacyBound_eq]
    exact hpriv x hx
  have hOwner :
      V2.Redirect2.avg (fun x => mass μ (fun sw => guessed x (algorithm5 build (publishPin3 schedule x) sw))) ≤
        (ownerBound t h m : ℝ) :=
    C.ownerNfPrePin3 schedule μ (algorithm5 build) t (chargedAll5 schedule build W.ownerAccounted)
  have hNf :
      V2.Redirect2.avg (fun x => mass μ (fun sw =>
        ∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)) ≤
        (crBound t : ℝ) := by
    rw [← Live.mass_simTapeJoint_eq_avg hkeys]
    exact C.nullifierCR (Live.simTapeJoint keyLaw n Q)
      (nfReduction5 schedule build S.dupClaim) t (W.nfAccounted keyLaw)
  have hSalt :
      V2.Redirect2.avg (fun x => mass μ (fun sw =>
        ∃ pr, saltReduction5 schedule build (derivedLedgerOfTape5 S) S.dupClaim (x, sw) = some pr ∧
          pr.valid v2FaerieSaltSpec)) ≤
        (saltCRBound t : ℝ) := by
    rw [← Live.mass_simTapeJoint_eq_avg hkeys]
    exact C.faerieSaltCR (Live.simTapeJoint keyLaw n Q)
      (saltReduction5 schedule build (derivedLedgerOfTape5 S) S.dupClaim) t (W.saltAccounted keyLaw)
  have hov_nn : 0 ≤ Live.overhead n Q := by
    have h0 := Live.simulate_of_close (P (fun _ _ => 0)).family (P (fun _ _ => 0)).client k
      (Wire.interact v2EquivF_comp (P (fun _ _ => 0)).family
        (record (P (fun _ _ => 0)).client [] []) start)
      ((Close.same _).mono (by
        refine le_trans ?_ (Joint.campaignBound_mono (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl)
        simp [Joint.campaignBound, Joint.badBound]))
      (fun _ => False)
    have hL : mass ((Wire.interact v2EquivF_comp (P (fun _ _ => 0)).family
        (record (P (fun _ _ => 0)).client [] []) start).map projectView) (fun _ => False) = 0 := by
      unfold V2.Campaign.mass V2.ZK.yes; simp
    have hR : mass μ (fun sw => False ∧ Live.batchOK (P (fun _ _ => 0)).family
        (P (fun _ _ => 0)).client k sw) = 0 := by
      unfold V2.Campaign.mass V2.ZK.yes; simp
    linarith
  have hRedirStep : ∀ x (hx : goodKey x) sw,
      Live.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x)
        (Live.seen (P x).family (P x).client sw) →
      Live.batchOK (P x).family (P x).client k sw →
      guessed x (algorithm5 build (publishPin3 schedule x) sw) ∨
      (∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) := by
    intro x hx sw hred hok
    have hhit := Live.general_diverted_hit (P x).family (P x).client (P x).submit (S.redirectTarget x)
      (S.redirectTarget_same_nullifier x hx) sw ⟨hok, hred⟩
    have hlinks := coversAt_of_openings schedule build (S.honestData x hx) (S.honestLink x hx)
    rcases hit_game5_at schedule build hlinks sw hhit with hg | hcl
    · exact Or.inl hg
    · exact Or.inr (nfReduction5_of_clash schedule build S.dupClaim x sw hcl)
  have hDupStep : ∀ x (hx : goodKey x) sw, sw ∈ μ.support →
      ¬ derivedPin3Safe5 S x (Live.seen (P x).family (P x).client sw) →
      Live.batchOK (P x).family (P x).client k sw →
      (∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) ∨
      (∃ pr, saltReduction5 schedule build (derivedLedgerOfTape5 S) S.dupClaim (x, sw) = some pr ∧
        pr.valid v2FaerieSaltSpec) := by
    intro x hx sw hsup hunsafe hok
    have hL := derivedLedgerOfTape5_pin3_valid S x hx sw hok
    have hnoemp := pin3_no_empty_commitment modelPoseidon24Ops v2FaerieSaltSpec _ hL
    have hhit : dupNoteHit modelPoseidon24Ops (derivedLedgerOfTape5 S x sw)
        (S.dupClaim (Live.seen (P x).family (P x).client sw)) := by
      by_contra hno
      exact hunsafe ⟨sw, hsup, rfl, hok, hL, hnoemp, hno⟩
    exact dupHit5_gives_reduction schedule build v2FaerieSaltSpec (derivedLedgerOfTape5 S)
      S.dupClaim x sw hL hhit
  -- (a) Soundness
  have hSound : mass μ_real (badSoundEvent5 S) ≤ Live.overhead n Q := by
    dsimp only [μ_real]
    rw [mass_jointCampaign5_run hkeys goodKey dist (badSoundEvent5 S)
      (fun x hx v => ¬ Live.explained (P x).family (P x).client (P x).submit (S.honestData x hx) v)
      (fun _ => id)
      (fun x hx out => by simp [badSoundEvent5, hx, P])]
    refine (V2.Redirect2.avg_mono fun x => ?_).trans_eq (avg_const (Live.overhead n Q))
    by_cases hx : goodKey x
    · rw [dite_eq_left hx]
      refine (Live.simulate_of_close (P x).family (P x).client k (dist x hx) (hprivJoint x hx) _).trans ?_
      have hsub : mass μ (fun sw =>
          ¬ Live.explained (P x).family (P x).client (P x).submit (S.honestData x hx)
            (Live.seen (P x).family (P x).client sw) ∧
          Live.batchOK (P x).family (P x).client k sw) ≤ mass μ (fun _ => False) :=
        onSupport5 μ _ _ fun sw hsup ⟨hns, hok⟩ =>
          hns ⟨Live.replayValid (P x).family (P x).submit (S.honestData x hx)
            (S.honestGeom x hx) (S.honestExtra x hx) _, sw, hsup, rfl, hok⟩
      have h0 : mass μ (fun _ => False) = 0 := by unfold V2.Campaign.mass V2.ZK.yes; simp
      linarith
    · rw [dite_eq_right hx]
      exact hov_nn
  -- (b) Redirect
  have hRedir : mass μ_real (badRedirectEvent5 S) ≤
      Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ) := by
    dsimp only [μ_real]
    rw [mass_jointCampaign5_run hkeys goodKey dist (badRedirectEvent5 S)
      (fun x _ v => Live.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v)
      (fun _ => id)
      (fun _ _ _ => Iff.rfl)]
    have hper : ∀ x,
        (if hx : goodKey x then
          mass ((dist x hx).map projectView)
            (fun v => Live.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v)
         else 0) ≤
        mass μ (fun sw => guessed x (algorithm5 build (publishPin3 schedule x) sw)) +
        mass μ (fun sw => ∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) +
        Live.overhead n Q := by
      intro x
      by_cases hx : goodKey x
      · rw [dite_eq_left hx]
        refine (Live.simulate_of_close (P x).family (P x).client k (dist x hx) (hprivJoint x hx) _).trans ?_
        refine add_le_add ?_ le_rfl
        exact splitMass μ _ _ _ fun sw h => hRedirStep x hx sw h.1 h.2
      · rw [dite_eq_right hx]
        have h1 := mass_nonneg_pmf μ (fun sw => guessed x (algorithm5 build (publishPin3 schedule x) sw))
        have h2 := mass_nonneg_pmf μ (fun sw => ∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)
        linarith
    have havg := (V2.Redirect2.avg_mono hper).trans_eq (by rw [avg_add, avg_add, avg_const])
    linarith
  -- (d) Duplicate-note / empty-slot
  have hDup : mass μ_real (badDupNoteEvent5 S) ≤
      Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ) := by
    dsimp only [μ_real]
    rw [mass_jointCampaign5_run hkeys goodKey dist (badDupNoteEvent5 S)
      (fun x _ v => ¬ derivedPin3Safe5 S x v)
      (fun _ => id)
      (fun _ _ _ => Iff.rfl)]
    have hper : ∀ x,
        (if hx : goodKey x then
          mass ((dist x hx).map projectView) (fun v => ¬ derivedPin3Safe5 S x v)
         else 0) ≤
        mass μ (fun sw => ∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) +
        mass μ (fun sw =>
          ∃ pr, saltReduction5 schedule build (derivedLedgerOfTape5 S) S.dupClaim (x, sw) = some pr ∧
            pr.valid v2FaerieSaltSpec) +
        Live.overhead n Q := by
      intro x
      by_cases hx : goodKey x
      · rw [dite_eq_left hx]
        refine (Live.simulate_of_close (P x).family (P x).client k (dist x hx) (hprivJoint x hx) _).trans ?_
        refine add_le_add ?_ le_rfl
        have hsub :
            mass μ (fun sw => ¬ derivedPin3Safe5 S x (Live.seen (P x).family (P x).client sw) ∧
              Live.batchOK (P x).family (P x).client k sw) ≤
            mass μ (fun sw =>
              (∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) ∨
              (∃ pr, saltReduction5 schedule build (derivedLedgerOfTape5 S) S.dupClaim (x, sw) = some pr ∧
                pr.valid v2FaerieSaltSpec)) :=
          onSupport5 μ _ _ fun sw hsup ⟨hunsafe, hok⟩ => hDupStep x hx sw hsup hunsafe hok
        exact hsub.trans (splitMass μ _ _ _ fun _ h => h)
      · rw [dite_eq_right hx]
        have h1 := mass_nonneg_pmf μ (fun sw => ∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)
        have h2 := mass_nonneg_pmf μ (fun sw =>
          ∃ pr, saltReduction5 schedule build (derivedLedgerOfTape5 S) S.dupClaim (x, sw) = some pr ∧
            pr.valid v2FaerieSaltSpec)
        linarith
    have havg := (V2.Redirect2.avg_mono hper).trans_eq (by rw [avg_add, avg_add, avg_const])
    linarith
  -- (e) Joint safety union
  have hJoint : mass μ_real (fun p =>
      badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p) ≤
      Live.modelBound n Q k U h m := by
    dsimp only [μ_real]
    rw [mass_jointCampaign5_run hkeys goodKey dist
      (fun p => badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p)
      (fun x hx v =>
        ¬ Live.explained (P x).family (P x).client (P x).submit (S.honestData x hx) v ∨
        Live.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v ∨
        ¬ derivedPin3Safe5 S x v)
      (fun _ => by simp [badSoundEvent5, badRedirectEvent5, badDupNoteEvent5])
      (fun x hx out => by simp [badSoundEvent5, badRedirectEvent5, badDupNoteEvent5, hx, P])]
    have hper : ∀ x,
        (if hx : goodKey x then
          mass ((dist x hx).map projectView) (fun v =>
            ¬ Live.explained (P x).family (P x).client (P x).submit (S.honestData x hx) v ∨
            Live.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x) v ∨
            ¬ derivedPin3Safe5 S x v)
         else 0) ≤
        mass μ (fun sw => guessed x (algorithm5 build (publishPin3 schedule x) sw)) +
        mass μ (fun sw => ∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid) +
        mass μ (fun sw =>
          ∃ pr, saltReduction5 schedule build (derivedLedgerOfTape5 S) S.dupClaim (x, sw) = some pr ∧
            pr.valid v2FaerieSaltSpec) +
        Live.overhead n Q := by
      intro x
      by_cases hx : goodKey x
      · rw [dite_eq_left hx]
        refine (Live.simulate_of_close (P x).family (P x).client k (dist x hx) (hprivJoint x hx) _).trans ?_
        refine add_le_add ?_ le_rfl
        have hsub :
            mass μ (fun sw =>
              (¬ Live.explained (P x).family (P x).client (P x).submit (S.honestData x hx)
                  (Live.seen (P x).family (P x).client sw) ∨
                Live.redirect (Q := Q) (P x).family (P x).submit (S.redirectTarget x)
                  (Live.seen (P x).family (P x).client sw) ∨
                ¬ derivedPin3Safe5 S x (Live.seen (P x).family (P x).client sw)) ∧
              Live.batchOK (P x).family (P x).client k sw) ≤
            mass μ (fun sw =>
              (guessed x (algorithm5 build (publishPin3 schedule x) sw) ∨
                (∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)) ∨
              (∃ pr, saltReduction5 schedule build (derivedLedgerOfTape5 S) S.dupClaim (x, sw) = some pr ∧
                pr.valid v2FaerieSaltSpec)) := by
          refine onSupport5 μ _ _ fun sw hsup ⟨hbad, hok⟩ => ?_
          have hexp : Live.explained (P x).family (P x).client (P x).submit (S.honestData x hx)
              (Live.seen (P x).family (P x).client sw) :=
            ⟨Live.replayValid (P x).family (P x).submit (S.honestData x hx)
              (S.honestGeom x hx) (S.honestExtra x hx) _, sw, hsup, rfl, hok⟩
          rcases hbad with hns | hred | hdup
          · exact absurd hexp hns
          · exact Or.inl (hRedirStep x hx sw hred hok)
          · rcases hDupStep x hx sw hsup hdup hok with hnf | hs
            · exact Or.inl (Or.inr hnf)
            · exact Or.inr hs
        refine hsub.trans ?_
        have h1 := splitMass μ _
          (fun sw => guessed x (algorithm5 build (publishPin3 schedule x) sw) ∨
            (∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid))
          (fun sw =>
            ∃ pr, saltReduction5 schedule build (derivedLedgerOfTape5 S) S.dupClaim (x, sw) = some pr ∧
              pr.valid v2FaerieSaltSpec)
          (fun _ h => h)
        have h2 := splitMass μ
          (fun sw => guessed x (algorithm5 build (publishPin3 schedule x) sw) ∨
            (∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid))
          (fun sw => guessed x (algorithm5 build (publishPin3 schedule x) sw))
          (fun sw => ∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)
          (fun _ h => h)
        linarith
      · rw [dite_eq_right hx]
        have h1 := mass_nonneg_pmf μ (fun sw => guessed x (algorithm5 build (publishPin3 schedule x) sw))
        have h2 := mass_nonneg_pmf μ (fun sw => ∃ pr, nfReduction5 schedule build S.dupClaim (x, sw) = some pr ∧ pr.valid)
        have h3 := mass_nonneg_pmf μ (fun sw =>
          ∃ pr, saltReduction5 schedule build (derivedLedgerOfTape5 S) S.dupClaim (x, sw) = some pr ∧
            pr.valid v2FaerieSaltSpec)
        linarith
    have havg := (V2.Redirect2.avg_mono hper).trans_eq (by rw [avg_add, avg_add, avg_add, avg_const])
    unfold Live.modelBound
    linarith
  -- Assemble all conclusions
  refine ⟨⟨le_min (mass_le_one _ _) hSound,
           mass_or_abort keyLaw goodKey dist (badSoundEvent5 S) _ hSound⟩,
          ⟨le_min (mass_le_one _ _) hRedir,
           mass_or_abort keyLaw goodKey dist (badRedirectEvent5 S) _ hRedir⟩,
          ⟨close_jointCampaign5_simCampaign5 keyLaw schedule goodKey build dist hpriv,
           close_jointCampaign5_simCampaign5NoAbort keyLaw schedule goodKey build dist hpriv⟩,
          ⟨le_min (mass_le_one _ _) hDup,
           mass_or_abort keyLaw goodKey dist (badDupNoteEvent5 S) _ hDup⟩,
          ⟨le_min (mass_le_one _ _) hJoint,
           ?_,
           mass_jointCampaign5_abort keyLaw goodKey dist⟩⟩
  have hreassoc : (fun p =>
      badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p ∨ isAbort p) =
      (fun p => (badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p) ∨ isAbort p) := by
    funext p; exact propext (by tauto)
  rw [hreassoc]
  exact mass_or_abort keyLaw goodKey dist _ _ hJoint

/-- Repaired running-counter composed security theorem for `V2-PIN-3`. -/
theorem secure {I V : Type} {h m n Q k U : ℕ}
    {schedule : Pin3Schedule h m}
    {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    {ownerMeter : MeterPin3 h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair}
    (S : Setting5 schedule goodKey build)
    (W : WorkAccounting5 schedule build (derivedLedgerOfTape5 S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : RunningModellingPremises5 schedule goodKey build S.honestData keyLaw)
    (C : CryptoAssumptions5 v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    let μ_run := runningCampaign5 keyLaw schedule goodKey build S.honestData M.seedLaw
    let μ_sim := simCampaign5 keyLaw schedule goodKey build
    let μ_sim_noAbort := simCampaign5NoAbort keyLaw schedule build
    let q := sentinelAbortMass keyLaw goodKey
    let t := work n Q k U
    (mass μ_run (badSoundEvent5 S) ≤ min 1 (Live.overhead n Q) ∧
      mass μ_run (fun p => badSoundEvent5 S p ∨ isAbort p) ≤ min 1 (Live.overhead n Q + q)) ∧
    (mass μ_run (badRedirectEvent5 S) ≤
        min 1 (Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ)) ∧
      mass μ_run (fun p => badRedirectEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ) + q)) ∧
    (Close μ_run μ_sim (pin3PrivacyBound n Q 0 0) ∧
      Close μ_run μ_sim_noAbort (pin3PrivacyBound n Q 0 0 + q)) ∧
    (mass μ_run (badDupNoteEvent5 S) ≤
        min 1 (Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ)) ∧
      mass μ_run (fun p => badDupNoteEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ) + q)) ∧
    (mass μ_run (fun p => badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p) ≤
        min 1 (Live.modelBound n Q k U h m) ∧
      mass μ_run (fun p =>
          badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.modelBound n Q k U h m + q) ∧
      mass μ_run isAbort = q) :=
  secure5_of_close S W keyLaw M.keysUniform
    (fun x hx => V2.MultiRho3.runWith V2.MultiRho3.traceOrder v2EquivF_comp
      (build (publishPin3 schedule x)).family (S.honestData x hx)
      (record (build (publishPin3 schedule x)).client [] []) (M.seedLaw x hx))
    (fun x hx => by
      rw [Live.pin3PrivacyBound_eq]
      exact V2.MultiRho3.runningPrivacy v2EquivF_comp
        (build (publishPin3 schedule x)).family (S.honestData x hx)
        (record (build (publishPin3 schedule x)).client [] []) (M.seedLaw x hx) (M.seedEntropy x hx)
        Q 0 0 (by omega) (M.rustMasked x hx))
    C

/-- Repaired conditional-implementation composed security theorem for `V2-PIN-3`. -/
theorem secure_source {I V : Type} {h m n Q k U : ℕ}
    {schedule : Pin3Schedule h m}
    {goodKey : Keys h → Prop}
    {build : PublicPin3 h m → Live.Plan I V n Q k}
    {ownerMeter : MeterPin3 h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair}
    (S : Setting5 schedule goodKey build)
    (W : WorkAccounting5 schedule build (derivedLedgerOfTape5 S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (M : SourceModellingPremises5 schedule goodKey build S.honestData keyLaw)
    (C : CryptoAssumptions5 v2FaerieSaltSpec ownerMeter nfMeter saltMeter) :
    let μ_src := sourceCampaign5 keyLaw schedule goodKey build S.honestData M.srcLaw M.actual
    let μ_sim := simCampaign5 keyLaw schedule goodKey build
    let μ_sim_noAbort := simCampaign5NoAbort keyLaw schedule build
    let q := sentinelAbortMass keyLaw goodKey
    let t := work n Q k U
    (mass μ_src (badSoundEvent5 S) ≤ min 1 (Live.overhead n Q) ∧
      mass μ_src (fun p => badSoundEvent5 S p ∨ isAbort p) ≤ min 1 (Live.overhead n Q + q)) ∧
    (mass μ_src (badRedirectEvent5 S) ≤
        min 1 (Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ)) ∧
      mass μ_src (fun p => badRedirectEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.overhead n Q + (ownerBound t h m : ℝ) + (crBound t : ℝ) + q)) ∧
    (Close μ_src μ_sim (pin3PrivacyBound n Q 0 0) ∧
      Close μ_src μ_sim_noAbort (pin3PrivacyBound n Q 0 0 + q)) ∧
    (mass μ_src (badDupNoteEvent5 S) ≤
        min 1 (Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ)) ∧
      mass μ_src (fun p => badDupNoteEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.overhead n Q + (crBound t : ℝ) + (saltCRBound t : ℝ) + q)) ∧
    (mass μ_src (fun p => badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p) ≤
        min 1 (Live.modelBound n Q k U h m) ∧
      mass μ_src (fun p =>
          badSoundEvent5 S p ∨ badRedirectEvent5 S p ∨ badDupNoteEvent5 S p ∨ isAbort p) ≤
        min 1 (Live.modelBound n Q k U h m + q) ∧
      mass μ_src isAbort = q) :=
  secure5_of_close S W keyLaw M.keysUniform
    (fun x hx => (M.srcLaw x hx).bind (M.actual x hx))
    (fun x hx => by
      rw [Live.pin3PrivacyBound_eq]
      exact V2.MultiRho3.sourcePrivacy v2EquivF_comp
        (build (publishPin3 schedule x)).family
        (record (build (publishPin3 schedule x)).client [] []) (S.honestData x hx)
        (M.srcLaw x hx) (M.srcEntropy x hx) (M.actual x hx) (M.refines x hx)
        Q 0 0 (by omega) (M.rustMasked x hx))
    C

#print axioms secure5_of_close
#print axioms secure
#print axioms secure_source
end V2Model.Model5
