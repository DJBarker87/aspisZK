/-
Copyright (c) 2026 Aspis Contributors.
Model-level redirect resistance for the split nullifier key payment relation
(V2-PIN-8, docs/v2-128/NKSPLIT.md), covering both:
  1. External attackers (and incoming viewers) attempting to match the target
     note's nullifier, using the updated byte-oracle extractor work
     `workNK n r k U = U + 5912 * (r + 1124 * n) + 99014419793 * k`
     (`+438 * k` relative to B3's `V2.Campaign.work`); and
  2. Full viewers holding `(ak, full)` — who already know `nk` and the note
     salt — attempting to redirect a target note by forging a spend for its
     commitment, reducing to STARK soundness (`errorNK < 2^-133`),
     `HkdfPrf`, `NoteCommitCollisionNK`, `Poseidon2WitnessedOwnerCompCR`, and
     `Poseidon2AuthPreimageRes`.
-/
import nkmodel.Primitives
import nkmodel.CostNK
import nkmodel.PrivacyNK
import nkmodel.KeyTreeNK
import nkmodel.ViewerGames
import nkmodel.HistoryNK
import nkmodel.GameNK

noncomputable section
namespace V2Model.NK.Redirect

open PMF V2.ZK V2.KeysProof V2.Funds.BoundedCollision V2.Funds.UtxoConservation24
open V2Model.NK V2.NKModel.Cost V2Model.NK.Privacy V2Model.NK.KeyTree
open V2Model.NK.Viewer V2Model.NK.History V2Model.NK.Stages V2Model.NK.Game
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 4096

/-! ## 1. Split-key byte-oracle extractor work (XCOST3 update) -/

/-- Total byte-oracle extractor work for a split-key redirect campaign with `n`
honest payments, `r` adversary oracle queries, `k` accepted submissions, and
caller work `U`:
`workNK n r k U = U + 5912 * (r + 1124 * n) + C_acc_byte_nk * k`.
Here `C_acc_byte_nk = 99,014,419,793 < 2^37` (proved in `CostNK.lean`). -/
def workNK (n r k U : ℕ) : ℕ :=
  U + 5912 * (r + 1124 * n) + C_acc_byte_nk * k

/-- Exact comparison with B3's `V2.Campaign.work`: adding the 139th copy link
(Block 3 -> Block 0 `ak` link) adds exactly `438` byte-oracle steps per accepted
submission (`+438 * k`). -/
theorem workNK_eq_b3_plus_overhead (n r k U : ℕ) :
    workNK n r k U = V2.Campaign.work n r k U + 438 * k := by
  unfold workNK V2.Campaign.work
  rw [C_acc_byte_nk_eq]
  omega

/-- Single-submission (`n = 1, k = 1`) byte-oracle extractor overhead over B3 is
exactly `438` steps. -/
theorem workNK_single_overhead (r U : ℕ) :
    workNK 1 r 1 U = V2.Campaign.work 1 r 1 U + 438 := by
  simpa using workNK_eq_b3_plus_overhead 1 r 1 U

/-- Per-acceptance byte-oracle term is strictly below `2^37 * k` for `k ≥ 1`. -/
theorem workNK_accept_lt (k : ℕ) (hk : 0 < k) :
    C_acc_byte_nk * k < 2 ^ 37 * k :=
  Nat.mul_lt_mul_of_pos_right perAcceptanceCostByteNK_lt_pow37 hk

/-! ## 2. Deterministic witness dichotomies for split-key redirect -/

/-- **External-attacker redirect dichotomy**: if an extracted witness `w`
matches the target note's nullifier `nullifierNK targetNk targetSalt`, then
either the attacker recovered the target nullifier key `targetNk` (and salt),
or produced an explicit `NullifierCollisionNK`. -/
theorem external_redirect_dichotomy (targetNk targetSalt : Digest24) (w : SpendWitnessNK)
    (hNf : nullifierNK w.nk w.salt = nullifierNK targetNk targetSalt) :
    w.nk = targetNk ∨ NullifierCollisionNK w.nk w.salt targetNk targetSalt := by
  by_cases hp : (w.nk, w.salt) = (targetNk, targetSalt)
  · exact Or.inl (Prod.mk.inj hp).1
  · exact Or.inr ⟨hp, hNf⟩

/-- **Commitment-binding redirect dichotomy (applies to full viewers too)**:
if an extracted witness `w` consumes the target note commitment
`noteCommitment (splitOwner (authDigest targetSk) targetNk) targetVal targetAsset targetSalt`,
then even if the attacker already knows `targetNk` and `targetSalt` (e.g. a full
viewer holding `(ak, full)`), `w` breaks one of:
1. `NoteCommitCollisionNK`,
2. `WitnessedOwnerCompCollision`, or
3. `authDigest w.sk = authDigest targetSk` (preimage of `ak`). -/
theorem committed_redirect_dichotomy
    (targetSk targetNk targetSalt : Digest24) (targetVal : ℕ) (targetAsset : M24)
    (pub : PublicPayment24) (w : SpendWitnessNK)
    (hCm : inputCommitmentNK pub w =
      modelPoseidon24Ops.noteCommitment
        (splitOwner (authDigest targetSk) targetNk) targetVal targetAsset targetSalt) :
    History.NoteCommitCollisionNK w.owner w.inputValue.val pub.assetId w.salt
      (splitOwner (authDigest targetSk) targetNk) targetVal targetAsset targetSalt ∨
    WitnessedOwnerCompCollision ((w.sk, w.nk), (targetSk, targetNk)) ∨
    authDigest w.sk = authDigest targetSk := by
  by_cases hTup :
      (w.owner, w.inputValue.val, pub.assetId, w.salt) =
      (splitOwner (authDigest targetSk) targetNk, targetVal, targetAsset, targetSalt)
  · have hOwn : w.owner = splitOwner (authDigest targetSk) targetNk := (Prod.mk.inj hTup).1
    exact Or.inr (viewer_spend_breaks_assumption hOwn)
  · exact Or.inl ⟨hTup, hCm⟩

/-! ## 3. Probabilistic redirect-resistance bounds -/

private theorem yes_map_decide {α : Type} [Fintype α] (μ : PMF α)
    (P : α → Prop) [DecidablePred P] :
    yes (μ.map fun a => decide (P a)) =
      ∑ a : α, if P a then (μ a).toReal else 0 := by
  have h1 : (μ.map fun a => decide (P a)) true =
      ∑ a : α, if P a then μ a else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hp : P a <;> simp [hp]
  change ((μ.map fun a => decide (P a)) true).toReal = _
  rw [h1, ENNReal.toReal_sum (fun a _ => by by_cases hp : P a <;> simp [hp, PMF.apply_ne_top])]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : P a <;> simp [hp]

private theorem yes_mono_event {α : Type} [Fintype α] (μ : PMF α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → Q a) :
    yes (μ.map fun a => decide (P a)) ≤ yes (μ.map fun a => decide (Q a)) := by
  rw [yes_map_decide, yes_map_decide]
  apply Finset.sum_le_sum
  intro a _
  by_cases hp : P a
  · simp [hp, h a hp]
  · by_cases hq : Q a <;> simp [hp, hq, ENNReal.toReal_nonneg]

private theorem yes_or_le_event {α : Type} [Fintype α] (μ : PMF α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    yes (μ.map fun a => decide (P a ∨ Q a)) ≤
      yes (μ.map fun a => decide (P a)) + yes (μ.map fun a => decide (Q a)) := by
  rw [yes_map_decide, yes_map_decide, yes_map_decide, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq, ENNReal.toReal_nonneg]

/-- **External-attacker redirect resistance (general split-key campaign)**:
for any finite experiment `μ` over outcomes `α` producing a redirect event
`redirect`, a STARK soundness failure event `starkFail`, and (whenever `redirect`
occurs without `starkFail`) an extracted witness `w : α → SpendWitnessNK`
matching the target nullifier `nullifierNK (targetNk a) (targetSalt a)`:
the redirect probability is at most `errorNK Q k L + guessAdv + nfCollAdv`,
where `guessAdv` and `nfCollAdv` bound key-recovery and nullifier collisions
at the updated extractor work `workNK n r k U`. -/
theorem external_redirect_bound_nk {α : Type} [Fintype α] (μ : PMF α)
    (Q k L : ℕ)
    (redirect starkFail : α → Prop)
    (targetNk targetSalt : α → Digest24) (w : α → SpendWitnessNK)
    (hExtract : ∀ a, redirect a → ¬ starkFail a →
      nullifierNK (w a).nk (w a).salt = nullifierNK (targetNk a) (targetSalt a))
    {guessAdv nfCollAdv : ℝ}
    (hSound : yes (μ.map fun a => decide (starkFail a)) ≤ (errorNK Q k L : ℝ))
    (hGuess : yes (μ.map fun a => decide ((w a).nk = targetNk a)) ≤ guessAdv)
    (hColl : yes (μ.map fun a =>
      decide (NullifierCollisionNK (w a).nk (w a).salt (targetNk a) (targetSalt a))) ≤ nfCollAdv) :
    yes (μ.map fun a => decide (redirect a)) ≤
      (errorNK Q k L : ℝ) + guessAdv + nfCollAdv := by
  have hImp : ∀ a, redirect a →
      starkFail a ∨ ((w a).nk = targetNk a ∨
        NullifierCollisionNK (w a).nk (w a).salt (targetNk a) (targetSalt a)) := by
    intro a hr
    by_cases hs : starkFail a
    · exact Or.inl hs
    · exact Or.inr (external_redirect_dichotomy (targetNk a) (targetSalt a) (w a) (hExtract a hr hs))
  have h1 := yes_mono_event μ redirect
    (fun a => starkFail a ∨ ((w a).nk = targetNk a ∨
      NullifierCollisionNK (w a).nk (w a).salt (targetNk a) (targetSalt a))) hImp
  have h2 := yes_or_le_event μ starkFail
    (fun a => (w a).nk = targetNk a ∨
      NullifierCollisionNK (w a).nk (w a).salt (targetNk a) (targetSalt a))
  have h3 := yes_or_le_event μ
    (fun a => (w a).nk = targetNk a)
    (fun a => NullifierCollisionNK (w a).nk (w a).salt (targetNk a) (targetSalt a))
  have hBridge1 :
      yes (μ.map fun a => decide (redirect a)) ≤
        yes (μ.map fun a => decide (starkFail a)) +
        yes (μ.map fun a => decide ((w a).nk = targetNk a)) +
        yes (μ.map fun a => decide (NullifierCollisionNK (w a).nk (w a).salt (targetNk a) (targetSalt a))) := by
    have hComb := h1.trans (h2.trans (add_le_add le_rfl h3))
    have hEqL : yes (μ.map fun a => decide (redirect a)) =
        yes (μ.map fun a => @decide (redirect a) (Classical.propDecidable _)) := by
      apply congrArg (fun f => yes (μ.map f)); funext a; exact decide_eq_decide.mpr Iff.rfl
    have hEq1 : yes (μ.map fun a => @decide (starkFail a) (Classical.propDecidable _)) =
        yes (μ.map fun a => decide (starkFail a)) := by
      apply congrArg (fun f => yes (μ.map f)); funext a; exact decide_eq_decide.mpr Iff.rfl
    have hEq2 : yes (μ.map fun a => @decide ((w a).nk = targetNk a) (Classical.propDecidable _)) =
        yes (μ.map fun a => decide ((w a).nk = targetNk a)) := by
      apply congrArg (fun f => yes (μ.map f)); funext a; exact decide_eq_decide.mpr Iff.rfl
    have hEq3 : yes (μ.map fun a =>
          @decide (NullifierCollisionNK (w a).nk (w a).salt (targetNk a) (targetSalt a))
            (Classical.propDecidable _)) =
        yes (μ.map fun a =>
          decide (NullifierCollisionNK (w a).nk (w a).salt (targetNk a) (targetSalt a))) := by
      apply congrArg (fun f => yes (μ.map f)); funext a; exact decide_eq_decide.mpr Iff.rfl
    linarith
  linarith

/-- Single-payment (`Q = 0, k = 1, L ≤ 1369`) external-attacker redirect
resistance: STARK soundness contributes strictly less than `2^-133` (no grinding). -/
theorem external_redirect_single_nk {α : Type} [Fintype α] (μ : PMF α)
    {L : ℕ} (hL : L ≤ 1369)
    (redirect starkFail : α → Prop)
    (targetNk targetSalt : α → Digest24) (w : α → SpendWitnessNK)
    (hExtract : ∀ a, redirect a → ¬ starkFail a →
      nullifierNK (w a).nk (w a).salt = nullifierNK (targetNk a) (targetSalt a))
    {guessAdv nfCollAdv : ℝ}
    (hSound : yes (μ.map fun a => decide (starkFail a)) ≤ (errorNK 0 1 L : ℝ))
    (hGuess : yes (μ.map fun a => decide ((w a).nk = targetNk a)) ≤ guessAdv)
    (hColl : yes (μ.map fun a =>
      decide (NullifierCollisionNK (w a).nk (w a).salt (targetNk a) (targetSalt a))) ≤ nfCollAdv) :
    yes (μ.map fun a => decide (redirect a)) <
      1 / (2 : ℝ) ^ 133 + guessAdv + nfCollAdv := by
  have hMain := external_redirect_bound_nk μ 0 1 L redirect starkFail targetNk targetSalt w
    hExtract hSound hGuess hColl
  have hErr : (errorNK 0 1 L : ℝ) < 1 / (2 : ℝ) ^ 133 := by
    have hq := errorNK_single hL
    have hcast : (errorNK 0 1 L : ℝ) < ((V2.Sound.unit133 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [V2.Sound.unit133, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hcast
  linarith

/-- **Full-viewer redirect resistance (split nullifier key)**:
even when the adversary holds the full viewing key `(ak, full)` — hence knows
every note's `nk`, salt, and nullifier — its probability of redirecting a target
note (by producing a proof whose extracted spend consumes the target note's
commitment) is at most
`errorNK Q k L + noteCollAdv + 2 * epsPrf (t + max c1 c2) 2 + compAdv + authPreAdv`.
The term `2 * epsPrf + compAdv + authPreAdv` comes directly from
`ViewerGames.full_viewer_cannot_spend_real`. -/
theorem full_viewer_redirect_bound_nk {α : Type} [Fintype α] (μ : PMF α)
    (Q k L : ℕ)
    (redirect starkFail : α → Prop)
    (targetSk targetNk targetSalt : α → Digest24)
    (targetVal : α → ℕ) (targetAsset : α → M24)
    (pub : α → PublicPayment24) (w : α → SpendWitnessNK)
    (hExtract : ∀ a, redirect a → ¬ starkFail a →
      inputCommitmentNK (pub a) (w a) =
        modelPoseidon24Ops.noteCommitment
          (splitOwner (authDigest (targetSk a)) (targetNk a))
          (targetVal a) (targetAsset a) (targetSalt a))
    {noteCollAdv viewerSpendAdv : ℝ}
    (hSound : yes (μ.map fun a => decide (starkFail a)) ≤ (errorNK Q k L : ℝ))
    (hNoteColl : yes (μ.map fun a =>
      decide (History.NoteCommitCollisionNK (w a).owner (w a).inputValue.val (pub a).assetId (w a).salt
        (splitOwner (authDigest (targetSk a)) (targetNk a))
        (targetVal a) (targetAsset a) (targetSalt a))) ≤ noteCollAdv)
    (hViewerSpend : yes (μ.map fun a =>
      decide (WitnessedOwnerCompCollision (((w a).sk, (w a).nk), (targetSk a, targetNk a)) ∨
        authDigest (w a).sk = authDigest (targetSk a))) ≤ viewerSpendAdv) :
    yes (μ.map fun a => decide (redirect a)) ≤
      (errorNK Q k L : ℝ) + noteCollAdv + viewerSpendAdv := by
  have hImp : ∀ a, redirect a →
      starkFail a ∨
      (History.NoteCommitCollisionNK (w a).owner (w a).inputValue.val (pub a).assetId (w a).salt
        (splitOwner (authDigest (targetSk a)) (targetNk a))
        (targetVal a) (targetAsset a) (targetSalt a) ∨
       (WitnessedOwnerCompCollision (((w a).sk, (w a).nk), (targetSk a, targetNk a)) ∨
        authDigest (w a).sk = authDigest (targetSk a))) := by
    intro a hr
    by_cases hs : starkFail a
    · exact Or.inl hs
    · exact Or.inr (committed_redirect_dichotomy
        (targetSk a) (targetNk a) (targetSalt a) (targetVal a) (targetAsset a)
        (pub a) (w a) (hExtract a hr hs))
  have h1 := yes_mono_event μ redirect _ hImp
  have h2 := yes_or_le_event μ starkFail
    (fun a => History.NoteCommitCollisionNK (w a).owner (w a).inputValue.val (pub a).assetId (w a).salt
        (splitOwner (authDigest (targetSk a)) (targetNk a))
        (targetVal a) (targetAsset a) (targetSalt a) ∨
      (WitnessedOwnerCompCollision (((w a).sk, (w a).nk), (targetSk a, targetNk a)) ∨
        authDigest (w a).sk = authDigest (targetSk a)))
  have h3 := yes_or_le_event μ
    (fun a => History.NoteCommitCollisionNK (w a).owner (w a).inputValue.val (pub a).assetId (w a).salt
        (splitOwner (authDigest (targetSk a)) (targetNk a))
        (targetVal a) (targetAsset a) (targetSalt a))
    (fun a => WitnessedOwnerCompCollision (((w a).sk, (w a).nk), (targetSk a, targetNk a)) ∨
        authDigest (w a).sk = authDigest (targetSk a))
  have hComb := h1.trans (h2.trans (add_le_add le_rfl h3))
  have hEq0 : yes (μ.map fun a => decide (redirect a)) =
      yes (μ.map fun a => @decide (redirect a) (Classical.propDecidable _)) := by
    apply congrArg (fun f => yes (μ.map f)); funext a; exact decide_eq_decide.mpr Iff.rfl
  have hEq1 : yes (μ.map fun a => @decide (starkFail a) (Classical.propDecidable _)) =
      yes (μ.map fun a => decide (starkFail a)) := by
    apply congrArg (fun f => yes (μ.map f)); funext a; exact decide_eq_decide.mpr Iff.rfl
  have hEq2 : yes (μ.map fun a =>
        @decide (History.NoteCommitCollisionNK (w a).owner (w a).inputValue.val (pub a).assetId (w a).salt
          (splitOwner (authDigest (targetSk a)) (targetNk a))
          (targetVal a) (targetAsset a) (targetSalt a)) (Classical.propDecidable _)) =
      yes (μ.map fun a =>
        decide (History.NoteCommitCollisionNK (w a).owner (w a).inputValue.val (pub a).assetId (w a).salt
          (splitOwner (authDigest (targetSk a)) (targetNk a))
          (targetVal a) (targetAsset a) (targetSalt a))) := by
    apply congrArg (fun f => yes (μ.map f)); funext a; exact decide_eq_decide.mpr Iff.rfl
  have hEq3 : yes (μ.map fun a =>
        @decide (WitnessedOwnerCompCollision (((w a).sk, (w a).nk), (targetSk a, targetNk a)) ∨
          authDigest (w a).sk = authDigest (targetSk a)) (Classical.propDecidable _)) =
      yes (μ.map fun a =>
        decide (WitnessedOwnerCompCollision (((w a).sk, (w a).nk), (targetSk a, targetNk a)) ∨
          authDigest (w a).sk = authDigest (targetSk a))) := by
    apply congrArg (fun f => yes (μ.map f)); funext a; exact decide_eq_decide.mpr Iff.rfl
  linarith

/-- Single-payment (`Q = 0, k = 1, L ≤ 1369`) full-viewer redirect resistance
under real HKDF-SHA256 key derivation (`ViewerGames.full_viewer_cannot_spend_real`). -/
theorem full_viewer_redirect_single_nk {α : Type} [Fintype α] (μ : PMF α)
    {L : ℕ} (hL : L ≤ 1369)
    (redirect starkFail : α → Prop)
    (targetSk targetNk targetSalt : α → Digest24)
    (targetVal : α → ℕ) (targetAsset : α → M24)
    (pub : α → PublicPayment24) (w : α → SpendWitnessNK)
    (hExtract : ∀ a, redirect a → ¬ starkFail a →
      inputCommitmentNK (pub a) (w a) =
        modelPoseidon24Ops.noteCommitment
          (splitOwner (authDigest (targetSk a)) (targetNk a))
          (targetVal a) (targetAsset a) (targetSalt a))
    {noteCollAdv prfAdv compAdv authPreAdv : ℝ}
    (hSound : yes (μ.map fun a => decide (starkFail a)) ≤ (errorNK 0 1 L : ℝ))
    (hNoteColl : yes (μ.map fun a =>
      decide (History.NoteCommitCollisionNK (w a).owner (w a).inputValue.val (pub a).assetId (w a).salt
        (splitOwner (authDigest (targetSk a)) (targetNk a))
        (targetVal a) (targetAsset a) (targetSalt a))) ≤ noteCollAdv)
    (hViewerSpend : yes (μ.map fun a =>
      decide (WitnessedOwnerCompCollision (((w a).sk, (w a).nk), (targetSk a, targetNk a)) ∨
        authDigest (w a).sk = authDigest (targetSk a))) ≤
      2 * prfAdv + compAdv + authPreAdv) :
    yes (μ.map fun a => decide (redirect a)) <
      1 / (2 : ℝ) ^ 133 + noteCollAdv + 2 * prfAdv + compAdv + authPreAdv := by
  have hMain := full_viewer_redirect_bound_nk μ 0 1 L redirect starkFail
    targetSk targetNk targetSalt targetVal targetAsset pub w
    hExtract hSound hNoteColl hViewerSpend
  have hErr : (errorNK 0 1 L : ℝ) < 1 / (2 : ℝ) ^ 133 := by
    have hq := errorNK_single hL
    have hcast : (errorNK 0 1 L : ℝ) < ((V2.Sound.unit133 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [V2.Sound.unit133, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hcast
  linarith

/-! ## 4. Experiment-level redirect bounds on `GameNK` (discharging STARK soundness via `starkFailure_le_nk`) -/

private theorem mass_eq_yes_decide {α : Type} (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    V2.Campaign.mass μ P = yes (μ.map fun a => decide (P a)) := by
  unfold V2.Campaign.mass
  congr 2; funext a; exact decide_eq_decide.mpr Iff.rfl

/-- **External-attacker redirect resistance on `G.experiment.law`**:
discharges the STARK soundness term directly via `GameNK.starkFailure_le_nk G fits hAuth`
(zero assumed STARK soundness bound). -/
theorem external_redirect_of_game_nk {I V : Type} {h m n r L k Q : ℕ}
    (G : GameNK I V h m n r L k)
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L Q k)
    (hAuth : ∀ s q, q ∈ G.experiment.spends s → ∃ i, G.experiment.authorised s q i)
    (redirect : V2.Compose.Sample (SeedsNK n) h L → Prop)
    (targetNk targetSalt : V2.Compose.Sample (SeedsNK n) h L → Digest24)
    (w : V2.Compose.Sample (SeedsNK n) h L → SpendWitnessNK)
    (hExtract : ∀ s, redirect s → ¬ G.experiment.starkFailure s →
      nullifierNK (w s).nk (w s).salt = nullifierNK (targetNk s) (targetSalt s))
    {guessAdv nfCollAdv : ℝ}
    (hGuess : V2.Campaign.mass G.experiment.law (fun s => (w s).nk = targetNk s) ≤ guessAdv)
    (hColl : V2.Campaign.mass G.experiment.law
      (fun s => NullifierCollisionNK (w s).nk (w s).salt (targetNk s) (targetSalt s)) ≤ nfCollAdv) :
    V2.Campaign.mass G.experiment.law redirect ≤ (errorNK Q k L : ℝ) + guessAdv + nfCollAdv := by
  rw [mass_eq_yes_decide]
  exact external_redirect_bound_nk G.experiment.law Q k L redirect G.experiment.starkFailure
    targetNk targetSalt w hExtract
    (by rw [← mass_eq_yes_decide]; exact starkFailure_le_nk G fits hAuth)
    (by rw [← mass_eq_yes_decide]; exact hGuess)
    (by rw [← mass_eq_yes_decide]; exact hColl)

/-- **Full-viewer redirect resistance on `G.experiment.law`**:
discharges the STARK soundness term directly via `GameNK.starkFailure_le_nk G fits hAuth`
(zero assumed STARK soundness bound). -/
theorem full_viewer_redirect_of_game_nk {I V : Type} {h m n r L k Q : ℕ}
    (G : GameNK I V h m n r L k)
    (fits : ∀ s x, ScheduleFitsNK (G.queries s x) L Q k)
    (hAuth : ∀ s q, q ∈ G.experiment.spends s → ∃ i, G.experiment.authorised s q i)
    (redirect : V2.Compose.Sample (SeedsNK n) h L → Prop)
    (targetSk targetNk targetSalt : V2.Compose.Sample (SeedsNK n) h L → Digest24)
    (targetVal : V2.Compose.Sample (SeedsNK n) h L → ℕ)
    (targetAsset : V2.Compose.Sample (SeedsNK n) h L → M24)
    (pub : V2.Compose.Sample (SeedsNK n) h L → PublicPayment24)
    (w : V2.Compose.Sample (SeedsNK n) h L → SpendWitnessNK)
    (hExtract : ∀ s, redirect s → ¬ G.experiment.starkFailure s →
      inputCommitmentNK (pub s) (w s) =
        modelPoseidon24Ops.noteCommitment
          (splitOwner (authDigest (targetSk s)) (targetNk s))
          (targetVal s) (targetAsset s) (targetSalt s))
    {noteCollAdv viewerSpendAdv : ℝ}
    (hNoteColl : V2.Campaign.mass G.experiment.law (fun s =>
      History.NoteCommitCollisionNK (w s).owner (w s).inputValue.val (pub s).assetId (w s).salt
        (splitOwner (authDigest (targetSk s)) (targetNk s))
        (targetVal s) (targetAsset s) (targetSalt s)) ≤ noteCollAdv)
    (hViewerSpend : V2.Campaign.mass G.experiment.law (fun s =>
      WitnessedOwnerCompCollision (((w s).sk, (w s).nk), (targetSk s, targetNk s)) ∨
        authDigest (w s).sk = authDigest (targetSk s)) ≤ viewerSpendAdv) :
    V2.Campaign.mass G.experiment.law redirect ≤ (errorNK Q k L : ℝ) + noteCollAdv + viewerSpendAdv := by
  rw [mass_eq_yes_decide]
  exact full_viewer_redirect_bound_nk G.experiment.law Q k L redirect G.experiment.starkFailure
    targetSk targetNk targetSalt targetVal targetAsset pub w hExtract
    (by rw [← mass_eq_yes_decide]; exact starkFailure_le_nk G fits hAuth)
    (by rw [← mass_eq_yes_decide]; exact hNoteColl)
    (by rw [← mass_eq_yes_decide]; exact hViewerSpend)

#print axioms workNK_eq_b3_plus_overhead
#print axioms workNK_single_overhead
#print axioms workNK_accept_lt
#print axioms external_redirect_dichotomy
#print axioms committed_redirect_dichotomy
#print axioms external_redirect_bound_nk
#print axioms external_redirect_single_nk
#print axioms full_viewer_redirect_bound_nk
#print axioms full_viewer_redirect_single_nk
#print axioms external_redirect_of_game_nk
#print axioms full_viewer_redirect_of_game_nk

end V2Model.NK.Redirect
