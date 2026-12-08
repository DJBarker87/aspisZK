import PvFinalArith
import PvFinalPackVerify
import FixKeysPrivacyBridge
import FixStoreCampaign
import FixClosureTheorem
import FixQuickCheckBridge
import FixChainPost

/-!
# PvFinalBridge — Composition Bridges for `PvFinal.privacy_rust_page_final`

Provides the exact minimal bridges needed to compose all five Audit 28/29 fixes:
1. **`fix-keys` ↔ `fix-store` bridge (`KeysFresh` + `rom_upload_keys_game_hop_fresh`)**:
   `FixKeysGameHop.rom_upload_keys_game_hop` only conditioned on intra-call key injectivity
   (`∀ c, Injective (K c)`), whereas `FixStoreCampaign.emittedQuickCampaignObsStore_eq_reinsert_of_fresh`
   requires full campaign-wide freshness against the initial store `seen s0` and across all `8n`
   call slots (`CampaignFresh (seen s0) n d`).
   `rom_upload_keys_game_hop_fresh` upgrades the ROM game hop directly to `KeysFresh (seen s0) K`
   with exact bound `uploadFreshExtra Q_tot n (seen s0).card`.
2. **`fix-quick` + `fix-chain` + `fix-store` post-processed campaign observation**:
   - `pubPostFn`: the emitted `client-quick` `pubPostProcessProg` (`one_tx::pack` +
     `one_tx::verify_unobserved` + `PROOF_BYTES` + 688-byte `frame_for_publication`), whose query
     bound `≤ pubFinishQueries = 1,526` is PROVED directly on the emitted `client-quick` functions
     (`PvFinalPackCore` & `PvFinalPackVerify`).
   - `emittedClientQuickCampaignObsStorePost`: campaign observation running the `client-quick`
     emitted `NonDegenerateCheck`, arbitrary `WalletStoreContract` store `(S, s0, stStore)`,
     per-call `(avail, failure)`, `dupAbort = true`, and post-processor `pubPostFn`.
   - `emittedClientQuickCampaignObsStorePost_eq_projectObs`: reduces it to
     `projectObs ... (emittedQuickCampaignObsStore ... (compilePost ...))`.
3. **Permutation invariance under `Own3.randLaw` / `randCampaignLaw`** (`randCampaignLaw_mass_perm`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PvFinal

open scoped BigOperators
open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.T1AssemblyPivot (indicator)
open PTOP.PrivacyGame (average average_const average_equiv average_prod average_comm)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall HonestCall.Rev2 V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Own3
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Final
open PTOP.R2L.FixKeys PTOP.R2L.FixStore PTOP.R2L.FixQuick PTOP.R2L.FixChain
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Basic `indicator`, `average`, and `distributionDistance` Helpers -/

private theorem ind_nonneg (P : Prop) : (0 : ℚ) ≤ indicator P := by
  by_cases h : P <;> simp only [indicator, h, ↓reduceIte, le_refl, zero_le_one]

private theorem ind_le_one (P : Prop) : indicator P ≤ 1 := by
  by_cases h : P <;> simp only [indicator, h, ↓reduceIte, le_refl, zero_le_one]

private theorem ind_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  by_cases hP : P
  · simp only [indicator, hP, h hP, ↓reduceIte, le_refl]
  · simp only [indicator, hP, ↓reduceIte]; exact ind_nonneg Q

private theorem ind_or_le (P Q : Prop) : indicator (P ∨ Q) ≤ indicator P + indicator Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [indicator, hP, hQ]

private theorem ind_exists_finset_le {ι : Type} (s : Finset ι) (P : ι → Prop) :
    indicator (∃ i ∈ s, P i) ≤ ∑ i ∈ s, indicator (P i) := by
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i₀, hi₀, hP₀⟩ := h
    have hL : indicator (∃ i ∈ s, P i) = 1 := by
      have hex : ∃ i ∈ s, P i := ⟨i₀, hi₀, hP₀⟩
      simp only [indicator, hex, ↓reduceIte]
    have h1 : indicator (P i₀) = 1 := by simp only [indicator, hP₀, ↓reduceIte]
    rw [hL, ← h1]
    exact Finset.single_le_sum (fun i _ => ind_nonneg (P i)) hi₀
  · have hL : indicator (∃ i ∈ s, P i) = 0 := by simp only [indicator, h, ↓reduceIte]
    rw [hL]
    exact Finset.sum_nonneg (fun i _ => ind_nonneg (P i))

private theorem avg_eq_sum_div {T : Type} [Fintype T] (f : T → ℚ) :
    average f = (∑ t : T, f t) / (Fintype.card T : ℚ) := rfl

private theorem avg_nonneg {T : Type} [Fintype T] {f : T → ℚ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ average f :=
  div_nonneg (Finset.sum_nonneg (fun t _ => hf t)) (Nat.cast_nonneg _)

private theorem avg_mono {T : Type} [Fintype T] {f g : T → ℚ} (h : ∀ t, f t ≤ g t) :
    average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _ => h t)) (Nat.cast_nonneg _)

private theorem avg_add {T : Type} [Fintype T] (f g : T → ℚ) :
    average (fun t => f t + g t) = average f + average g := by
  simp only [avg_eq_sum_div, Finset.sum_add_distrib, add_div]

private theorem avg_sum {T ι : Type} [Fintype T] (s : Finset ι) (f : ι → T → ℚ) :
    average (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, average (f i) := by
  simp only [avg_eq_sum_div, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem avg_coord_marginal {ι B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype B] [Nonempty B] (i₀ : ι) (g : B → ℚ) :
    average (fun f : ι → B => g (f i₀)) = average g := by
  let e : _root_.Equiv (ι → B) (B × ({i : ι // i ≠ i₀} → B)) :=
    { toFun := fun f => (f i₀, fun j => f j.val)
      invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun f => by funext i; by_cases h : i = i₀ <;> simp [h]
      right_inv := fun ⟨b, r⟩ =>
        Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
  have h1 : average (fun f : ι → B => g (f i₀)) =
      average (fun p : B × ({i : ι // i ≠ i₀} → B) => g p.1) :=
    average_equiv e (fun p => g p.1)
  rw [h1, average_prod]
  simp only [average_const]

private theorem avg_ind_unit {T : Type} [Fintype T] [Nonempty T] (P : T → Prop) :
    0 ≤ average (fun t => indicator (P t)) ∧ average (fun t => indicator (P t)) ≤ 1 := by
  refine ⟨avg_nonneg (fun _ => ind_nonneg _), ?_⟩
  calc average (fun t => indicator (P t))
      ≤ average (fun _ : T => (1 : ℚ)) := avg_mono (fun _ => ind_le_one _)
    _ = 1 := average_const 1

private theorem dist_le_iff' (a b c : ℚ) :
    distributionDistance a b ≤ c ↔ (a - b ≤ c ∧ b - a ≤ c) := by
  simp [distributionDistance]

private theorem dist_le_one_unit {a b : ℚ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : distributionDistance a b ≤ 1 := by
  rw [dist_le_iff']; constructor <;> linarith

private theorem dist_exp_le {T : Type} (L : Law T) (f g : T → ℚ) :
    distributionDistance (expectation L f) (expectation L g) ≤
      expectation L (fun t => distributionDistance (f t) (g t)) := by
  have haux : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
      distributionDistance (listExpect xs f) (listExpect xs g) ≤
        listExpect xs (fun t => distributionDistance (f t) (g t)) := by
    intro xs
    induction xs with
    | nil => intro _; simp [listExpect, distributionDistance]
    | cons z zs ih =>
      intro hnn
      have hz0 : 0 ≤ z.2 := hnn z (by simp)
      have hzs := ih (fun w hw => hnn w (by simp [hw]))
      change distributionDistance (z.2 * f z.1 + listExpect zs f) (z.2 * g z.1 + listExpect zs g) ≤
        z.2 * distributionDistance (f z.1) (g z.1) +
          listExpect zs (fun t => distributionDistance (f t) (g t))
      rw [dist_le_iff'] at hzs ⊢
      have h1 : f z.1 - g z.1 ≤ distributionDistance (f z.1) (g z.1) := le_max_left _ _
      have h2 : g z.1 - f z.1 ≤ distributionDistance (f z.1) (g z.1) := le_max_right _ _
      have hm1 : z.2 * (f z.1 - g z.1) ≤ z.2 * distributionDistance (f z.1) (g z.1) :=
        mul_le_mul_of_nonneg_left h1 hz0
      have hm2 : z.2 * (g z.1 - f z.1) ≤ z.2 * distributionDistance (f z.1) (g z.1) :=
        mul_le_mul_of_nonneg_left h2 hz0
      constructor <;> linarith
  exact haux L.weights L.nonnegative

private theorem dist_avg_le {T : Type} [Fintype T] [Nonempty T] (f g : T → ℚ) :
    distributionDistance (average f) (average g) ≤
      average (fun t => distributionDistance (f t) (g t)) := by
  rw [← expectation_uniform, ← expectation_uniform, ← expectation_uniform]
  exact dist_exp_le (uniformLaw T) f g

private theorem exp_mono {T : Type} (L : Law T) {f g : T → ℚ} (h : ∀ t, f t ≤ g t) :
    expectation L f ≤ expectation L g := by
  have haux : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
      listExpect xs f ≤ listExpect xs g := by
    intro xs
    induction xs with
    | nil => intro _; simp [listExpect]
    | cons z zs ih =>
      intro hnn
      change z.2 * f z.1 + listExpect zs f ≤ z.2 * g z.1 + listExpect zs g
      exact add_le_add
        (mul_le_mul_of_nonneg_left (h z.1) (hnn z (by simp)))
        (ih (fun w hw => hnn w (by simp [hw])))
  exact haux L.weights L.nonnegative

private theorem exp_swap_avg {T A : Type} [Fintype A] [Nonempty A]
    (L : Law T) (f : T → A → ℚ) :
    expectation L (fun t => average (fun a => f t a)) =
      average (fun a => expectation L (fun t => f t a)) := by
  have haux : ∀ xs : List (T × ℚ),
      listExpect xs (fun t => average (fun a => f t a)) =
        average (fun a => listExpect xs (fun t => f t a)) := by
    intro xs
    induction xs with
    | nil => simp [listExpect, avg_eq_sum_div]
    | cons z zs ih =>
      change z.2 * average (fun a => f z.1 a) + listExpect zs (fun t => average (fun a => f t a)) =
        average (fun a => z.2 * f z.1 a + listExpect zs (fun t => f t a))
      rw [ih, avg_add]
      congr 1
      rw [avg_eq_sum_div, avg_eq_sum_div, mul_div_assoc', Finset.mul_sum]
  exact haux L.weights

/-! ## 2. `fix-keys` ↔ `fix-store` Bridge: `KeysFresh` & `rom_upload_keys_game_hop_fresh` -/

/-- Full campaign-wide freshness of the `8 * n` nonce keys `K : Fin n → Fin 8 → State`
against an initial seen-nonce set `B : Finset State`:
1. No drawn key belongs to `B`;
2. All `8 * n` keys across all `n` calls and all `8` attempt slots are pairwise distinct. -/
def KeysFresh {n : Nat} (B : Finset State) (K : Fin n → Fin 8 → State) : Prop :=
  (∀ (c : Fin n) (i : Fin 8), K c i ∉ B) ∧
  Function.Injective (fun p : Fin n × Fin 8 => K p.1 p.2)

/-- Under independent uniform 256-bit keys `K : Fin n → Fin 8 → State`, the probability that
`KeysFresh B K` fails is at most `(8 * n * B.card + Nat.choose (8 * n) 2) / 2^256`. -/
theorem not_keysFresh_average_le {n : Nat} (B : Finset State) :
    average (fun K : Fin n → Fin 8 → State => indicator (¬ KeysFresh B K)) ≤
      ((8 * n * B.card + Nat.choose (8 * n) 2 : Nat) : ℚ) / (2 : ℚ) ^ 256 := by
  have hsplit : ∀ K : Fin n → Fin 8 → State,
      indicator (¬ KeysFresh B K) ≤
        indicator (∃ p : Fin n × Fin 8, K p.1 p.2 ∈ B) +
        indicator (¬ Function.Injective (fun p : Fin n × Fin 8 => K p.1 p.2)) := by
    intro K
    refine (ind_mono ?_).trans (ind_or_le _ _)
    intro hnf
    by_cases h1 : ∀ (c : Fin n) (i : Fin 8), K c i ∉ B
    · exact Or.inr (fun hinj => hnf ⟨h1, hinj⟩)
    · left
      by_contra hno
      apply h1
      intro c i hmem
      exact hno ⟨(c, i), hmem⟩
  have hhit :
      average (fun K : Fin n → Fin 8 → State =>
        indicator (∃ p : Fin n × Fin 8, K p.1 p.2 ∈ B)) ≤
      (8 * n * B.card : ℚ) / (2 : ℚ) ^ 256 := by
    have hsingle : ∀ (p : Fin n × Fin 8) (b : State),
        average (fun K : Fin n → Fin 8 → State => indicator (K p.1 p.2 = b)) =
          1 / (2 : ℚ) ^ 256 := by
      intro p b
      let eCur : _root_.Equiv (Fin n → Fin 8 → State) (Fin n × Fin 8 → State) :=
        (Equiv.curry (Fin n) (Fin 8) State).symm
      have heq : average (fun K : Fin n → Fin 8 → State => indicator (K p.1 p.2 = b)) =
          average (fun f : Fin n × Fin 8 → State => indicator (f p = b)) :=
        average_equiv eCur (fun f => indicator (f p = b))
      rw [heq, avg_coord_marginal p (fun s : State => indicator (s = b)), avg_eq_sum_div]
      have hsum : (∑ s : State, indicator (s = b)) = 1 := by
        rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
        · simp only [indicator, ↓reduceIte]
        · intro s _ hne; simp only [indicator, hne, ↓reduceIte]
      rw [hsum, state_card_rat]
    calc average (fun K : Fin n → Fin 8 → State =>
            indicator (∃ p : Fin n × Fin 8, K p.1 p.2 ∈ B))
        ≤ average (fun K : Fin n → Fin 8 → State =>
            indicator (∃ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
              ∃ b ∈ B, K p.1 p.2 = b)) := by
          refine avg_mono (fun K => ind_mono ?_)
          rintro ⟨p, hp⟩
          exact ⟨p, Finset.mem_univ p, K p.1 p.2, hp, rfl⟩
      _ ≤ average (fun K : Fin n → Fin 8 → State =>
            ∑ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
              indicator (∃ b ∈ B, K p.1 p.2 = b)) :=
          avg_mono (fun K => ind_exists_finset_le _ _)
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ b ∈ B, K p.1 p.2 = b)) :=
          avg_sum _ _
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
            average (fun K : Fin n → Fin 8 → State =>
              ∑ b ∈ B, indicator (K p.1 p.2 = b)) :=
          Finset.sum_le_sum (fun p _ => avg_mono (fun K => ind_exists_finset_le B _))
      _ = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
            ∑ b ∈ B, average (fun K : Fin n → Fin 8 → State => indicator (K p.1 p.2 = b)) :=
          Finset.sum_congr rfl (fun p _ => avg_sum B _)
      _ = ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin 8)),
            ∑ _b ∈ B, (1 / (2 : ℚ) ^ 256) := by
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun b _ => hsingle p b))
      _ = (8 * n * B.card : ℚ) / (2 : ℚ) ^ 256 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  have hcoll :
      average (fun K : Fin n → Fin 8 → State =>
        indicator (¬ Function.Injective (fun p : Fin n × Fin 8 => K p.1 p.2))) ≤
      (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 256 := by
    let eIdx : _root_.Equiv (Fin (8 * n)) (Fin n × Fin 8) :=
      ((Equiv.prodComm (Fin n) (Fin 8)).trans finProdFinEquiv).symm
    let eFun : _root_.Equiv (Fin n → Fin 8 → State) (Fin (8 * n) → State) :=
      (Equiv.curry (Fin n) (Fin 8) State).symm.trans (Equiv.arrowCongr eIdx.symm (Equiv.refl State))
    have hiff : ∀ K : Fin n → Fin 8 → State,
        Function.Injective (fun p : Fin n × Fin 8 => K p.1 p.2) ↔
        Function.Injective (eFun K) := by
      intro K
      constructor
      · intro h a b hab
        exact eIdx.injective (h (by simpa [eFun, Function.uncurry] using hab))
      · intro h p₁ p₂ hp
        have h' : eFun K (eIdx.symm p₁) = eFun K (eIdx.symm p₂) := by
          simpa [eFun, Function.uncurry] using hp
        exact eIdx.symm.injective (h h')
    have heq : average (fun K : Fin n → Fin 8 → State =>
          indicator (¬ Function.Injective (fun p : Fin n × Fin 8 => K p.1 p.2))) =
        average (fun f : Fin (8 * n) → State => indicator (¬ Function.Injective f)) := by
      have h1 : (fun K : Fin n → Fin 8 → State =>
            indicator (¬ Function.Injective (fun p : Fin n × Fin 8 => K p.1 p.2))) =
          (fun K => indicator (¬ Function.Injective (eFun K))) := by
        funext K; simp only [hiff]
      rw [h1]
      exact average_equiv eFun (fun f => indicator (¬ Function.Injective f))
    rw [heq, ← state_card_rat]
    exact not_injective_average_le (8 * n) State
  have havg : average (fun K : Fin n → Fin 8 → State => indicator (¬ KeysFresh B K)) ≤
      (8 * n * B.card : ℚ) / (2 : ℚ) ^ 256 + (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 256 := by
    refine (avg_mono hsplit).trans ?_
    rw [avg_add]
    exact add_le_add hhit hcoll
  push_cast
  linarith

/-- **ROM Game-Hop Lemma Upgraded to Full Store Freshness (`KeysFresh B K`)**:
Minimal bridge composing `fix-keys` (`upload.rs:46-77` key derivation) with `fix-store`
(arbitrary `WalletStoreContract` store with initial seen-nonce set `B = seen s0`). -/
theorem rom_upload_keys_game_hop_fresh
    {n : Nat} {Aux α : Type}
    (B : Finset State)
    (D : Finset Bytes) (outside : Bytes → State)
    (base program : Fin n → State)
    (auxLaw : Law Aux)
    (F_real F_ideal : (Bytes → State) → (Fin n → Fin 8 → State) → Aux → α)
    (Q : (Bytes → State) → (Fin n → Fin 8 → State) → Aux → List Bytes)
    (Q_tot : Nat)
    (hfresh_eq : ∀ H K aux, KeysFresh B K → F_real H K aux = F_ideal H K aux)
    (htrace : ∀ H₁ H₂ K aux, (∀ q ∈ Q H₁ K aux, H₁ q = H₂ q) →
      F_ideal H₁ K aux = F_ideal H₂ K aux)
    (hbudget : ∀ H K aux, (Q H K aux).length ≤ Q_tot)
    (test : α → Prop) :
    distributionDistance
      ((uploadRealLaw D outside base program auxLaw).mass (fun x => test (F_real x.1 x.2.1 x.2.2)))
      ((uploadIdealLaw D outside auxLaw).mass (fun x => test (F_ideal x.1 x.2.1 x.2.2))) ≤
      uploadFreshExtra (Q_tot : ℚ) n B.card := by
  have hReal : (uploadRealLaw D outside base program auxLaw).mass
        (fun x => test (F_real x.1 x.2.1 x.2.2)) =
      expectation auxLaw (fun aux =>
        average (fun seeds : Fin n → Fin 8 → Seed32 =>
          expectation (uploadOracleLaw D outside base program seeds) (fun H =>
            indicator (test (F_real H (uploadKeys H base program seeds) aux))))) := by
    rw [mass_expectation, uploadRealLaw, expectation_bind, expectation_uniform]
    simp_rw [expectation_bind, expectation_push]
    simp_rw [FixStore.expectation_comm (uploadOracleLaw D outside base program _) auxLaw]
    rw [← exp_swap_avg auxLaw]
  have hIdeal : (uploadIdealLaw D outside auxLaw).mass
        (fun x => test (F_ideal x.1 x.2.1 x.2.2)) =
      expectation auxLaw (fun aux =>
        average (fun table : ↥D → State =>
          average (fun K : Fin n → Fin 8 → State =>
            indicator (test (F_ideal (extendTable D outside table) K aux))))) := by
    rw [mass_expectation, uploadIdealLaw, expectation_bind, expectation_uniform]
    simp_rw [expectation_bind, expectation_uniform, expectation_push]
    simp_rw [← exp_swap_avg auxLaw]
  rw [hReal, hIdeal]
  have hper_aux : ∀ aux : Aux,
      distributionDistance
        (average (fun seeds : Fin n → Fin 8 → Seed32 =>
          expectation (uploadOracleLaw D outside base program seeds) (fun H =>
            indicator (test (F_real H (uploadKeys H base program seeds) aux)))))
        (average (fun table : ↥D → State =>
          average (fun K : Fin n → Fin 8 → State =>
            indicator (test (F_ideal (extendTable D outside table) K aux))))) ≤
      uploadFreshExtra (Q_tot : ℚ) n B.card := by
    intro aux
    set pIdeal : ℚ :=
      average (fun table : ↥D → State =>
        average (fun K : Fin n → Fin 8 → State =>
          indicator (test (F_ideal (extendTable D outside table) K aux))))
    have hpIdeal_eq : pIdeal = average (fun _seeds : Fin n → Fin 8 → Seed32 => pIdeal) :=
      (average_const pIdeal).symm
    have hper_seed : ∀ seeds : Fin n → Fin 8 → Seed32,
        distributionDistance
          (expectation (uploadOracleLaw D outside base program seeds) (fun H =>
            indicator (test (F_real H (uploadKeys H base program seeds) aux))))
          pIdeal ≤
        indicator (¬ SeedsDistinct seeds) +
        average (fun table : ↥D → State =>
          average (fun K : Fin n → Fin 8 → State =>
            indicator (∃ p : Fin n × Fin 8,
              cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                Q (extendTable D outside table) K aux))) +
        average (fun K : Fin n → Fin 8 → State => indicator (¬ KeysFresh B K)) := by
      intro seeds
      by_cases hd : SeedsDistinct seeds
      · rw [uploadOracleLaw_eq_patchOracle D outside base program hd]
        have hup : ∀ (table : ↥D → State) (K : Fin n → Fin 8 → State),
            uploadKeys (patchOracle base program seeds K (extendTable D outside table))
              base program seeds = K :=
          fun table K => patchOracle_uploadKeys base program hd K (extendTable D outside table)
        simp_rw [hup]
        have hstep1 :
            distributionDistance
              (average (fun table : ↥D → State =>
                average (fun K : Fin n → Fin 8 → State =>
                  indicator (test (F_real (patchOracle base program seeds K
                    (extendTable D outside table)) K aux)))))
              pIdeal ≤
            average (fun table : ↥D → State =>
              average (fun K : Fin n → Fin 8 → State =>
                distributionDistance
                  (indicator (test (F_real (patchOracle base program seeds K
                    (extendTable D outside table)) K aux)))
                  (indicator (test (F_ideal (extendTable D outside table) K aux))))) := by
          refine (dist_avg_le _ _).trans ?_
          exact avg_mono (fun table => dist_avg_le _ _)
        have hstep2 : ∀ (table : ↥D → State) (K : Fin n → Fin 8 → State),
            distributionDistance
              (indicator (test (F_real (patchOracle base program seeds K
                (extendTable D outside table)) K aux)))
              (indicator (test (F_ideal (extendTable D outside table) K aux))) ≤
            indicator (∃ p : Fin n × Fin 8,
              cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                Q (extendTable D outside table) K aux) +
            indicator (¬ KeysFresh B K) := by
          intro table K
          let P_hit : Prop := ∃ p : Fin n × Fin 8,
            cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
              Q (extendTable D outside table) K aux
          let P_nf : Prop := ¬ KeysFresh B K
          change _ ≤ indicator P_hit + indicator P_nf
          by_cases hhit : P_hit
          · have h1 : distributionDistance
                (indicator (test (F_real (patchOracle base program seeds K
                  (extendTable D outside table)) K aux)))
                (indicator (test (F_ideal (extendTable D outside table) K aux))) ≤ 1 :=
              dist_le_one_unit (ind_nonneg _) (ind_le_one _) (ind_nonneg _) (ind_le_one _)
            have h2 : indicator P_hit = 1 := by simp only [indicator, hhit, ↓reduceIte]
            linarith [ind_nonneg P_nf]
          · by_cases hnf : P_nf
            · have h1 : distributionDistance
                  (indicator (test (F_real (patchOracle base program seeds K
                    (extendTable D outside table)) K aux)))
                  (indicator (test (F_ideal (extendTable D outside table) K aux))) ≤ 1 :=
                dist_le_one_unit (ind_nonneg _) (ind_le_one _) (ind_nonneg _) (ind_le_one _)
              have h2 : indicator P_nf = 1 := by simp only [indicator, hnf, ↓reduceIte]
              linarith [ind_nonneg P_hit]
            · have hkf : KeysFresh B K := Classical.not_not.mp hnf
              have hagree : ∀ q ∈ Q (extendTable D outside table) K aux,
                  extendTable D outside table q =
                    patchOracle base program seeds K (extendTable D outside table) q := by
                intro q hq
                have hnot : q ∉ cwsSet base program seeds := by
                  intro hmem
                  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem
                  exact hhit ⟨p, hp.symm ▸ hq⟩
                exact (patchOracle_eq_of_not_mem base program seeds K _ hnot).symm
              have heqF :
                  F_real (patchOracle base program seeds K (extendTable D outside table)) K aux =
                    F_ideal (extendTable D outside table) K aux := by
                rw [hfresh_eq _ K aux hkf]
                exact (htrace _ _ K aux hagree).symm
              rw [heqF]
              simp only [distributionDistance, sub_self, max_self]
              linarith [ind_nonneg P_hit, ind_nonneg P_nf]
        have hstep3 :
            average (fun table : ↥D → State =>
              average (fun K : Fin n → Fin 8 → State =>
                indicator (∃ p : Fin n × Fin 8,
                  cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                    Q (extendTable D outside table) K aux) +
                indicator (¬ KeysFresh B K))) =
            average (fun table : ↥D → State =>
              average (fun K : Fin n → Fin 8 → State =>
                indicator (∃ p : Fin n × Fin 8,
                  cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                    Q (extendTable D outside table) K aux))) +
            average (fun K : Fin n → Fin 8 → State => indicator (¬ KeysFresh B K)) := by
          simp_rw [avg_add]
          rw [average_const]
        have hcomb :
            distributionDistance
              (average (fun table : ↥D → State =>
                average (fun K : Fin n → Fin 8 → State =>
                  indicator (test (F_real (patchOracle base program seeds K
                    (extendTable D outside table)) K aux)))))
              pIdeal ≤
            average (fun table : ↥D → State =>
              average (fun K : Fin n → Fin 8 → State =>
                indicator (∃ p : Fin n × Fin 8,
                  cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                    Q (extendTable D outside table) K aux))) +
            average (fun K : Fin n → Fin 8 → State => indicator (¬ KeysFresh B K)) := by
          refine hstep1.trans ?_
          rw [← hstep3]
          exact avg_mono (fun table => avg_mono (fun K => hstep2 table K))
        have hnd : indicator (¬ SeedsDistinct seeds) = 0 := by
          simp only [indicator, hd, not_true_eq_false, ↓reduceIte]
        linarith
      · have hL0 : 0 ≤ expectation (uploadOracleLaw D outside base program seeds) (fun H =>
            indicator (test (F_real H (uploadKeys H base program seeds) aux))) := by
          rw [uploadOracleLaw, expectation_push, expectation_uniform]
          exact avg_nonneg (fun _ => ind_nonneg _)
        have hL1 : expectation (uploadOracleLaw D outside base program seeds) (fun H =>
            indicator (test (F_real H (uploadKeys H base program seeds) aux))) ≤ 1 := by
          rw [uploadOracleLaw, expectation_push, expectation_uniform]
          exact (avg_ind_unit _).2
        have hR0 : 0 ≤ pIdeal :=
          avg_nonneg (fun _ => avg_nonneg (fun _ => ind_nonneg _))
        have hR1 : pIdeal ≤ 1 := by
          calc pIdeal
              ≤ average (fun _ : ↥D → State => (1 : ℚ)) :=
                avg_mono (fun _ => (avg_ind_unit _).2)
            _ = 1 := average_const 1
        have h1 : distributionDistance _ pIdeal ≤ 1 := dist_le_one_unit hL0 hL1 hR0 hR1
        have hnd : indicator (¬ SeedsDistinct seeds) = 1 := by
          simp only [indicator, hd, not_false_eq_true, ↓reduceIte]
        have hnn1 : 0 ≤ average (fun table : ↥D → State =>
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ p : Fin n × Fin 8,
                cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                  Q (extendTable D outside table) K aux))) :=
          avg_nonneg (fun _ => avg_nonneg (fun _ => ind_nonneg _))
        have hnn2 : 0 ≤ average (fun K : Fin n → Fin 8 → State => indicator (¬ KeysFresh B K)) :=
          avg_nonneg (fun _ => ind_nonneg _)
        linarith
    have hhit_avg :
        average (fun seeds : Fin n → Fin 8 → Seed32 =>
          average (fun table : ↥D → State =>
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ p : Fin n × Fin 8,
                cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                  Q (extendTable D outside table) K aux)))) ≤
        (Q_tot : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 := by
      rw [average_comm]
      have hinner : ∀ table : ↥D → State,
          average (fun seeds : Fin n → Fin 8 → Seed32 =>
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ p : Fin n × Fin 8,
                cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                  Q (extendTable D outside table) K aux))) ≤
          (Q_tot : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 := by
        intro table
        rw [average_comm]
        calc average (fun K : Fin n → Fin 8 → State =>
              average (fun seeds : Fin n → Fin 8 → Seed32 =>
                indicator (∃ p : Fin n × Fin 8,
                  cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                    Q (extendTable D outside table) K aux)))
            ≤ average (fun _K : Fin n → Fin 8 → State =>
                (Q_tot : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192) := by
              refine avg_mono (fun K => ?_)
              refine (cws_list_hit_average_le base program (Q (extendTable D outside table) K aux)).trans ?_
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle : ((Q (extendTable D outside table) K aux).filter
                  (fun q => decide (IsCwsInput q))).length ≤ Q_tot :=
                (List.length_filter_le _ _).trans (hbudget (extendTable D outside table) K aux)
              exact_mod_cast hle
          _ = (Q_tot : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 := average_const _
      calc average (fun table : ↥D → State => _)
          ≤ average (fun _table : ↥D → State => (Q_tot : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192) :=
            avg_mono hinner
        _ = (Q_tot : ℚ) * (8 * n : ℚ) / (2 : ℚ) ^ 192 := average_const _
    have hmain :
        distributionDistance
          (average (fun seeds : Fin n → Fin 8 → Seed32 =>
            expectation (uploadOracleLaw D outside base program seeds) (fun H =>
              indicator (test (F_real H (uploadKeys H base program seeds) aux)))))
          pIdeal ≤
        average (fun seeds : Fin n → Fin 8 → Seed32 => indicator (¬ SeedsDistinct seeds)) +
        average (fun seeds : Fin n → Fin 8 → Seed32 =>
          average (fun table : ↥D → State =>
            average (fun K : Fin n → Fin 8 → State =>
              indicator (∃ p : Fin n × Fin 8,
                cwsAddr (base p.1) (seeds p.1 p.2) (program p.1) ∈
                  Q (extendTable D outside table) K aux)))) +
        average (fun K : Fin n → Fin 8 → State => indicator (¬ KeysFresh B K)) := by
      conv_lhs => rw [hpIdeal_eq]
      refine (dist_avg_le _ _).trans ?_
      refine (avg_mono hper_seed).trans ?_
      rw [avg_add, avg_add, average_const]
    unfold uploadFreshExtra
    linarith [hmain, not_seedsDistinct_average_le n, hhit_avg, @not_keysFresh_average_le n B]
  calc distributionDistance (expectation auxLaw _) (expectation auxLaw _)
      ≤ expectation auxLaw (fun aux => distributionDistance _ _) := dist_exp_le auxLaw _ _
    _ ≤ expectation auxLaw (fun _aux => uploadFreshExtra (Q_tot : ℚ) n B.card) :=
        exp_mono auxLaw hper_aux
    _ = uploadFreshExtra (Q_tot : ℚ) n B.card := expectation_const auxLaw _

/-- `KeysFresh B K` implies `FixStore.CampaignFresh B n` on the draw constructed by `drawWithUpload`. -/
theorem keysFresh_imp_campaignFresh
    {F' E' : Type} [Field F'] [Field E'] [Fintype F'] [Fintype E']
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F' E')
    {n : Nat} (B : Finset State) (H : Bytes → State)
    (K : Fin n → Fin 8 → State) (seeds : Fin n → Multi.TableSeed P) (rest : MultiCampaign.Rest P)
    (hkf : KeysFresh B K) :
    CampaignFresh B n (drawWithUpload P H K seeds rest) := by
  have hslot : ∀ (i : Fin n) (k : Fin 8),
      (publicCoins ((drawWithUpload P H K seeds rest).samplerCoins i.val).realCoins k.val).1 = K i k := by
    intro i k
    change (publicCoins (MultiCampaign.seedAt P rest.tailSeed
      (fun c => setSeedRealNonces (seeds c) (K c)) i.val).realCoins k.val).1 = K i k
    simp only [MultiCampaign.seedAt, i.isLt, ↓reduceDIte, setSeedRealNonces, setNonces,
      publicCoins, coinsOf50, Nat.mod_eq_of_lt k.isLt]
  refine ⟨?_, ?_⟩
  · intro i k
    rw [hslot i k]
    exact hkf.1 i k
  · intro i1 i2 k1 k2 hne heq
    rw [hslot i1 k1, hslot i2 k2] at heq
    exact hne (hkf.2 heq)

/-! ## 3. Permutation Invariance on `Own3.randLaw` / `randCampaignLaw` -/

theorem randLaw_mass_perm
    {F' E' : Type} [Field F'] [Field E'] [Fintype F'] [Fintype E']
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F' E')
    (D : Finset Bytes) (n p : Nat)
    (outside : Bytes → State) (tailSeed : Multi.TableSeed P)
    (wallet : Law PC50) (ownLaw : Law (Fin p → PC50))
    (π : _root_.Equiv.Perm (Fin n))
    (E : Draw Unit Bytes State (Multi.TableSeed P) → Prop) :
    (Own3.randLaw P D n p outside tailSeed wallet ownLaw).mass (fun d => E (permDraw n π d)) =
    (Own3.randLaw P D n p outside tailSeed wallet ownLaw).mass E := by
  rw [Own3.randLaw_mass, Own3.randLaw_mass]
  congr 1
  funext ownCoins
  exact multiCampaign_law_mass_perm P D n (Own3.restOf P outside tailSeed ownCoins) wallet π E

/-! ## 4. Emitted `client-quick` On-Chain Post-Processor & Combined Campaign Observation -/

/-- On-chain post-processor `Program` wrapping the emitted `client-quick`
`pubPostProcessWith Asm.oracleDigest` (`one_tx::pack` + `one_tx::verify_unobserved` +
`PROOF_BYTES` + 688-byte `frame_for_publication`), looked up solely from public input `x`. -/
noncomputable def pubPostFn (platform : I1.PlatformWord64)
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length) :
    AspisRR.Public → Wire → HonestCall.Program Bytes State (Reply Wire) :=
  fun x w =>
    let idx := Multi.lookup (compiledRows (anyTable U')) fallback x
    pubPostProcessProg platform (compiledPubOf U' idx)
      (compiledOfTable U' idx).public_statement.candidate_afterstate (some w)

theorem evalProgram_pubPostFn (platform : I1.PlatformWord64)
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (x : AspisRR.Public) (w : Wire) (H : Hash) :
    ManySpend.TraceFold.evalProgram H (pubPostFn platform U' fallback x w) =
      let idx := Multi.lookup (compiledRows (anyTable U')) fallback x
      pubPostProcessWith Asm.oracleDigest H (compiledPubOf U' idx)
        (compiledOfTable U' idx).public_statement.candidate_afterstate (some w) :=
  evalProgram_pubPostProcessProg platform _ _ (some w) H

theorem queries_pubPostFn_le (platform : I1.PlatformWord64)
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (x : AspisRR.Public) (w : Wire) (H : Hash) :
    ManySpend.FiniteTree.queries H (pubPostFn platform U' fallback x w) ≤ pubFinishQueries :=
  queries_pubPostProcessProg_le platform _ _ (some w) H

/-- **Combined Real-World Emitted-Rust Campaign Observation**:
1. Runs the `client-quick` emitted `prover.prove_masked_retrying_from_timed_with_digest`
   directly with the emitted `client-quick` `prover.NonDegenerateCheck` instance (`fix-quick`),
2. Uses an arbitrary wallet nonce store `(S, s0, stStore)` with per-call availability/failure
   `(avail, failure)` (`fix-store`),
3. Enforces `upload.rs:64-66` intra-call duplicate-key refusal (`dupAbort = true`, `fix-keys`),
4. Delivers to the adaptive observer `C' : PostCampaign` ONLY the on-chain framed output of
   `pubPostFn` (`one_tx::pack` + `one_tx::verify_unobserved` + `PROOF_BYTES` + 688-byte
   `frame_for_publication`), hiding both the raw 57,607-byte wire proof and `pubPostFn`'s
   internal oracle queries (`fix-chain`). -/
def emittedClientQuickCampaignObsStorePost {S : Type}
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (platform : I1.PlatformWord64)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    Bool × List (PostSeen AspisRR.Public ManySpend.Request Wire Wire Bytes State Unit) :=
  let rows := compiledRows (anyTable U')
  campaignLoopPost
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    rel.relation
    (fun i _ _ x H sc store =>
      if dupAbort && decide (∃ a b : Fin 8, a ≠ b ∧
          (publicCoins sc.realCoins a.val).1 = (publicCoins sc.realCoins b.val).1) then
        (none, store)
      else
        let idx := Multi.lookup rows fallback x
        emittedRetryReplyAndStoreGen stStore
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          (compiledPubOf U' idx) (compiledOfTable U' idx)
          (avail i) (failure i) x H sc.realCoins store)
    (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (pubPostFn platform U' fallback) env d C' () s0 0 0 0

/-- Deterministic projection reduction for `emittedClientQuickCampaignObsStorePost`:
uses `emitted_nonDegenerateCheck_eq_nonDegenerateCheckInst` (`rfl`), `queries_pubPostFn_le`
(PROVED `≤ 1,526` on emitted `client-quick` `pack` + `verify_unobserved`), and
`FixChain.campaignLoopPost_eq_projectObs`. -/
theorem emittedClientQuickCampaignObsStorePost_eq_projectObs {S : Type}
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (s0 : S)
    (stStore : StateOnlyMaskNonceStore S)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (platform : I1.PlatformWord64)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (C' : PostCampaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Wire Bytes State Unit)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U')))) :
    emittedClientQuickCampaignObsStorePost U' fallback entry rel s0 stStore avail failure dupAbort
      platform env C' d =
    projectObs (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput)
      (pubPostFn platform U' fallback) pubFinishQueries ()
      (emittedQuickCampaignObsStore U' fallback entry rel s0 stStore avail failure dupAbort env
        (compilePost (fun (_ : Unit) (r : ManySpend.Request) => r.publicInput) env.contextStep
          (pubPostFn platform U' fallback) pubFinishQueries C' ()) d) := by
  unfold emittedClientQuickCampaignObsStorePost emittedQuickCampaignObsStore
  exact campaignLoopPost_eq_projectObs _ _ _ _ _
    (pubPostFn platform U' fallback) pubFinishQueries
    (queries_pubPostFn_le platform U' fallback) env d C' () s0 0 0 0

end PvFinal
end
