import E2ETheoremB3Oracle
import AspisRRPageOutCore

/-!
# E2ETheoremB4Oracle — Joint Seed/Coins/Oracle Measure for Synchronised Single-Experiment F1+F2 (B3-3)

Extends `E2ETheoremB3Oracle` so that F1's campaign driver can depend on the EXACT SAME honest-user
upload seeds `seeds : Fin n → Fin 8 → Seed32` and honest-user wallet coins `rc : Fin n → PC50`
drawn inside `uploadLawInd` for F2, while remaining on ONE probability measure and ONE SHA-256
random oracle `H = d.oracle`:

1. `uploadSeedLaw`: keeps `(seeds, rc, d)` from `FixKeys.uploadRealLaw` before projecting to
   `d = drawWithUploadKeys ...`, so `FiniteLaw.push (uploadSeedLaw ...) (fun x => x.2.2) = uploadLawInd ...`.
2. `unifiedSeedMass`: single probability measure over `(i ~ Phi, (seeds, rc, d) ~ uploadSeedLaw i, coins ~ RawCoins)`.
3. `unifiedSeedMass_f2_eq`: any F2 event `E i d` depending only on `(i, d)` has `unifiedSeedMass`
   identically equal to `tableLawExp Phi (fun i => (uploadLawInd ...).mass (E i))` (zero error).
4. `unifiedSeedMass_f1_param_le`: any F1 event `Ev i seeds rc H coins` whose carrier
   `S i seeds rc ⊆ dom ∪ cwsSet (base i) (program i) seeds` satisfies
   `∀ g, campaignMass (S i seeds rc) g (Ev i seeds rc) ≤ B` transfers directly onto `unifiedSeedMass`
   with ZERO extra error term — enabling F1 to drive honest calls from the exact `(seeds, rc)` of `d`.
5. `unifiedSeedMass_fresh_nz_complement_le`: proves that the complement of
   `KeysFresh (seen s0) K ∧ AllBatchNonZeroTape0 K rc` has `unifiedSeedMass` bounded by
   `freshNzFailBound n (seen s0).card` (and `≤ (7814 / 10^6) * n / 2^100` for `n ≤ 2^20`, `(seen s0).card ≤ 2^80`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AspisE2E.TheoremB4

open Classical
open scoped BigOperators
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisR1
open AspisE2E.CampaignConservation (campaignMass)
open AspisE2E.TheoremB3 (uniform_superset_campaignMass_le)
open PTOP.R2L.FixKeys (Seed32 cwsSet uploadOracleLaw uploadRealLaw uploadIdealLaw uploadKeys
  extendTable rom_upload_keys_game_hop_total)
open PTOP.AspisPrivacyCertificate50P (PC50)
open PTOP.Satisfier (walletMu walletNu wallet_product)
open ManySpend ManySpend.Multi ManySpend.MultiRpl ManySpend.FiniteLaw ManySpend.PublicSampler
open ManySpend.RrFinalM2 (tableLawExp)
open HonestCall
open AspisRRPage (uploadLawInd drawWithUploadKeys KeysFresh not_keysFresh_uploadIdealLaw_le)
open AspisRRPageOut (AllBatchNonZeroTape0 not_allBatchNonZeroTape0_uploadIdealLaw_le)

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Finset.univ Fintype.card drawWithUploadKeys
attribute [local irreducible] AspisE2E.HKDFKeyIndep.uniformKeys
  AspisE2E.HKDFKeyIndep.idealKeyProduct AspisE2E.HKDFKeyIndep.pushLaw

/-- Joint sample type carrying the upload seeds, pre-nonce wallet coins, and derived `Draw`. -/
abbrev UploadSeedSample (n : Nat) (Seed : Type) :=
  (Fin n → Fin 8 → Seed32) × (Fin n → PC50) × Draw Unit Bytes State Seed

/-- Joint law keeping `(seeds, rc, d)` where `d = drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc`. -/
def uploadSeedLaw
    {F E_f : Type} [Field F] [Field E_f] [Fintype F] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → V1Close.PublicProtocol pivot F E_f)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (base program : Fin n → State) :
    Law (UploadSeedSample n (MultiRpl.Seed P)) :=
  let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
  bind (uniformLaw (Fin n → Fin 8 → Seed32)) (fun seeds =>
    bind (uploadOracleLaw D rest.outside base program seeds) (fun H =>
      push (tapeLaw wallet n) (fun rc =>
        (seeds, rc, drawWithUploadKeys P D n rest H (uploadKeys H base program seeds) rc))))

/-- Unified probability measure for a single synchronised F1+F2 experiment over
`(i ~ Phi, (seeds, rc, d) ~ lawSeed i, coins ~ RawCoins)`. -/
def unifiedSeedMass {I : Type} {Seed : I → Type} (n : Nat)
    (Phi : Law I)
    (lawSeed : ∀ i : I, Law (UploadSeedSample n (Seed i)))
    (E : ∀ i : I, UploadSeedSample n (Seed i) → GSConcreteByteDecoderBank.RawCoins → Prop) : ℚ :=
  tableLawExp Phi (fun i =>
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      (lawSeed i).mass (fun x => E i x coins)))

/-- Exact bound on `¬ KeysFresh (seen s0) K ∨ ¬ AllBatchNonZeroTape0 K rc` under `uploadRealLaw`. -/
def freshNzFailBound (n seenCard : Nat) : ℚ :=
  ((Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 + (28 * (n : ℚ)) / (2 : ℚ) ^ 256) +
  (((8 * n * seenCard + 56 * n * n : Nat) : ℚ) / (2 : ℚ) ^ 190 +
    (24 * (n : ℚ)) / (2 : ℚ) ^ 256)

theorem freshNzFailBound_nonneg (n seenCard : Nat) : 0 ≤ freshNzFailBound n seenCard := by
  unfold freshNzFailBound
  positivity

theorem freshNzFailBound_linear_le (n seenCard : Nat)
    (hn : n ≤ 2 ^ 20) (hseen : seenCard ≤ 2 ^ 80) :
    freshNzFailBound n seenCard ≤ ((7814 : ℚ) / 10 ^ 6 * (n : ℚ)) / (2 : ℚ) ^ 100 := by
  unfold freshNzFailBound
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg _
  have hnU : (n : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hn
  have hsU : (seenCard : ℚ) ≤ (2 : ℚ) ^ 80 := by exact_mod_cast hseen
  have hpow : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  rw [le_div_iff₀ hpow]
  have hch : (Nat.choose (8 * n) 2 : ℚ) ≤ 64 * (n : ℚ) * (n : ℚ) := by
    have hle : Nat.choose (8 * n) 2 ≤ (8 * n) * (8 * n) := by
      rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have hq : ((Nat.choose (8 * n) 2 : Nat) : ℚ) ≤ (((8 * n) * (8 * n) : Nat) : ℚ) := by
      exact_mod_cast hle
    push_cast at hq
    linarith
  have hnn : (n : ℚ) * (n : ℚ) ≤ (2 : ℚ) ^ 20 * (n : ℚ) :=
    mul_le_mul hnU (le_refl _) hn0 (by positivity)
  have hns : 8 * (n : ℚ) * (seenCard : ℚ) ≤ 8 * (n : ℚ) * (2 : ℚ) ^ 80 :=
    mul_le_mul_of_nonneg_left hsU (by positivity)
  push_cast
  nlinarith

private theorem average_eq_mean {α : Type} [Fintype α] (f : α → ℚ) :
    PTOP.PrivacyGame.average f = mean f := rfl

private theorem mean_le_const {α : Type} [Fintype α] [Nonempty α] (f : α → ℚ) (B : ℚ)
    (h : ∀ x, f x ≤ B) : mean f ≤ B := by
  unfold mean
  have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α)
  rw [div_le_iff₀ hpos]
  calc
    ∑ x : α, f x ≤ ∑ _x : α, B := Finset.sum_le_sum (fun x _ => h x)
    _ = (Fintype.card α : ℚ) * B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = B * (Fintype.card α : ℚ) := mul_comm _ _

private theorem mean_mono_local {α : Type} [Fintype α] {f g : α → ℚ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem mean_add_local {α : Type} [Fintype α] (f g : α → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

private theorem mean_const_local {α : Type} [Fintype α] [Nonempty α] (c : ℚ) :
    mean (fun _ : α => c) = c := by
  unfold mean
  have hne : (Fintype.card α : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ c hne]

private theorem mean_comm_local {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℚ) :
    mean (fun a => mean (fun b => f a b)) = mean (fun b => mean (fun a => f a b)) := by
  unfold mean
  simp_rw [← Finset.sum_div, div_div, mul_comm (Fintype.card α : ℚ) (Fintype.card β : ℚ)]
  rw [Finset.sum_comm]

private theorem law_mass_eq_expectation {T : Type} (L : Law T) (P : T → Prop) :
    L.mass P = expectation L (fun x => indicator (P x)) := by
  have hsum : ∀ ws : List (T × ℚ),
      (ws.map fun p => if P p.1 then p.2 else 0).sum =
      (ws.map fun p => p.2 * indicator (P p.1)).sum := by
    intro ws
    induction ws with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases hP : P p.1 <;> simp [indicator, hP]
  unfold Law.mass expectation listExpect
  exact hsum L.weights

private theorem law_mass_mono_local {T : Type} (L : Law T) (P Q : T → Prop)
    (h : ∀ x, P x → Q x) : L.mass P ≤ L.mass Q := by
  have hsum : ∀ ws : List (T × ℚ), (∀ p ∈ ws, 0 ≤ p.2) →
      (ws.map fun p => if P p.1 then p.2 else 0).sum ≤
      (ws.map fun p => if Q p.1 then p.2 else 0).sum := by
    intro ws
    induction ws with
    | nil => intro _; exact le_rfl
    | cons p rest ih =>
      intro hnn
      simp only [List.map_cons, List.sum_cons]
      have hp : (if P p.1 then p.2 else 0) ≤ (if Q p.1 then p.2 else 0) := by
        by_cases hP : P p.1
        · simp [hP, h p.1 hP]
        · by_cases hQ : Q p.1
          · simp [hP, hQ, hnn p List.mem_cons_self]
          · simp [hP, hQ]
      exact add_le_add hp (ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq)))
  exact hsum L.weights (fun p hp => L.nonnegative p hp)

private theorem law_mass_or_le_local {T : Type} (L : Law T) (P Q : T → Prop) :
    L.mass (fun x => P x ∨ Q x) ≤ L.mass P + L.mass Q := by
  rw [law_mass_eq_expectation, law_mass_eq_expectation, law_mass_eq_expectation]
  have hsum : ∀ ws : List (T × ℚ), (∀ p ∈ ws, 0 ≤ p.2) →
      (ws.map fun p => p.2 * indicator (P p.1 ∨ Q p.1)).sum ≤
      (ws.map fun p => p.2 * indicator (P p.1)).sum +
      (ws.map fun p => p.2 * indicator (Q p.1)).sum := by
    intro ws
    induction ws with
    | nil => intro _; simp
    | cons p rest ih =>
      intro hnn
      simp only [List.map_cons, List.sum_cons]
      have hp : p.2 * indicator (P p.1 ∨ Q p.1) ≤
          p.2 * indicator (P p.1) + p.2 * indicator (Q p.1) := by
        by_cases hP : P p.1 <;> by_cases hQ : Q p.1 <;> simp [indicator, hP, hQ, hnn p List.mem_cons_self]
      have hr := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
      calc
        _ ≤ (p.2 * indicator (P p.1) + p.2 * indicator (Q p.1)) +
            ((rest.map fun p => p.2 * indicator (P p.1)).sum +
             (rest.map fun p => p.2 * indicator (Q p.1)).sum) := add_le_add hp hr
        _ = _ := add_add_add_comm _ _ _ _
  exact hsum L.weights (fun p hp => L.nonnegative p hp)

private theorem expectation_le_const_support {T : Type} (L : Law T) (f : T → ℚ) (B : ℚ)
    (h : ∀ x ∈ L.weights.map Prod.fst, f x ≤ B) : expectation L f ≤ B := by
  have hsum : ∀ l : List (T × ℚ),
      (∀ p ∈ l, 0 ≤ p.2) → (∀ p ∈ l, f p.1 ≤ B) →
      (l.map fun p => p.2 * f p.1).sum ≤ (l.map Prod.snd).sum * B := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons p rest ih =>
      intro hnn hf
      simp only [List.map_cons, List.sum_cons]
      have hp : p.2 * f p.1 ≤ p.2 * B :=
        mul_le_mul_of_nonneg_left (hf p List.mem_cons_self) (hnn p List.mem_cons_self)
      have hr := ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
        (fun q hq => hf q (List.mem_cons_of_mem _ hq))
      linarith
  unfold expectation listExpect
  have h1 := hsum L.weights (fun p hp => L.nonnegative p hp)
    (fun p hp => h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))
  rw [L.normalized, one_mul] at h1
  exact h1

private theorem tableLawExp_mono_local {T : Type} (law : Law T) (f g : T → ℚ)
    (h : ∀ x ∈ law.weights.map Prod.fst, f x ≤ g x) :
    tableLawExp law f ≤ tableLawExp law g := by
  have hsum : ∀ ws : List (T × ℚ), (∀ p ∈ ws, 0 ≤ p.2) → (∀ p ∈ ws, f p.1 ≤ g p.1) →
      (ws.map fun p => p.2 * f p.1).sum ≤ (ws.map fun p => p.2 * g p.1).sum := by
    intro ws
    induction ws with
    | nil => intro _ _; exact le_rfl
    | cons p rest ih =>
      intro hnn hfg
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hfg p List.mem_cons_self) (hnn p List.mem_cons_self))
        (ih (fun q hq => hnn q (List.mem_cons_of_mem _ hq))
            (fun q hq => hfg q (List.mem_cons_of_mem _ hq)))
  exact hsum law.weights (fun p hp => law.nonnegative p hp)
    (fun p hp => h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩))

private theorem tableLawExp_le_const_local {T : Type} (law : Law T) (f : T → ℚ) (C : ℚ)
    (h : ∀ x ∈ law.weights.map Prod.fst, f x ≤ C) :
    tableLawExp law f ≤ C :=
  expectation_le_const_support law f C h

private theorem tableLawExp_add_local {T : Type} (law : Law T) (f g : T → ℚ) :
    tableLawExp law (fun x => f x + g x) = tableLawExp law f + tableLawExp law g := by
  have hsum : ∀ ws : List (T × ℚ),
      (ws.map fun p => p.2 * (f p.1 + g p.1)).sum =
      (ws.map fun p => p.2 * f p.1).sum + (ws.map fun p => p.2 * g p.1).sum := by
    intro ws
    induction ws with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  exact hsum law.weights

private theorem mean_expectation_comm {α β : Type} [Fintype α] (L : Law β) (f : α → β → ℚ) :
    mean (fun a => expectation L (fun b => f a b)) =
      expectation L (fun b => mean (fun a => f a b)) := by
  have hlist : ∀ ws : List (β × ℚ),
      mean (fun a => (ws.map fun p => p.2 * f a p.1).sum) =
      (ws.map fun p => p.2 * mean (fun a => f a p.1)).sum := by
    intro ws
    induction ws with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      unfold mean; simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, mean_add_local, ih]
      congr 1
      unfold mean
      rw [← Finset.mul_sum, mul_div_assoc]
  exact hlist L.weights

private lemma drawWithUploadKeys_oracle
    {F E_f : Type} [Field F] [Field E_f] [Fintype F] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → V1Close.PublicProtocol pivot F E_f)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (H : Bytes → State) (K : Fin n → Fin 8 → State) (rc : Fin n → PC50) :
    (drawWithUploadKeys P D n rest H K rc).oracle = H := by
  unfold drawWithUploadKeys; rfl

/-- Exact marginal equivalence: pushing `uploadSeedLaw` along the `Draw` coordinate yields
`uploadLawInd` identically on every predicate `P`. -/
theorem uploadSeedLaw_draw_mass
    {F E_f : Type} [Field F] [Field E_f] [Fintype F] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → V1Close.PublicProtocol pivot F E_f)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (base program : Fin n → State)
    (E : Draw Unit Bytes State (MultiRpl.Seed P) → Prop) :
    (uploadSeedLaw P D n rest base program).mass (fun x => E x.2.2) =
      (uploadLawInd P D n rest base program).mass E := by
  rw [law_mass_eq_expectation, law_mass_eq_expectation]
  unfold uploadSeedLaw uploadLawInd uploadRealLaw
  rw [expectation_push, expectation_bind, expectation_bind]
  congr 1
  funext seeds
  rw [expectation_bind, expectation_bind]
  congr 1
  funext H
  rw [expectation_push, expectation_push]

/-- Exact equality between `uploadSeedLaw` mass of a `(H, K, rc)` event and `uploadRealLaw` mass. -/
theorem uploadSeedLaw_real_mass
    {F E_f : Type} [Field F] [Field E_f] [Fintype F] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → V1Close.PublicProtocol pivot F E_f)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (base program : Fin n → State)
    (E : (Bytes → State) → (Fin n → Fin 8 → State) → (Fin n → PC50) → Prop) :
    (uploadSeedLaw P D n rest base program).mass
        (fun x => E x.2.2.oracle (uploadKeys x.2.2.oracle base program x.1) x.2.1) =
      (uploadRealLaw D rest.outside base program
        (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) n)).mass
        (fun y => E y.1 y.2.1 y.2.2) := by
  rw [law_mass_eq_expectation, law_mass_eq_expectation]
  unfold uploadSeedLaw uploadRealLaw
  rw [expectation_bind, expectation_bind]
  congr 1
  funext seeds
  rw [expectation_bind, expectation_bind]
  congr 1
  funext H
  rw [expectation_push, expectation_push]
  congr 1
  funext rc
  rw [drawWithUploadKeys_oracle]

/-- **Zero-error F1 transfer allowing F1's driver to depend on `(seeds, rc)`**:
for any F1 event `Ev seeds rc H coins`, if for every `seeds` and every `rc` in the support of
`tapeLaw wallet n`, `S seeds rc ⊆ D ∪ cwsSet base program seeds` and
`∀ g, campaignMass (S seeds rc) g (Ev seeds rc) ≤ B`, then the `uploadSeedLaw` average is `≤ B`
with ZERO extra error term. -/
theorem uploadSeedLaw_campaignMass_param_le
    {F E_f : Type} [Field F] [Field E_f] [Fintype F] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → V1Close.PublicProtocol pivot F E_f)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (base program : Fin n → State)
    (S : (Fin n → Fin 8 → Seed32) → (Fin n → PC50) → Finset Bytes)
    (Ev : (Fin n → Fin 8 → Seed32) → (Fin n → PC50) →
      (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (B : ℚ)
    (hSub : ∀ seeds, ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) n).weights.map Prod.fst,
      S seeds rc ⊆ D ∪ cwsSet base program seeds)
    (hBound : ∀ seeds, ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) n).weights.map Prod.fst,
      ∀ g : Bytes → State, campaignMass (S seeds rc) g (Ev seeds rc) ≤ B) :
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      (uploadSeedLaw P D n rest base program).mass
        (fun x => Ev x.1 x.2.1 x.2.2.oracle coins)) ≤ B := by
  let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
  have hStep : ∀ coins : GSConcreteByteDecoderBank.RawCoins,
      (uploadSeedLaw P D n rest base program).mass (fun x => Ev x.1 x.2.1 x.2.2.oracle coins) =
      mean (fun seeds : Fin n → Fin 8 → Seed32 =>
        expectation (tapeLaw wallet n) (fun rc =>
          mean (fun table : ↥(D ∪ cwsSet base program seeds) → State =>
            indicator (Ev seeds rc (extendTable (D ∪ cwsSet base program seeds) rest.outside table) coins)))) := by
    intro coins
    rw [law_mass_eq_expectation]
    unfold uploadSeedLaw
    rw [expectation_bind, expectation_uniform, average_eq_mean]
    refine congrArg mean (funext fun seeds => ?_)
    rw [expectation_bind]
    unfold uploadOracleLaw
    rw [expectation_push, expectation_uniform, average_eq_mean]
    have hInner : (fun table : ↥(D ∪ cwsSet base program seeds) → State =>
        expectation (push (tapeLaw wallet n) fun rc =>
          (seeds, rc, drawWithUploadKeys P D n rest
            (extendTable (D ∪ cwsSet base program seeds) rest.outside table)
            (uploadKeys (extendTable (D ∪ cwsSet base program seeds) rest.outside table) base program seeds) rc))
          (fun x => indicator (Ev x.1 x.2.1 x.2.2.oracle coins))) =
        (fun table => expectation (tapeLaw wallet n) fun rc =>
          indicator (Ev seeds rc (extendTable (D ∪ cwsSet base program seeds) rest.outside table) coins)) := by
      funext table
      rw [expectation_push]
      congr 1
      funext rc
      rw [drawWithUploadKeys_oracle]
    rw [hInner, mean_expectation_comm]
  simp_rw [hStep]
  rw [mean_comm_local]
  apply mean_le_const
  intro seeds
  rw [mean_expectation_comm]
  apply expectation_le_const_support
  intro rc hrc
  rw [mean_comm_local]
  exact uniform_superset_campaignMass_le (S seeds rc) (D ∪ cwsSet base program seeds)
    (hSub seeds rc hrc) rest.outside (Ev seeds rc) B (hBound seeds rc hrc) _

/-- Monotonicity of `unifiedSeedMass`. -/
theorem unifiedSeedMass_mono {I : Type} {Seed : I → Type} {n : Nat}
    (Phi : Law I)
    (lawSeed : ∀ i : I, Law (UploadSeedSample n (Seed i)))
    (P Q : ∀ i : I, UploadSeedSample n (Seed i) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (h : ∀ i ∈ Phi.weights.map Prod.fst, ∀ x coins, P i x coins → Q i x coins) :
    unifiedSeedMass n Phi lawSeed P ≤ unifiedSeedMass n Phi lawSeed Q := by
  unfold unifiedSeedMass
  refine tableLawExp_mono_local Phi _ _ (fun i hi => ?_)
  exact mean_mono_local fun c => law_mass_mono_local (lawSeed i) _ _ (fun x hx => h i hi x c hx)

/-- Union bound on `unifiedSeedMass`. -/
theorem unifiedSeedMass_union_le {I : Type} {Seed : I → Type} {n : Nat}
    (Phi : Law I)
    (lawSeed : ∀ i : I, Law (UploadSeedSample n (Seed i)))
    (P Q : ∀ i : I, UploadSeedSample n (Seed i) → GSConcreteByteDecoderBank.RawCoins → Prop) :
    unifiedSeedMass n Phi lawSeed (fun i x c => P i x c ∨ Q i x c) ≤
      unifiedSeedMass n Phi lawSeed P + unifiedSeedMass n Phi lawSeed Q := by
  unfold unifiedSeedMass
  rw [← tableLawExp_add_local]
  refine tableLawExp_mono_local Phi _ _ (fun i _ => ?_)
  rw [← mean_add_local]
  exact mean_mono_local fun c => law_mass_or_le_local (lawSeed i) _ _

/-- Exact F2 marginal identity on `unifiedSeedMass`: any F2 event `E i d` has `unifiedSeedMass`
equal to `tableLawExp Phi (fun i => (uploadLawInd ...).mass (E i))`. -/
theorem unifiedSeedMass_f2_eq {I : Type}
    (Phi : Law I)
    (sched : I → List ManySpend.Multi.CompiledPayment)
    (dom : Finset Bytes) (nCalls : Nat)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (Multi.compiledRows (sched i))))
    (base program : I → Fin nCalls → State)
    (E : ∀ i : I, Draw Unit Bytes State (MultiTable.Seed (Multi.compiledRows (sched i))) → Prop) :
    unifiedSeedMass nCalls Phi
      (fun i => uploadSeedLaw (MultiTable.protocols (Multi.compiledRows (sched i)))
        dom nCalls (rest i) (base i) (program i))
      (fun i x _ => E i x.2.2) =
    tableLawExp Phi (fun i =>
      (uploadLawInd (MultiTable.protocols (Multi.compiledRows (sched i)))
        dom nCalls (rest i) (base i) (program i)).mass (E i)) := by
  unfold unifiedSeedMass
  congr 1
  funext i
  rw [mean_const_local]
  exact uploadSeedLaw_draw_mass _ dom nCalls (rest i) (base i) (program i) (E i)

/-- Lifting a `(seeds, rc)`-parametric F1 `campaignMass` bound onto `unifiedSeedMass`. -/
theorem unifiedSeedMass_f1_param_le {I : Type}
    (Phi : Law I)
    (sched : I → List ManySpend.Multi.CompiledPayment)
    (dom : Finset Bytes) (nCalls : Nat)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (Multi.compiledRows (sched i))))
    (base program : I → Fin nCalls → State)
    (S : I → (Fin nCalls → Fin 8 → Seed32) → (Fin nCalls → PC50) → Finset Bytes)
    (Ev : I → (Fin nCalls → Fin 8 → Seed32) → (Fin nCalls → PC50) →
      (Bytes → State) → GSConcreteByteDecoderBank.RawCoins → Prop)
    (B : ℚ)
    (hSub : ∀ i ∈ Phi.weights.map Prod.fst, ∀ seeds,
      ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) nCalls).weights.map Prod.fst,
      S i seeds rc ⊆ dom ∪ cwsSet (base i) (program i) seeds)
    (hBound : ∀ i ∈ Phi.weights.map Prod.fst, ∀ seeds,
      ∀ rc ∈ (tapeLaw (PublicCampaign.walletLaw walletMu walletNu wallet_product) nCalls).weights.map Prod.fst,
      ∀ g : Bytes → State, campaignMass (S i seeds rc) g (Ev i seeds rc) ≤ B) :
    unifiedSeedMass nCalls Phi
      (fun i => uploadSeedLaw (MultiTable.protocols (Multi.compiledRows (sched i)))
        dom nCalls (rest i) (base i) (program i))
      (fun i x coins => Ev i x.1 x.2.1 x.2.2.oracle coins) ≤ B := by
  unfold unifiedSeedMass
  exact tableLawExp_le_const_local Phi _ B (fun i hi =>
    uploadSeedLaw_campaignMass_param_le (MultiTable.protocols (Multi.compiledRows (sched i)))
      dom nCalls (rest i) (base i) (program i) (S i) (Ev i) B (hSub i hi) (hBound i hi))

/-- Probability bound on `¬ (KeysFresh B K ∧ AllBatchNonZeroTape0 K rc)` under `uploadSeedLaw`. -/
theorem uploadSeedLaw_not_fresh_nz_le
    {F E_f : Type} [Field F] [Field E_f] [Fintype F] [Fintype E_f]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → V1Close.PublicProtocol pivot F E_f)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (base program : Fin n → State) (B : Finset State) :
    (uploadSeedLaw P D n rest base program).mass
      (fun x => ¬ (KeysFresh B (uploadKeys x.2.2.oracle base program x.1) ∧
        AllBatchNonZeroTape0 (uploadKeys x.2.2.oracle base program x.1) x.2.1)) ≤
    freshNzFailBound n B.card := by
  let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
  let badEv : (Bytes → State) → (Fin n → Fin 8 → State) → (Fin n → PC50) → Prop :=
    fun _ K rc => ¬ (KeysFresh B K ∧ AllBatchNonZeroTape0 K rc)
  rw [uploadSeedLaw_real_mass P D n rest base program badEv]
  let Fb : (Bytes → State) → (Fin n → Fin 8 → State) → (Fin n → PC50) → Bool :=
    fun H K rc => decide (badEv H K rc)
  have hhop := rom_upload_keys_game_hop_total D rest.outside base program (tapeLaw wallet n)
    Fb Fb (fun _ _ _ => []) 0 (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ => le_refl 0) (fun b => b = true)
  have hEqR : (uploadRealLaw D rest.outside base program (tapeLaw wallet n)).mass
      (fun x => Fb x.1 x.2.1 x.2.2 = true) =
      (uploadRealLaw D rest.outside base program (tapeLaw wallet n)).mass
      (fun x => badEv x.1 x.2.1 x.2.2) :=
    congrArg _ (funext fun _ => propext decide_eq_true_iff)
  have hEqI : (uploadIdealLaw D rest.outside (tapeLaw wallet n)).mass
      (fun x => Fb x.1 x.2.1 x.2.2 = true) =
      (uploadIdealLaw D rest.outside (tapeLaw wallet n)).mass
      (fun x => badEv x.1 x.2.1 x.2.2) :=
    congrArg _ (funext fun _ => propext decide_eq_true_iff)
  rw [hEqR, hEqI] at hhop
  have hHopDiff :
      (uploadRealLaw D rest.outside base program (tapeLaw wallet n)).mass (fun x => badEv x.1 x.2.1 x.2.2) -
      (uploadIdealLaw D rest.outside (tapeLaw wallet n)).mass (fun x => badEv x.1 x.2.1 x.2.2) ≤
      (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 + (28 * (n : ℚ)) / (2 : ℚ) ^ 256 := by
    have h1 := (le_max_left _ _).trans hhop
    simpa only [Nat.cast_zero, zero_mul, zero_div, zero_add] using h1
  have hIdealSplit :
      (uploadIdealLaw (n := n) D rest.outside (tapeLaw wallet n)).mass (fun x => badEv x.1 x.2.1 x.2.2) ≤
      (uploadIdealLaw (n := n) D rest.outside (tapeLaw wallet n)).mass (fun x => ¬ KeysFresh B x.2.1) +
      (uploadIdealLaw (n := n) D rest.outside (tapeLaw wallet n)).mass (fun x => ¬ AllBatchNonZeroTape0 x.2.1 x.2.2) := by
    have hImp : ∀ x : (Bytes → State) × (Fin n → Fin 8 → State) × (Fin n → PC50),
        badEv x.1 x.2.1 x.2.2 → (¬ KeysFresh B x.2.1 ∨ ¬ AllBatchNonZeroTape0 x.2.1 x.2.2) := by
      intro x hx
      by_cases h1 : KeysFresh B x.2.1
      · right; intro h2; exact hx ⟨h1, h2⟩
      · left; exact h1
    exact (law_mass_mono_local _ _ _ hImp).trans (law_mass_or_le_local _ _ _)
  have hF := not_keysFresh_uploadIdealLaw_le (n := n) D rest.outside (tapeLaw wallet n) B
  have hN := not_allBatchNonZeroTape0_uploadIdealLaw_le (n := n) D rest.outside
  unfold freshNzFailBound
  linarith

/-- Unified probability bound on `¬ (KeysFresh B K ∧ AllBatchNonZeroTape0 K rc)`. -/
theorem unifiedSeedMass_not_fresh_nz_le {I : Type}
    (Phi : Law I)
    (sched : I → List ManySpend.Multi.CompiledPayment)
    (dom : Finset Bytes) (nCalls : Nat)
    (rest : ∀ i : I, MultiCampaign.Rest (MultiTable.protocols (Multi.compiledRows (sched i))))
    (base program : I → Fin nCalls → State) (B : Finset State) :
    unifiedSeedMass nCalls Phi
      (fun i => uploadSeedLaw (MultiTable.protocols (Multi.compiledRows (sched i)))
        dom nCalls (rest i) (base i) (program i))
      (fun i x _ => ¬ (KeysFresh B (uploadKeys x.2.2.oracle (base i) (program i) x.1) ∧
        AllBatchNonZeroTape0 (uploadKeys x.2.2.oracle (base i) (program i) x.1) x.2.1)) ≤
    freshNzFailBound nCalls B.card := by
  unfold unifiedSeedMass
  exact tableLawExp_le_const_local Phi _ _ (fun i _ => by
    rw [mean_const_local]
    exact uploadSeedLaw_not_fresh_nz_le _ dom nCalls (rest i) (base i) (program i) B)

#print axioms uploadSeedLaw_draw_mass
#print axioms uploadSeedLaw_real_mass
#print axioms uploadSeedLaw_campaignMass_param_le
#print axioms unifiedSeedMass_mono
#print axioms unifiedSeedMass_union_le
#print axioms unifiedSeedMass_f2_eq
#print axioms unifiedSeedMass_f1_param_le
#print axioms uploadSeedLaw_not_fresh_nz_le
#print axioms unifiedSeedMass_not_fresh_nz_le

end AspisE2E.TheoremB4
