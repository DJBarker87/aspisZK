import R2LPAllDiverge
import MultiLaw
import CampaignBound

/-!
# FixStoreLaw — Permutation Invariance, Campaign Freshness Bound, and Dead-Call Compaction

Lightweight module (no `ProverAspis`, no `R2LRepairJoinTarget`):
1. `expectation_tapeLaw_perm` & `multiCampaign_law_mass_perm`: permuting the `n` i.i.d. call
   seeds by any `π : Equiv.Perm (Fin n)` preserves `MultiCampaign.law`.
2. `CampaignFresh` & `multiCampaign_not_campaignFresh_le`: under
   `KeysProduct55 (Equiv.refl PC50) nonceKey63 mu 190 nu`, the probability that any of the
   `8n` drawn mask nonces hits `B` or collides with another drawn mask nonce is at most
   `((8 * n * B.card + 56 * n * n : Nat) : ℚ) / 2 ^ 190`.
3. `liveCount`, `deadCount`, `livePerm`, `skipDeadCalls`, `skipDeadCalls_true`,
   `skipDeadCalls_cbounded`, `reinsertDeadCalls`, `reinsertDeadCalls_true_pexecution`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.FixStore

open scoped BigOperators
open Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.T1AssemblyPivot (indicator)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open HonestCall HonestCall.Rev2 V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicProvider

/-! ## 1. Finite-Law Helpers & `tapeLaw` Permutation Invariance -/

theorem expectation_le_const {T : Type} (L : HonestCall.Law T) (f : T → ℚ) (B : ℚ)
    (hf : ∀ x, f x ≤ B) : expectation L f ≤ B := by
  have h1 : expectation L f ≤ expectation L (fun _ => B) := by
    unfold expectation listExpect
    have hcore : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
        (xs.map fun z => z.2 * f z.1).sum ≤ (xs.map fun z => z.2 * B).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons z xs ih =>
        intro hnn
        have hz := hnn z List.mem_cons_self
        have hxs := ih (fun w hw => hnn w (List.mem_cons_of_mem z hw))
        simp only [List.map_cons, List.sum_cons]
        have hmul : z.2 * f z.1 ≤ z.2 * B := mul_le_mul_of_nonneg_left (hf z.1) hz
        linarith
    exact hcore L.weights L.nonnegative
  simpa [expectation_const] using h1

private theorem list_sum_map_mul_left {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_comm {α β : Type} (xs : List α) (ys : List β) (g : α → β → ℚ) :
    (xs.map fun a => (ys.map fun b => g a b).sum).sum =
    (ys.map fun b => (xs.map fun a => g a b).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => simp only [List.map_nil, List.sum_nil]
    | cons b ys ihy => rw [List.map_cons, List.sum_cons, ← ihy, zero_add]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp only [List.map_nil, List.sum_nil, add_zero]
    | cons b ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      linarith

theorem expectation_comm {A B : Type} (L1 : HonestCall.Law A) (L2 : HonestCall.Law B)
    (g : A → B → ℚ) :
    expectation L1 (fun a => expectation L2 (fun b => g a b)) =
    expectation L2 (fun b => expectation L1 (fun a => g a b)) := by
  unfold expectation listExpect
  have h1 : ∀ a : A × ℚ, a.2 * (L2.weights.map fun b : B × ℚ => b.2 * g a.1 b.1).sum =
      (L2.weights.map fun b : B × ℚ => a.2 * (b.2 * g a.1 b.1)).sum :=
    fun a => (list_sum_map_mul_left a.2 L2.weights (fun b => b.2 * g a.1 b.1)).symm
  have h2 : ∀ b : B × ℚ, b.2 * (L1.weights.map fun a : A × ℚ => a.2 * g a.1 b.1).sum =
      (L1.weights.map fun a : A × ℚ => b.2 * (a.2 * g a.1 b.1)).sum :=
    fun b => (list_sum_map_mul_left b.2 L1.weights (fun a => a.2 * g a.1 b.1)).symm
  simp_rw [h1, h2]
  rw [list_sum_comm L1.weights L2.weights (fun a b => a.2 * (b.2 * g a.1 b.1))]
  congr 1
  apply List.map_congr_left
  intro b _
  congr 1
  apply List.map_congr_left
  intro a _
  ring

private theorem fin_cons_swap_zero_one {S : Type} {m : Nat} (x y : S) (tail : Fin m → S) :
    Fin.cons y (Fin.cons x tail) =
      (Fin.cons x (Fin.cons y tail)) ∘ _root_.Equiv.swap (0 : Fin (m + 2)) 1 := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp [Function.comp]
  · simp [Function.comp]
  · have hne0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
    have hne1 : k.succ.succ ≠ (1 : Fin (m + 2)) := by
      intro h
      have := congrArg Fin.val h
      simp at this
    simp [Function.comp, _root_.Equiv.swap_apply_of_ne_of_ne hne0 hne1]

private theorem fin_cons_swap_succ {S : Type} {m : Nat} (head : S) (tail : Fin m → S)
    (i j : Fin m) :
    Fin.cons head (tail ∘ _root_.Equiv.swap i j) =
      (Fin.cons head tail) ∘ _root_.Equiv.swap i.succ j.succ := by
  funext k
  refine Fin.cases ?_ (fun r => ?_) k
  · have h0i : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have h0j : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp [Function.comp, _root_.Equiv.swap_apply_of_ne_of_ne h0i h0j]
  · simp only [Function.comp, Fin.cons_succ]
    by_cases hri : r = i
    · subst hri; simp
    · by_cases hrj : r = j
      · subst hrj; simp
      · have h1 : r.succ ≠ i.succ := fun h => hri (Fin.succ_injective _ h)
        have h2 : r.succ ≠ j.succ := fun h => hrj (Fin.succ_injective _ h)
        simp [_root_.Equiv.swap_apply_of_ne_of_ne hri hrj,
          _root_.Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem expectation_tapeLaw_swap_adj {S : Type} (draw : HonestCall.Law S) :
    ∀ (n k : Nat) (hk : k + 1 < n) (f : (Fin n → S) → ℚ),
      expectation (tapeLaw draw n)
        (fun s => f (s ∘ _root_.Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) =
      expectation (tapeLaw draw n) f := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk f
    cases n with
    | zero => omega
    | succ m =>
      cases k with
      | zero =>
        simp only [tapeLaw, expectation_bind, expectation_push]
        rw [expectation_comm draw draw]
        congr 1
        funext x
        congr 1
        funext y
        congr 1
        funext tail
        have h01 : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
        have h11 : (⟨1, hk⟩ : Fin (m + 2)) = 1 := rfl
        rw [h01, h11, ← fin_cons_swap_zero_one y x tail]
      | succ k' =>
        have hstep : tapeLaw draw (m + 2) =
            bind draw (fun head => push (tapeLaw draw (m + 1)) (fun tail => Fin.cons head tail)) := rfl
        rw [hstep, expectation_bind, expectation_bind]
        congr 1
        funext head
        rw [expectation_push, expectation_push]
        have hk' : k' + 1 < m + 1 := by omega
        have heq := ih k' hk' (fun tail => f (Fin.cons head tail))
        have harg : (fun tail : Fin (m + 1) → S =>
            f (Fin.cons head tail ∘ _root_.Equiv.swap ⟨k' + 1, by omega⟩ ⟨k' + 2, hk⟩)) =
            (fun tail : Fin (m + 1) → S =>
              f (Fin.cons head (tail ∘ _root_.Equiv.swap ⟨k', by omega⟩ ⟨k' + 1, hk'⟩))) := by
          funext tail
          have hs1 : (⟨k' + 1, by omega⟩ : Fin (m + 2)) = (⟨k', by omega⟩ : Fin (m + 1)).succ := rfl
          have hs2 : (⟨k' + 2, hk⟩ : Fin (m + 2)) = (⟨k' + 1, hk'⟩ : Fin (m + 1)).succ := rfl
          rw [hs1, hs2, ← fin_cons_swap_succ head tail]
        rw [harg]
        exact heq

private theorem expectation_tapeLaw_swap_lt {S : Type} (draw : HonestCall.Law S)
    (n : Nat) :
    ∀ (d i : Nat) (hi : i + d + 1 < n) (f : (Fin n → S) → ℚ),
      expectation (tapeLaw draw n)
        (fun s => f (s ∘ _root_.Equiv.swap ⟨i, by omega⟩ ⟨i + d + 1, hi⟩)) =
      expectation (tapeLaw draw n) f := by
  intro d
  induction d with
  | zero =>
    intro i hi f
    exact expectation_tapeLaw_swap_adj draw n i hi f
  | succ d ih =>
    intro i hi f
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, by omega⟩
    let c : Fin n := ⟨i + (d + 1) + 1, hi⟩
    have hne_ab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have hne_ac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
    have hne_bc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
    have hdecomp : _root_.Equiv.swap a c =
        (_root_.Equiv.swap a b) * (_root_.Equiv.swap b c) * (_root_.Equiv.swap a b) := by
      ext x
      simp only [_root_.Equiv.Perm.mul_apply]
      by_cases hxa : x = a
      · subst hxa
        simp [_root_.Equiv.swap_apply_of_ne_of_ne hne_ac.symm hne_bc.symm]
      · by_cases hxb : x = b
        · subst hxb
          simp [_root_.Equiv.swap_apply_of_ne_of_ne hne_ab.symm hne_bc,
            _root_.Equiv.swap_apply_of_ne_of_ne hne_ab hne_ac]
        · by_cases hxc : x = c
          · subst hxc
            simp [_root_.Equiv.swap_apply_of_ne_of_ne hne_ac.symm hne_bc.symm]
          · simp [_root_.Equiv.swap_apply_of_ne_of_ne hxa hxb,
              _root_.Equiv.swap_apply_of_ne_of_ne hxb hxc,
              _root_.Equiv.swap_apply_of_ne_of_ne hxa hxc]
    have hcomp : ∀ s : Fin n → S,
        s ∘ _root_.Equiv.swap a c =
        (((s ∘ _root_.Equiv.swap a b) ∘ _root_.Equiv.swap b c) ∘ _root_.Equiv.swap a b) := by
      intro s; funext x; change s (_root_.Equiv.swap a c x) = _; rw [hdecomp]; rfl
    change expectation (tapeLaw draw n) (fun s => f (s ∘ _root_.Equiv.swap a c)) = _
    simp_rw [hcomp]
    have h1 := expectation_tapeLaw_swap_adj draw n i (by omega)
      (fun s => f ((s ∘ _root_.Equiv.swap b c) ∘ _root_.Equiv.swap a b))
    have h2 := ih (i + 1) (by omega)
      (fun s => f (s ∘ _root_.Equiv.swap a b))
    have h3 := expectation_tapeLaw_swap_adj draw n i (by omega) f
    have hb_eq : (⟨i + 1, by omega⟩ : Fin n) = b := rfl
    have hc_eq : (⟨i + 1 + d + 1, by omega⟩ : Fin n) = c := by apply Fin.ext; dsimp [c]; omega
    rw [hb_eq, hc_eq] at h2
    exact h1.trans (h2.trans h3)

private theorem expectation_tapeLaw_swap {S : Type} (draw : HonestCall.Law S)
    (n : Nat) (i j : Fin n) (f : (Fin n → S) → ℚ) :
    expectation (tapeLaw draw n) (fun s => f (s ∘ _root_.Equiv.swap i j)) =
    expectation (tapeLaw draw n) f := by
  by_cases hij : i = j
  · subst hij; simp
  · rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · have h := expectation_tapeLaw_swap_lt draw n (j.val - i.val - 1) i.val (by omega) f
      have hi : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
      have hj : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin n) = j := by
        apply Fin.ext; dsimp; omega
      rwa [hi, hj] at h
    · rw [_root_.Equiv.swap_comm]
      have h := expectation_tapeLaw_swap_lt draw n (i.val - j.val - 1) j.val (by omega) f
      have hj : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
      have hi : (⟨j.val + (i.val - j.val - 1) + 1, by omega⟩ : Fin n) = i := by
        apply Fin.ext; dsimp; omega
      rwa [hj, hi] at h

theorem expectation_tapeLaw_perm {S : Type} (draw : HonestCall.Law S) (n : Nat)
    (π : _root_.Equiv.Perm (Fin n)) (f : (Fin n → S) → ℚ) :
    expectation (tapeLaw draw n) (fun s => f (s ∘ π)) = expectation (tapeLaw draw n) f := by
  induction π using _root_.Equiv.Perm.swap_induction_on generalizing f with
  | one => simp
  | swap_mul σ x y hxy ih =>
    have hcomp : ∀ s : Fin n → S, s ∘ (_root_.Equiv.swap x y * σ) = (s ∘ _root_.Equiv.swap x y) ∘ σ :=
      fun _ => rfl
    simp_rw [hcomp]
    rw [expectation_tapeLaw_swap draw n x y (fun s => f (s ∘ σ))]
    exact ih f

/-- Permute the first `n` call seeds of a draw `d` by `π : Equiv.Perm (Fin n)` (preserving
`family`, `oracle`, `ownCoins`, and all indices `i ≥ n`). -/
def permDraw {Secrets Q A Seed : Type} (n : Nat) (π : _root_.Equiv.Perm (Fin n))
    (d : Draw Secrets Q A Seed) : Draw Secrets Q A Seed where
  family := d.family
  oracle := d.oracle
  samplerCoins := fun i => if hi : i < n then d.samplerCoins (π ⟨i, hi⟩).val else d.samplerCoins i
  codeCoins := fun i => if hi : i < n then d.codeCoins (π ⟨i, hi⟩).val else d.codeCoins i
  simSamplerCoins := fun i => if hi : i < n then d.simSamplerCoins (π ⟨i, hi⟩).val else d.simSamplerCoins i
  simCodeCoins := fun i => if hi : i < n then d.simCodeCoins (π ⟨i, hi⟩).val else d.simCodeCoins i
  ownCoins := d.ownCoins

theorem permDraw_drawOf {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P) (table : ↥D → State)
    (seeds : Fin n → MultiCampaign.Seed P) (π : _root_.Equiv.Perm (Fin n)) :
    permDraw n π (MultiCampaign.drawOf P D n rest table seeds) =
      MultiCampaign.drawOf P D n rest table (seeds ∘ π) := by
  have hseed : (fun i => if hi : i < n then
        MultiCampaign.seedAt P rest.tailSeed seeds (π ⟨i, hi⟩).val
      else MultiCampaign.seedAt P rest.tailSeed seeds i) =
      MultiCampaign.seedAt P rest.tailSeed (seeds ∘ π) := by
    funext i
    by_cases hi : i < n
    · simp only [hi, ↓reduceDIte, MultiCampaign.seedAt, (π ⟨i, hi⟩).isLt, Function.comp]
    · simp only [hi, ↓reduceDIte, MultiCampaign.seedAt]
  unfold permDraw MultiCampaign.drawOf
  dsimp only
  rw [hseed]

theorem multiCampaign_law_mass_perm {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P) (wallet : HonestCall.Law PC50)
    (π : _root_.Equiv.Perm (Fin n))
    (E : Draw Unit Bytes State (MultiCampaign.Seed P) → Prop) :
    (MultiCampaign.law P D n rest wallet).mass (fun d => E (permDraw n π d)) =
    (MultiCampaign.law P D n rest wallet).mass E := by
  rw [MultiCampaign.law, mass_expectation, mass_expectation, expectation_bind, expectation_bind]
  congr 1
  funext table
  rw [expectation_push, expectation_push]
  simp_rw [permDraw_drawOf]
  exact expectation_tapeLaw_perm (Multi.tableSeedLaw P wallet) n π
    (fun s => indicator (E (MultiCampaign.drawOf P D n rest table s)))

/-! ## 2. Campaign-Wide Fresh-Nonce Collision Bound under `KeysProduct55 ... 190` -/

/-- Campaign-wide freshness event for `n` calls against an initial seen-nonce set `B : Finset State`:
all `8n` drawn mask nonces across `(i : Fin n, k : Fin 8)` are disjoint from `B` and pairwise distinct. -/
def CampaignFresh {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} {P : Fin m → PublicProtocol pivot F E}
    (B : Finset State) (n : Nat) (d : Draw Unit Bytes State (MultiCampaign.Seed P)) : Prop :=
  (∀ (i : Fin n) (k : Fin 8), (publicCoins (d.samplerCoins i.val).realCoins k.val).1 ∉ B) ∧
  (∀ (i1 i2 : Fin n) (k1 k2 : Fin 8), (i1, k1) ≠ (i2, k2) →
    (publicCoins (d.samplerCoins i1.val).realCoins k1.val).1 ≠
    (publicCoins (d.samplerCoins i2.val).realCoins k2.val).1)

private theorem publicCoins_fst_eq (pc : PC50) (k : Fin 8) :
    (publicCoins pc k.val).1 = pc (k, .nonce) := by
  simp [publicCoins, coinsOf50, Nat.mod_eq_of_lt k.isLt]

private theorem walletLaw_expectation_eq_sum {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) (f : PC50 → ℚ) :
    expectation (PublicCampaign.walletLaw mu nu keys) f = ∑ pc : PC50, mu pc * f pc := by
  unfold PublicCampaign.walletLaw ofWeights expectation listExpect
  simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]

theorem walletLaw_key_atom_le {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (k : Fin 8) (t : State) :
    (PublicCampaign.walletLaw mu nu keys).mass (fun pc => pc (k, .nonce) = t) ≤
      1 / (2 ^ 190 : ℚ) := by
  rw [mass_expectation, walletLaw_expectation_eq_sum]
  have hmass : (∑ pc : PC50, mu pc * indicator (pc (k, .nonce) = t)) =
      PTOP.PrivacyGame.mass mu (fun pc => (_root_.Equiv.refl PC50) pc (k, .nonce) = t) := by
    unfold PTOP.PrivacyGame.mass indicator
    refine Finset.sum_congr rfl fun pc _ => ?_
    by_cases h : pc (k, .nonce) = t <;> simp [h]
  rw [hmass, keysProduct_marginal55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu keys (k, .nonce) t]
  exact keys.keyBound (k, .nonce) rfl t

theorem walletLaw_two_keys_eq_le {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (k1 k2 : Fin 8) (hne : k1 ≠ k2) :
    (PublicCampaign.walletLaw mu nu keys).mass (fun pc => pc (k1, .nonce) = pc (k2, .nonce)) ≤
      1 / (2 ^ 190 : ℚ) := by
  rw [mass_expectation, walletLaw_expectation_eq_sum]
  have hrewrite : (∑ pc : PC50, mu pc * indicator (pc (k1, .nonce) = pc (k2, .nonce))) =
      ∑ t : State, ∑ pc : PC50,
        (if pc (k1, .nonce) = t ∧ pc (k2, .nonce) = t then mu pc else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pc _ => ?_
    unfold indicator
    by_cases h : pc (k1, .nonce) = pc (k2, .nonce)
    · simp only [h, ↓reduceIte, mul_one]
      have huniq : (∑ t : State, if pc (k2, .nonce) = t ∧ pc (k2, .nonce) = t then mu pc else 0) =
          mu pc := by
        rw [Finset.sum_eq_single (pc (k2, .nonce))]
        · simp
        · intro t _ hne'; simp [Ne.symm hne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      exact huniq.symm
    · simp only [h, ↓reduceIte, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro t _
      split_ifs with h12
      · exact absurd (h12.1.trans h12.2.symm) h
      · rfl
  rw [hrewrite]
  have hcoord : ∀ t : State,
      (∑ pc : PC50, if pc (k1, .nonce) = t ∧ pc (k2, .nonce) = t then mu pc else 0) =
      nu (k1, .nonce) t * nu (k2, .nonce) t := by
    intro t
    have hprod : ∀ pc : PC50,
        (if pc (k1, .nonce) = t ∧ pc (k2, .nonce) = t then mu pc else 0) =
        ∏ cn : CoinCoord50,
          (if cn = (k1, .nonce) then (if pc cn = t then nu cn (pc cn) else 0)
           else if cn = (k2, .nonce) then (if pc cn = t then nu cn (pc cn) else 0)
           else nu cn (pc cn)) := by
      intro pc
      have hne_c : (k1, CoinField50.nonce) ≠ (k2, CoinField50.nonce) :=
        fun h => hne (congrArg Prod.fst h)
      by_cases h12 : pc (k1, .nonce) = t ∧ pc (k2, .nonce) = t
      · simp only [h12, and_self, ↓reduceIte]
        rw [keys.prod pc]
        refine Finset.prod_congr rfl fun cn _ => ?_
        by_cases hc1 : cn = (k1, .nonce)
        · subst hc1; simp [h12.1]
        · by_cases hc2 : cn = (k2, .nonce)
          · subst hc2; simp [hc1, h12.2]
          · simp [hc1, hc2]
      · simp only [h12, ↓reduceIte]
        symm
        by_cases h1 : pc (k1, .nonce) = t
        · have h2 : pc (k2, .nonce) ≠ t := fun h2 => h12 ⟨h1, h2⟩
          exact Finset.prod_eq_zero (Finset.mem_univ (k2, .nonce)) (by simp [hne_c.symm, h2])
        · exact Finset.prod_eq_zero (Finset.mem_univ (k1, .nonce)) (by simp [h1])
    simp_rw [hprod]
    let g : CoinCoord50 → State → ℚ := fun cn b =>
      if cn = (k1, .nonce) then (if b = t then nu cn b else 0)
      else if cn = (k2, .nonce) then (if b = t then nu cn b else 0)
      else nu cn b
    change (∑ pc : CoinCoord50 → State, ∏ cn : CoinCoord50, g cn (pc cn)) = _
    rw [← Fintype.prod_sum g]
    have hne_c : (k1, CoinField50.nonce) ≠ (k2, CoinField50.nonce) :=
      fun h => hne (congrArg Prod.fst h)
    have hterm : ∀ cn : CoinCoord50,
        (∑ b : State, g cn b) =
        if cn = (k1, .nonce) then nu (k1, .nonce) t
        else if cn = (k2, .nonce) then nu (k2, .nonce) t
        else 1 := by
      intro cn
      dsimp only [g]
      by_cases hc1 : cn = (k1, .nonce)
      · subst hc1; simp
      · by_cases hc2 : cn = (k2, .nonce)
        · subst hc2; simp [hc1]
        · simp [hc1, hc2, keys.total cn]
    simp_rw [hterm]
    rw [Finset.prod_eq_mul (k1, .nonce) (k2, .nonce) hne_c
      (by intro cn _ h12; simp [h12.1, h12.2])
      (by intro h; exact absurd (Finset.mem_univ _) h)
      (by intro h; exact absurd (Finset.mem_univ _) h)]
    simp [hne_c.symm]
  simp_rw [hcoord]
  calc (∑ t : State, nu (k1, .nonce) t * nu (k2, .nonce) t)
      ≤ ∑ t : State, (1 / (2 ^ 190 : ℚ)) * nu (k2, .nonce) t := by
          refine Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_right (keys.keyBound (k1, .nonce) rfl t) (keys.nonneg _ t)
    _ = (1 / (2 ^ 190 : ℚ)) * ∑ t : State, nu (k2, .nonce) t := by rw [← Finset.mul_sum]
    _ = 1 / (2 ^ 190 : ℚ) := by rw [keys.total]; ring

private theorem multiCampaign_hit_fixed_le {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (i : Fin n) (k : Fin 8) (b : State) :
    (MultiCampaign.law P D n rest (PublicCampaign.walletLaw mu nu keys)).mass
      (fun d => (d.samplerCoins i.val).realCoins (k, .nonce) = b) ≤ 1 / (2 ^ 190 : ℚ) := by
  rw [MultiCampaign.law_selected P D n rest (PublicCampaign.walletLaw mu nu keys) i]
  apply expectation_le_const; intro table
  apply expectation_le_const; intro other
  have heq : ∀ selected : MultiCampaign.Seed P,
      ((MultiCampaign.drawOf P D n rest table (replaceSeed other i selected)).samplerCoins i.val).realCoins =
      selected.realCoins := by
    intro selected
    simp [MultiCampaign.drawOf, MultiCampaign.seedAt, i.isLt, replaceSeed]
  simp_rw [heq]
  rw [expectation_tableSeedLaw_realCoins P (PublicCampaign.walletLaw mu nu keys)
    (fun pc => indicator (pc (k, .nonce) = b)), ← mass_expectation]
  exact walletLaw_key_atom_le keys k b

private theorem multiCampaign_same_call_coll_le {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (i : Fin n) (k1 k2 : Fin 8) (hne : k1 ≠ k2) :
    (MultiCampaign.law P D n rest (PublicCampaign.walletLaw mu nu keys)).mass
      (fun d => (d.samplerCoins i.val).realCoins (k1, .nonce) =
                (d.samplerCoins i.val).realCoins (k2, .nonce)) ≤ 1 / (2 ^ 190 : ℚ) := by
  rw [MultiCampaign.law_selected P D n rest (PublicCampaign.walletLaw mu nu keys) i]
  apply expectation_le_const; intro table
  apply expectation_le_const; intro other
  have heq : ∀ selected : MultiCampaign.Seed P,
      ((MultiCampaign.drawOf P D n rest table (replaceSeed other i selected)).samplerCoins i.val).realCoins =
      selected.realCoins := by
    intro selected
    simp [MultiCampaign.drawOf, MultiCampaign.seedAt, i.isLt, replaceSeed]
  simp_rw [heq]
  rw [expectation_tableSeedLaw_realCoins P (PublicCampaign.walletLaw mu nu keys)
    (fun pc => indicator (pc (k1, .nonce) = pc (k2, .nonce))), ← mass_expectation]
  exact walletLaw_two_keys_eq_le keys k1 k2 hne

private theorem multiCampaign_diff_call_coll_le {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (i1 i2 : Fin n) (hne : i1 ≠ i2) (k1 k2 : Fin 8) :
    (MultiCampaign.law P D n rest (PublicCampaign.walletLaw mu nu keys)).mass
      (fun d => (d.samplerCoins i1.val).realCoins (k1, .nonce) =
                (d.samplerCoins i2.val).realCoins (k2, .nonce)) ≤ 1 / (2 ^ 190 : ℚ) := by
  rw [MultiCampaign.law_selected P D n rest (PublicCampaign.walletLaw mu nu keys) i1]
  apply expectation_le_const; intro table
  apply expectation_le_const; intro other
  have heq1 : ∀ selected : MultiCampaign.Seed P,
      ((MultiCampaign.drawOf P D n rest table (replaceSeed other i1 selected)).samplerCoins i1.val).realCoins =
      selected.realCoins := by
    intro selected
    simp [MultiCampaign.drawOf, MultiCampaign.seedAt, i1.isLt, replaceSeed]
  have heq2 : ∀ selected : MultiCampaign.Seed P,
      ((MultiCampaign.drawOf P D n rest table (replaceSeed other i1 selected)).samplerCoins i2.val).realCoins =
      (other i2).realCoins := by
    intro selected
    simp [MultiCampaign.drawOf, MultiCampaign.seedAt, i2.isLt, replaceSeed, Ne.symm hne]
  simp_rw [heq1, heq2]
  rw [expectation_tableSeedLaw_realCoins P (PublicCampaign.walletLaw mu nu keys)
    (fun pc => indicator (pc (k1, .nonce) = (other i2).realCoins (k2, .nonce))), ← mass_expectation]
  exact walletLaw_key_atom_le keys k1 ((other i2).realCoins (k2, .nonce))

private theorem law_mass_exists_finset_le {T α : Type}
    (L : HonestCall.Law T) (S : Finset α) (E : α → T → Prop) :
    L.mass (fun t => ∃ a ∈ S, E a t) ≤ ∑ a ∈ S, L.mass (E a) := by
  unfold HonestCall.Law.mass
  have hcore : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
      (xs.map fun z => @ite ℚ (∃ a ∈ S, E a z.1) (Classical.propDecidable _) z.2 0).sum ≤
      ∑ a ∈ S, (xs.map fun z => @ite ℚ (E a z.1) (Classical.propDecidable _) z.2 0).sum := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons z xs ih =>
      intro hnn
      have hz := hnn z List.mem_cons_self
      have hxs := ih (fun w hw => hnn w (List.mem_cons_of_mem z hw))
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have hpt : (@ite ℚ (∃ a ∈ S, E a z.1) (Classical.propDecidable _) z.2 0) ≤
          ∑ a ∈ S, (@ite ℚ (E a z.1) (Classical.propDecidable _) z.2 0) := by
        by_cases hex : ∃ a ∈ S, E a z.1
        · obtain ⟨a0, ha0S, ha0E⟩ := hex
          simp only [show ∃ a ∈ S, E a z.1 from ⟨a0, ha0S, ha0E⟩, ↓reduceIte]
          calc z.2 = (@ite ℚ (E a0 z.1) (Classical.propDecidable _) z.2 0) := by simp [ha0E]
            _ ≤ ∑ a ∈ S, (@ite ℚ (E a z.1) (Classical.propDecidable _) z.2 0) :=
                Finset.single_le_sum (f := fun a => @ite ℚ (E a z.1) (Classical.propDecidable _) z.2 0)
                  (fun a _ => by split_ifs <;> [exact hz; exact le_rfl]) ha0S
        · simp only [hex, ↓reduceIte]
          exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hz; exact le_rfl]
      linarith
  exact hcore L.weights L.nonnegative

private theorem law_mass_or_le {T : Type} (L : HonestCall.Law T) (P Q : T → Prop) :
    L.mass (fun t => P t ∨ Q t) ≤ L.mass P + L.mass Q := by
  have h := law_mass_exists_fin_le L (fun b : Fin 2 => if b.val = 0 then P else Q)
  have hmono : L.mass (fun t => P t ∨ Q t) ≤
      L.mass (fun t => ∃ b : Fin 2, (if b.val = 0 then P else Q) t) := by
    apply law_mass_mono
    intro t ht
    rcases ht with hp | hq
    · exact ⟨0, hp⟩
    · exact ⟨1, hq⟩
  calc L.mass (fun t => P t ∨ Q t)
      ≤ ∑ b : Fin 2, L.mass (if b.val = 0 then P else Q) := hmono.trans h
    _ = L.mass P + L.mass Q := by simp [Fin.sum_univ_two]

private theorem sum_fin_lt_pair (n : Nat) :
    2 * (∑ i1 : Fin n, ∑ i2 : Fin n, if i1.val < i2.val then (1 : ℚ) else 0) + (n : ℚ) =
    (n : ℚ) * (n : ℚ) := by
  let f : Fin n → Fin n → ℚ := fun i1 i2 => if i1.val < i2.val then 1 else 0
  have hswap : (∑ i1 : Fin n, ∑ i2 : Fin n, if i2.val < i1.val then (1 : ℚ) else 0) =
      ∑ i1 : Fin n, ∑ i2 : Fin n, f i1 i2 := by
    rw [Finset.sum_comm]
  have hdiag : (∑ i1 : Fin n, ∑ i2 : Fin n, if i1.val = i2.val then (1 : ℚ) else 0) = (n : ℚ) := by
    have h1 : ∀ i1 : Fin n, (∑ i2 : Fin n, if i1.val = i2.val then (1 : ℚ) else 0) = 1 := by
      intro i1
      rw [Finset.sum_eq_single i1]
      · simp
      · intro i2 _ hne; simp [show i1.val ≠ i2.val from fun h => hne (Fin.ext h).symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    simp [Finset.sum_const, nsmul_eq_mul]
  have htot : (∑ i1 : Fin n, ∑ i2 : Fin n, (1 : ℚ)) = (n : ℚ) * (n : ℚ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∀ i1 i2 : Fin n,
      (if i1.val < i2.val then (1 : ℚ) else 0) +
      (if i2.val < i1.val then (1 : ℚ) else 0) +
      (if i1.val = i2.val then (1 : ℚ) else 0) = 1 := by
    intro i1 i2
    rcases lt_trichotomy i1.val i2.val with h | h | h
    · have h1 : ¬ i2.val < i1.val := by omega
      have h2 : ¬ i1.val = i2.val := by omega
      simp [h, h1, h2]
    · simp [h]
    · have h1 : ¬ i1.val < i2.val := by omega
      have h2 : ¬ i1.val = i2.val := by omega
      simp [h, h1, h2]
  have hsum : (∑ i1 : Fin n, ∑ i2 : Fin n,
      ((if i1.val < i2.val then (1 : ℚ) else 0) +
       (if i2.val < i1.val then (1 : ℚ) else 0) +
       (if i1.val = i2.val then (1 : ℚ) else 0))) = (n : ℚ) * (n : ℚ) := by
    simp_rw [hsplit]
    exact htot
  simp only [Finset.sum_add_distrib] at hsum
  rw [hswap, hdiag] at hsum
  dsimp only [f] at hsum
  linarith

section FreshBound

private theorem law_mass_false {α : Type} (L : HonestCall.Law α) : L.mass (fun _ => False) = 0 := by
  unfold HonestCall.Law.mass
  have h : ∀ xs : List (α × ℚ), (xs.map fun z => @ite ℚ False (Classical.propDecidable _) z.2 0).sum = 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons z xs ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp
  exact h L.weights

private theorem abstract_init_bound {α β : Type}
    (L : HonestCall.Law α) (n : Nat) (B : Finset β) (f : α → Fin n → Fin 8 → β)
    (eps : ℚ)
    (hHit : ∀ (i : Fin n) (k : Fin 8) (b : β), L.mass (fun x => f x i k = b) ≤ eps) :
    L.mass (fun x => ∃ i : Fin n, ∃ k : Fin 8, ∃ b ∈ B, f x i k = b) ≤
      ((8 * n * B.card : Nat) : ℚ) * eps := by
  calc L.mass (fun x => ∃ i : Fin n, ∃ k : Fin 8, ∃ b ∈ B, f x i k = b)
      ≤ ∑ i : Fin n, L.mass (fun x => ∃ k : Fin 8, ∃ b ∈ B, f x i k = b) :=
          law_mass_exists_fin_le L _
    _ ≤ ∑ i : Fin n, ∑ k : Fin 8, L.mass (fun x => ∃ b ∈ B, f x i k = b) :=
          Finset.sum_le_sum fun i _ => law_mass_exists_fin_le L _
    _ ≤ ∑ i : Fin n, ∑ k : Fin 8, ∑ b ∈ B, L.mass (fun x => f x i k = b) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => law_mass_exists_finset_le L B _
    _ ≤ ∑ _i : Fin n, ∑ _k : Fin 8, ∑ _b ∈ B, eps :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b _ => hHit i k b
    _ = ((8 * n * B.card : Nat) : ℚ) * eps := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring

private theorem abstract_same_bound {α β : Type}
    (L : HonestCall.Law α) (n : Nat) (f : α → Fin n → Fin 8 → β)
    (eps : ℚ)
    (hSame : ∀ (i : Fin n) (k1 k2 : Fin 8), k1 ≠ k2 →
      L.mass (fun x => f x i k1 = f x i k2) ≤ eps) :
    L.mass (fun x => ∃ i : Fin n, ∃ k1 : Fin 8, ∃ k2 : Fin 8, k1.val < k2.val ∧ f x i k1 = f x i k2) ≤
      (28 * (n : ℚ)) * eps := by
  have hS8 : (∑ k1 : Fin 8, ∑ k2 : Fin 8, if k1.val < k2.val then (1 : ℚ) else 0) = 28 := by
    have h := sum_fin_lt_pair 8
    have h8 : ((8 : Nat) : ℚ) = 8 := by norm_num
    rw [h8] at h
    linarith only [h]
  calc L.mass (fun x => ∃ i : Fin n, ∃ k1 : Fin 8, ∃ k2 : Fin 8, k1.val < k2.val ∧ f x i k1 = f x i k2)
      ≤ ∑ i : Fin n, L.mass (fun x => ∃ k1 : Fin 8, ∃ k2 : Fin 8, k1.val < k2.val ∧ f x i k1 = f x i k2) :=
          law_mass_exists_fin_le L _
    _ ≤ ∑ i : Fin n, ∑ k1 : Fin 8, ∑ k2 : Fin 8,
          L.mass (fun x => k1.val < k2.val ∧ f x i k1 = f x i k2) :=
          Finset.sum_le_sum fun i _ => (law_mass_exists_fin_le L _).trans
            (Finset.sum_le_sum fun k1 _ => law_mass_exists_fin_le L _)
    _ ≤ ∑ _i : Fin n, ∑ k1 : Fin 8, ∑ k2 : Fin 8, (if k1.val < k2.val then (1 : ℚ) else 0) * eps :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => by
            by_cases hlt : k1.val < k2.val
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), one_mul]
              exact (law_mass_mono L _ _ (fun _ h => h.2)).trans
                (hSame i k1 k2 (fun h => by rw [h] at hlt; omega))
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), zero_mul]
              exact (law_mass_mono L _ (fun _ => False) (fun _ h => hlt h.1)).trans (le_of_eq (law_mass_false L))
    _ = (28 * (n : ℚ)) * eps := by
          simp_rw [← Finset.sum_mul, hS8]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private theorem abstract_diff_bound {α β : Type}
    (L : HonestCall.Law α) (n : Nat) (f : α → Fin n → Fin 8 → β)
    (eps : ℚ)
    (hDiff : ∀ (i1 i2 : Fin n), i1 ≠ i2 → ∀ (k1 k2 : Fin 8),
      L.mass (fun x => f x i1 k1 = f x i2 k2) ≤ eps) :
    L.mass (fun x => ∃ i1 : Fin n, ∃ i2 : Fin n, i1.val < i2.val ∧
      ∃ k1 : Fin 8, ∃ k2 : Fin 8, f x i1 k1 = f x i2 k2) ≤
      (32 * (n : ℚ) * (n : ℚ) - 32 * (n : ℚ)) * eps := by
  have hSn := sum_fin_lt_pair n
  calc L.mass (fun x => ∃ i1 : Fin n, ∃ i2 : Fin n, i1.val < i2.val ∧
          ∃ k1 : Fin 8, ∃ k2 : Fin 8, f x i1 k1 = f x i2 k2)
      ≤ ∑ i1 : Fin n, ∑ i2 : Fin n, L.mass (fun x => i1.val < i2.val ∧
          ∃ k1 : Fin 8, ∃ k2 : Fin 8, f x i1 k1 = f x i2 k2) :=
          (law_mass_exists_fin_le L _).trans (Finset.sum_le_sum fun i1 _ => law_mass_exists_fin_le L _)
    _ ≤ ∑ i1 : Fin n, ∑ i2 : Fin n, (if i1.val < i2.val then (1 : ℚ) else 0) * (64 * eps) :=
          Finset.sum_le_sum fun i1 _ => Finset.sum_le_sum fun i2 _ => by
            by_cases hlt : i1.val < i2.val
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), one_mul]
              calc L.mass (fun x => i1.val < i2.val ∧ ∃ k1 : Fin 8, ∃ k2 : Fin 8, f x i1 k1 = f x i2 k2)
                  ≤ L.mass (fun x => ∃ k1 : Fin 8, ∃ k2 : Fin 8, f x i1 k1 = f x i2 k2) :=
                      law_mass_mono L _ _ (fun _ h => h.2)
                _ ≤ ∑ k1 : Fin 8, ∑ k2 : Fin 8, L.mass (fun x => f x i1 k1 = f x i2 k2) :=
                      (law_mass_exists_fin_le L _).trans (Finset.sum_le_sum fun k1 _ => law_mass_exists_fin_le L _)
                _ ≤ ∑ _k1 : Fin 8, ∑ _k2 : Fin 8, eps :=
                      Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
                        hDiff i1 i2 (fun h => by rw [h] at hlt; omega) k1 k2
                _ = 64 * eps := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      ring
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), zero_mul]
              exact (law_mass_mono L _ (fun _ => False) (fun _ h => hlt h.1)).trans (le_of_eq (law_mass_false L))
    _ = (32 * (n : ℚ) * (n : ℚ) - 32 * (n : ℚ)) * eps := by
          simp_rw [← Finset.sum_mul]
          have hhalf : (∑ i1 : Fin n, ∑ i2 : Fin n, if i1.val < i2.val then (1 : ℚ) else 0) * 64 =
              32 * (n : ℚ) * (n : ℚ) - 32 * (n : ℚ) := by linarith only [hSn]
          calc (∑ i1 : Fin n, ∑ i2 : Fin n, if i1.val < i2.val then (1 : ℚ) else 0) * (64 * eps)
              = ((∑ i1 : Fin n, ∑ i2 : Fin n, if i1.val < i2.val then (1 : ℚ) else 0) * 64) * eps := by ring
            _ = (32 * (n : ℚ) * (n : ℚ) - 32 * (n : ℚ)) * eps := by rw [hhalf]

private theorem abstract_fresh_bound {α β : Type}
    (L : HonestCall.Law α) (n : Nat) (B : Finset β) (f : α → Fin n → Fin 8 → β)
    (eps : ℚ) (heps : 0 ≤ eps)
    (hHit : ∀ (i : Fin n) (k : Fin 8) (b : β), L.mass (fun x => f x i k = b) ≤ eps)
    (hSame : ∀ (i : Fin n) (k1 k2 : Fin 8), k1 ≠ k2 →
      L.mass (fun x => f x i k1 = f x i k2) ≤ eps)
    (hDiff : ∀ (i1 i2 : Fin n), i1 ≠ i2 → ∀ (k1 k2 : Fin 8),
      L.mass (fun x => f x i1 k1 = f x i2 k2) ≤ eps) :
    L.mass (fun x => ¬ ((∀ (i : Fin n) (k : Fin 8), f x i k ∉ B) ∧
      (∀ (i1 i2 : Fin n) (k1 k2 : Fin 8), (i1, k1) ≠ (i2, k2) → f x i1 k1 ≠ f x i2 k2))) ≤
      ((8 * n * B.card + 56 * n * n : Nat) : ℚ) * eps := by
  let E_init : α → Prop := fun x => ∃ i : Fin n, ∃ k : Fin 8, ∃ b ∈ B, f x i k = b
  let E_same : α → Prop := fun x => ∃ i : Fin n, ∃ k1 : Fin 8, ∃ k2 : Fin 8,
    k1.val < k2.val ∧ f x i k1 = f x i k2
  let E_diff : α → Prop := fun x => ∃ i1 : Fin n, ∃ i2 : Fin n,
    i1.val < i2.val ∧ ∃ k1 : Fin 8, ∃ k2 : Fin 8, f x i1 k1 = f x i2 k2
  have hcov : ∀ x,
      ¬ ((∀ (i : Fin n) (k : Fin 8), f x i k ∉ B) ∧
         (∀ (i1 i2 : Fin n) (k1 k2 : Fin 8), (i1, k1) ≠ (i2, k2) → f x i1 k1 ≠ f x i2 k2)) →
      E_init x ∨ (E_same x ∨ E_diff x) := by
    intro x hnot
    by_cases h1 : ∃ i : Fin n, ∃ k : Fin 8, f x i k ∈ B
    · left
      obtain ⟨i, k, hmem⟩ := h1
      exact ⟨i, k, f x i k, hmem, rfl⟩
    · right
      have h1' : ∀ (i : Fin n) (k : Fin 8), f x i k ∉ B := fun i k hm => h1 ⟨i, k, hm⟩
      have h2 : ∃ i1 i2 : Fin n, ∃ k1 k2 : Fin 8, (i1, k1) ≠ (i2, k2) ∧ f x i1 k1 = f x i2 k2 :=
        Classical.byContradiction fun hno =>
          hnot ⟨h1', fun i1 i2 k1 k2 hne heq => hno ⟨i1, i2, k1, k2, hne, heq⟩⟩
      obtain ⟨i1, i2, k1, k2, hne, heq⟩ := h2
      by_cases hi : i1 = i2
      · subst hi
        left
        have hk : k1 ≠ k2 := fun hk => hne (by rw [hk])
        rcases lt_or_gt_of_ne (fun h => hk (Fin.ext h)) with hlt | hgt
        · exact ⟨i1, k1, k2, hlt, heq⟩
        · exact ⟨i1, k2, k1, hgt, heq.symm⟩
      · right
        rcases lt_or_gt_of_ne (fun h => hi (Fin.ext h)) with hlt | hgt
        · exact ⟨i1, i2, hlt, k1, k2, heq⟩
        · exact ⟨i2, i1, hgt, k2, k1, heq.symm⟩
  have hB1 := abstract_init_bound L n B f eps hHit
  have hB2 := abstract_same_bound L n f eps hSame
  have hB3 := abstract_diff_bound L n f eps hDiff
  have hstep1 : L.mass (fun x => ¬ ((∀ (i : Fin n) (k : Fin 8), f x i k ∉ B) ∧
        (∀ (i1 i2 : Fin n) (k1 k2 : Fin 8), (i1, k1) ≠ (i2, k2) → f x i1 k1 ≠ f x i2 k2))) ≤
      L.mass E_init + (L.mass E_same + L.mass E_diff) :=
    (law_mass_mono L _ _ hcov).trans
      ((law_mass_or_le L E_init (fun x => E_same x ∨ E_diff x)).trans
        (add_le_add le_rfl (law_mass_or_le L E_same E_diff)))
  have hstep2 : L.mass E_init + (L.mass E_same + L.mass E_diff) ≤
      (((8 * n * B.card : Nat) : ℚ) + 28 * (n : ℚ) + (32 * (n : ℚ) * (n : ℚ) - 32 * (n : ℚ))) * eps := by
    have h := add_le_add hB1 (add_le_add hB2 hB3)
    have hr : ((8 * n * B.card : Nat) : ℚ) * eps +
        ((28 * (n : ℚ)) * eps + (32 * (n : ℚ) * (n : ℚ) - 32 * (n : ℚ)) * eps) =
        (((8 * n * B.card : Nat) : ℚ) + 28 * (n : ℚ) + (32 * (n : ℚ) * (n : ℚ) - 32 * (n : ℚ))) * eps := by
      ring
    rwa [hr] at h
  have hstep3 : (((8 * n * B.card : Nat) : ℚ) + 28 * (n : ℚ) + (32 * (n : ℚ) * (n : ℚ) - 32 * (n : ℚ))) * eps ≤
      ((8 * n * B.card + 56 * n * n : Nat) : ℚ) * eps := by
    apply mul_le_mul_of_nonneg_right _ heps
    have hcast : ((8 * n * B.card + 56 * n * n : Nat) : ℚ) =
        ((8 * n * B.card : Nat) : ℚ) + 56 * (n : ℚ) * (n : ℚ) := by
      push_cast; ring
    rw [hcast]
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    have hnn0 : (0 : ℚ) ≤ (n : ℚ) * (n : ℚ) := mul_nonneg hn0 hn0
    have hdiff : ((8 * n * B.card : Nat) : ℚ) + 56 * (n : ℚ) * (n : ℚ) -
        (((8 * n * B.card : Nat) : ℚ) + 28 * (n : ℚ) + (32 * (n : ℚ) * (n : ℚ) - 32 * (n : ℚ))) =
        24 * ((n : ℚ) * (n : ℚ)) + 4 * (n : ℚ) := by ring
    linarith only [hn0, hnn0, hdiff]
  exact hstep1.trans (hstep2.trans hstep3)

/-- **Campaign-Wide Fresh-Nonce Collision Bound**:
Under `MultiCampaign.law P D n rest (PublicCampaign.walletLaw mu nu keys)` (`190`-bit min-entropy
product law `KeysProduct55`), the probability that `CampaignFresh B n d` fails is at most
`((8 * n * B.card + 56 * n * n : Nat) : ℚ) / 2 ^ 190`. -/
theorem multiCampaign_not_campaignFresh_le
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (keys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (B : Finset State) :
    (MultiCampaign.law P D n rest (PublicCampaign.walletLaw mu nu keys)).mass
      (fun d => ¬ CampaignFresh B n d) ≤
      ((8 * n * B.card + 56 * n * n : Nat) : ℚ) / (2 ^ 190 : ℚ) := by
  have heq : (fun d : Draw Unit Bytes State (MultiCampaign.Seed P) => ¬ CampaignFresh B n d) =
      (fun d => ¬ ((∀ (i : Fin n) (k : Fin 8), (d.samplerCoins i.val).realCoins (k, .nonce) ∉ B) ∧
        (∀ (i1 i2 : Fin n) (k1 k2 : Fin 8), (i1, k1) ≠ (i2, k2) →
          (d.samplerCoins i1.val).realCoins (k1, .nonce) ≠
          (d.samplerCoins i2.val).realCoins (k2, .nonce)))) := by
    funext d
    unfold CampaignFresh
    simp_rw [publicCoins_fst_eq]
  rw [heq, ← mul_one_div]
  exact abstract_fresh_bound
    (MultiCampaign.law P D n rest (PublicCampaign.walletLaw mu nu keys)) n B
    (fun d i k => (d.samplerCoins i.val).realCoins (k, .nonce))
    (1 / (2 ^ 190 : ℚ)) (by positivity)
    (multiCampaign_hit_fixed_le P D n rest keys)
    (multiCampaign_same_call_coll_le P D n rest keys)
    (multiCampaign_diff_call_coll_le P D n rest keys)

end FreshBound

/-! ## 3. Per-Call Liveness Schedule: `liveCount`, `livePerm`, `skipDeadCalls`, `reinsertDeadCalls` -/

def liveCount (effLive : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => liveCount effLive i + if effLive i then 1 else 0

def deadCount (effLive : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => deadCount effLive i + if effLive i then 0 else 1

theorem liveCount_add_deadCount (effLive : Nat → Bool) :
    ∀ i, liveCount effLive i + deadCount effLive i = i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [liveCount, deadCount]
    cases effLive i <;> simp <;> omega

theorem liveCount_mono (effLive : Nat → Bool) :
    ∀ {a b : Nat}, a ≤ b → liveCount effLive a ≤ liveCount effLive b := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    simp only [liveCount]
    cases effLive m <;> simp <;> omega

theorem deadCount_mono (effLive : Nat → Bool) :
    ∀ {a b : Nat}, a ≤ b → deadCount effLive a ≤ deadCount effLive b := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    simp only [deadCount]
    cases effLive m <;> simp <;> omega

theorem liveCount_lt_of_true (effLive : Nat → Bool) {a b : Nat} (hlt : a < b)
    (ha : effLive a = true) : liveCount effLive a < liveCount effLive b := by
  have h1 : liveCount effLive (a + 1) = liveCount effLive a + 1 := by simp [liveCount, ha]
  have h2 := liveCount_mono effLive (Nat.add_one_le_iff.mpr hlt)
  omega

theorem deadCount_lt_of_false (effLive : Nat → Bool) {a b : Nat} (hlt : a < b)
    (ha : effLive a = false) : deadCount effLive a < deadCount effLive b := by
  have h1 : deadCount effLive (a + 1) = deadCount effLive a + 1 := by simp [deadCount, ha]
  have h2 := deadCount_mono effLive (Nat.add_one_le_iff.mpr hlt)
  omega

theorem liveCount_true_id (i : Nat) : liveCount (fun _ => true) i = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [liveCount, ih]

def liveMap (effLive : Nat → Bool) (n : Nat) (i : Fin n) : Fin n :=
  if h : effLive i.val = true then
    ⟨liveCount effLive i.val, by
      have h1 := liveCount_lt_of_true effLive i.isLt h
      have h2 := liveCount_add_deadCount effLive n
      omega⟩
  else
    ⟨liveCount effLive n + deadCount effLive i.val, by
      have hf : effLive i.val = false := Bool.eq_false_iff.mpr h
      have h1 := deadCount_lt_of_false effLive i.isLt hf
      have h2 := liveCount_add_deadCount effLive n
      omega⟩

theorem liveMap_injective (effLive : Nat → Bool) (n : Nat) :
    Function.Injective (liveMap effLive n) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold liveMap at hv
  by_cases ha : effLive a.val = true <;> by_cases hb : effLive b.val = true
  · rw [dite_eq_left ha, dite_eq_left hb] at hv
    dsimp only at hv
    by_contra hne
    rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
    · exact absurd hv (Nat.ne_of_lt (liveCount_lt_of_true effLive hlt ha))
    · exact absurd hv (Nat.ne_of_gt (liveCount_lt_of_true effLive hgt hb))
  · rw [dite_eq_left ha, dite_eq_right hb] at hv
    dsimp only at hv
    have hlt := liveCount_lt_of_true effLive a.isLt ha
    omega
  · rw [dite_eq_right ha, dite_eq_left hb] at hv
    dsimp only at hv
    have hlt := liveCount_lt_of_true effLive b.isLt hb
    omega
  · rw [dite_eq_right ha, dite_eq_right hb] at hv
    dsimp only at hv
    have hfa : effLive a.val = false := Bool.eq_false_iff.mpr ha
    have hfb : effLive b.val = false := Bool.eq_false_iff.mpr hb
    by_contra hne
    rcases lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
    · have := deadCount_lt_of_false effLive hlt hfa; omega
    · have := deadCount_lt_of_false effLive hgt hfb; omega

/-- Bijection `Fin n ≃ Fin n` mapping compacted live call ordinal `liveCount effLive i` back to
original call ordinal `i` for every `i < n` with `effLive i = true`. -/
def livePerm (effLive : Nat → Bool) (n : Nat) : _root_.Equiv.Perm (Fin n) :=
  (_root_.Equiv.ofBijective (liveMap effLive n)
    (Finite.injective_iff_bijective.mp (liveMap_injective effLive n))).symm

theorem livePerm_apply_liveCount (effLive : Nat → Bool) (n : Nat) (i : Fin n)
    (hi : effLive i.val = true) :
    livePerm effLive n ⟨liveCount effLive i.val, by
      have h1 := liveCount_lt_of_true effLive i.isLt hi
      have h2 := liveCount_add_deadCount effLive n
      omega⟩ = i := by
  unfold livePerm
  have hm : liveMap effLive n i = ⟨liveCount effLive i.val, by
      have h1 := liveCount_lt_of_true effLive i.isLt hi
      have h2 := liveCount_add_deadCount effLive n
      omega⟩ := by
    simp [liveMap, hi]
  rw [← hm]
  exact (_root_.Equiv.ofBijective (liveMap effLive n)
    (Finite.injective_iff_bijective.mp (liveMap_injective effLive n))).symm_apply_apply i

/-- Skip dead calls (`effLive i = false`) in campaign `C`, feeding `if deliver then some none else none`
to the continuation without issuing an honest call. Structurally recursive on `C`. -/
def skipDeadCalls {Public Witness Request Publication Q A Ctx : Type}
    (effLive : Nat → Bool) :
    Campaign Public Witness Request Publication Q A Ctx → Nat →
    Campaign Public Witness Request Publication Q A Ctx
  | .stop b, _ => .stop b
  | .ask q next, i => .ask q (fun a => skipDeadCalls effLive (next a) i)
  | .call r deliver next, i =>
      if effLive i then
        .call r deliver (fun reply => skipDeadCalls effLive (next reply) (i + 1))
      else
        skipDeadCalls effLive (next (if deliver then some none else none)) (i + 1)
  | .prove x w next, i => .prove x w (fun y => skipDeadCalls effLive (next y) i)
  | .submit code next, i => .submit code (fun v => skipDeadCalls effLive (next v) i)
  | .advance proposed next, i => .advance proposed (skipDeadCalls effLive next i)

theorem skipDeadCalls_true {Public Witness Request Publication Q A Ctx : Type}
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ i, skipDeadCalls (fun _ => true) C i = C := by
  induction C with
  | stop b => intro _; rfl
  | ask q next ih => intro i; simp only [skipDeadCalls]; congr 1; funext a; exact ih a i
  | call r del next ih => intro i; simp only [skipDeadCalls, ↓reduceIte]; congr 1; funext y; exact ih y (i + 1)
  | prove x w next ih => intro i; simp only [skipDeadCalls]; congr 1; funext y; exact ih y i
  | submit code next ih => intro i; simp only [skipDeadCalls]; congr 1; funext v; exact ih v i
  | advance p next ih => intro i; simp only [skipDeadCalls, ih i]

theorem skipDeadCalls_cbounded {Public Witness Request Publication Q A Ctx : Type}
    (effLive : Nat → Bool)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ i r s c p, ManySpend.CampaignBound.CBounded C r s c p →
      ManySpend.CampaignBound.CBounded (skipDeadCalls effLive C i) r s c p := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih =>
    intro i r s c p h
    simp only [skipDeadCalls, ManySpend.CampaignBound.CBounded] at h ⊢
    exact ⟨h.1, fun a => ih a i (r - 1) s c p (h.2 a)⟩
  | call req del next ih =>
    intro i r s c p h
    simp only [ManySpend.CampaignBound.CBounded] at h
    simp only [skipDeadCalls]
    split
    · simp only [ManySpend.CampaignBound.CBounded]
      exact ⟨h.1, fun y => ih y (i + 1) r s (c - 1) p (h.2 y)⟩
    · exact ManySpend.CampaignBound.cbounded_mono _ r s (c - 1) p r s c p
        (ih (if del then some none else none) (i + 1) r s (c - 1) p (h.2 _))
        le_rfl le_rfl (Nat.sub_le c 1) le_rfl
  | prove x w next ih =>
    intro i r s c p h
    simp only [skipDeadCalls, ManySpend.CampaignBound.CBounded] at h ⊢
    exact ⟨h.1, fun y => ih y i r s c (p - 1) (h.2 y)⟩
  | submit code next ih =>
    intro i r s c p h
    simp only [skipDeadCalls, ManySpend.CampaignBound.CBounded] at h ⊢
    obtain ⟨hs1, k, hk, hq, hn⟩ := h
    exact ⟨hs1, k, hk, hq, fun v => ih v i (r - k) (s - 1) c p (hn v)⟩
  | advance x next ih =>
    intro i r s c p h
    simp only [skipDeadCalls, ManySpend.CampaignBound.CBounded] at h ⊢
    exact ih i r s c p h

/-- Pure, witness-independent transcript parser helpers for `reinsertDeadCalls`. -/
def splitAtProved {Public Request Publication Q A Ctx : Type} :
    List (Seen Public Request Publication Q A Ctx) →
    List (Seen Public Request Publication Q A Ctx) ×
      Option (Public × Reply Publication × List (Seen Public Request Publication Q A Ctx))
  | [] => ([], none)
  | .proved x y :: rest => ([], some (x, y, rest))
  | e :: rest =>
      let z := splitAtProved rest
      (e :: z.1, z.2)

def splitAtVerdict {Public Request Publication Q A Ctx : Type} :
    List (Seen Public Request Publication Q A Ctx) →
    List (Seen Public Request Publication Q A Ctx) ×
      Option (Publication × Bool × List (Seen Public Request Publication Q A Ctx))
  | [] => ([], none)
  | .verdict pub v :: rest => ([], some (pub, v, rest))
  | e :: rest =>
      let z := splitAtVerdict rest
      (e :: z.1, z.2)

theorem splitAtProved_append_answers {Public Request Publication Q A Ctx : Type}
    (pre rest : List (Seen Public Request Publication Q A Ctx))
    (hpre : ∀ e ∈ pre, ∃ q a, e = .answer q a) (x : Public) (y : Reply Publication) :
    splitAtProved (pre ++ .proved x y :: rest) = (pre, some (x, y, rest)) := by
  induction pre with
  | nil => rfl
  | cons e pre ih =>
    obtain ⟨q, a, rfl⟩ := hpre e List.mem_cons_self
    have ih' := ih (fun e' he' => hpre e' (List.mem_cons_of_mem _ he'))
    simp only [List.cons_append, splitAtProved, ih']

theorem splitAtVerdict_append_answers {Public Request Publication Q A Ctx : Type}
    (pre rest : List (Seen Public Request Publication Q A Ctx))
    (hpre : ∀ e ∈ pre, ∃ q a, e = .answer q a) (pub : Publication) (v : Bool) :
    splitAtVerdict (pre ++ .verdict pub v :: rest) = (pre, some (pub, v, rest)) := by
  induction pre with
  | nil => rfl
  | cons e pre ih =>
    obtain ⟨q, a, rfl⟩ := hpre e List.mem_cons_self
    have ih' := ih (fun e' he' => hpre e' (List.mem_cons_of_mem _ he'))
    simp only [List.cons_append, splitAtVerdict, ih']

/-- Pure, witness-independent transcript post-processor that reinserts the deterministic
`.called r` (and `.reply none` if `deliver = true`) events for dead calls (`effLive i = false`)
into the observation of `skipDeadCalls effLive C 0`. -/
def reinsertDeadCalls {Public Witness Request Publication Q A Ctx : Type} :
    Campaign Public Witness Request Publication Q A Ctx →
    (Nat → Bool) → Nat →
    Bool × List (Seen Public Request Publication Q A Ctx) →
    Bool × List (Seen Public Request Publication Q A Ctx)
  | .stop b, _, _, _ => (b, [])
  | .ask q next, effLive, i, (b, .answer _ a :: rest) =>
      let tail := reinsertDeadCalls (next a) effLive i (b, rest)
      (tail.1, .answer q a :: tail.2)
  | .ask _ _, _, _, obs => obs
  | .call r deliver next, effLive, i, (b, evs) =>
      if effLive i then
        if deliver then
          match evs with
          | .called _ :: .reply rep :: rest =>
              let tail := reinsertDeadCalls (next (some rep)) effLive (i + 1) (b, rest)
              (tail.1, .called r :: .reply rep :: tail.2)
          | _ => (b, evs)
        else
          match evs with
          | .called _ :: rest =>
              let tail := reinsertDeadCalls (next none) effLive (i + 1) (b, rest)
              (tail.1, .called r :: tail.2)
          | _ => (b, evs)
      else
        let tail := reinsertDeadCalls (next (if deliver then some none else none)) effLive (i + 1) (b, evs)
        (tail.1, .called r :: (if deliver then [.reply none] else []) ++ tail.2)
  | .prove x _ next, effLive, i, (b, evs) =>
      match splitAtProved evs with
      | (ans, some (_, y, rest)) =>
          let tail := reinsertDeadCalls (next y) effLive i (b, rest)
          (tail.1, ans ++ .proved x y :: tail.2)
      | _ => (b, evs)
  | .submit _ next, effLive, i, (b, evs) =>
      match splitAtVerdict evs with
      | (ans, some (pub, v, rest)) =>
          let tail := reinsertDeadCalls (next v) effLive i (b, rest)
          (tail.1, ans ++ .verdict pub v :: tail.2)
      | _ => (b, evs)
  | .advance _ next, effLive, i, (b, .context c' :: rest) =>
      let tail := reinsertDeadCalls next effLive i (b, rest)
      (tail.1, .context c' :: tail.2)
  | .advance _ _, _, _, obs => obs

private theorem entries_inl_cons {Public Request Publication Q A Ctx : Type}
    (e : Entry Public Request Publication Q A Ctx)
    (j : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    entries (Sum.inl e :: j) = e :: entries j := rfl

private theorem entries_runFrom_read {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]
    (H : Q → A) (os : OracleState Q A) (orig : Origin) (q : Q)
    (next : A → PTrace Public Request Publication Q A Ctx R) :
    entries ((PTrace.read orig q next).runFrom H os).journal =
      .read orig q (effective os.patches H q) ::
        entries ((next (effective os.patches H q)).runFrom H { os with reads := (q, orig) :: os.reads }).journal := by
  simp only [PTrace.runFrom]
  cases findPatch os.patches q <;> rfl

private theorem result_runFrom_read {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]
    (H : Q → A) (os : OracleState Q A) (orig : Origin) (q : Q)
    (next : A → PTrace Public Request Publication Q A Ctx R) :
    ((PTrace.read orig q next).runFrom H os).result =
      ((next (effective os.patches H q)).runFrom H { os with reads := (q, orig) :: os.reads }).result := rfl

/-- When `effLive = fun _ => true`, `reinsertDeadCalls` is the identity on every `pscheduled` run
(in BOTH `.real` and `.simulated` worlds, and for every oracle state `os`). -/
theorem reinsertDeadCalls_true_pscheduled
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (env : Environment Public Witness Publication Q A Ctx Seed) (mode : Nat → World)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (os : OracleState Q A),
      reinsertDeadCalls C (fun _ => true) i
        (pobservation ((pscheduled RP env mode d C c st ss i j o).runFrom d.oracle os)) =
      pobservation ((pscheduled RP env mode d C c st ss i j o).runFrom d.oracle os) := by
  have hext_ans : ∀ {R : Type} (orig : Origin) (p : HonestCall.Program Q A R)
      (st : Store) (ss : SimStore) (os : OracleState Q A),
      (∀ (q : Q) (a : A), visibleEntry (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) (.read orig q a) = some (.answer q a) ∨
        visibleEntry (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) (.read orig q a) = none) →
      ∀ e ∈ visible (entries ((embed (external RP.base orig p st ss)).runFrom d.oracle os).journal),
        ∃ q a, e = .answer q a := by
    intro R orig p
    induction p with
    | done _ => intro _ _ _ _ e he; cases he
    | ask q next ih =>
      intro st ss os hor e he
      simp only [external, embed, entries_runFrom_read, visible, List.filterMap_cons] at he
      rcases hor q (effective os.patches d.oracle q) with hs | hn
      · rw [hs] at he
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · exact ⟨q, effective os.patches d.oracle q, rfl⟩
        · exact ih (effective os.patches d.oracle q) _ _ _ hor e he'
      · rw [hn] at he
        exact ih (effective os.patches d.oracle q) _ _ _ hor e he
  have hlift_nil : ∀ {R : Type} (orig : Origin) (p : HonestCall.Program Q A R) (os : OracleState Q A),
      (∀ (q : Q) (a : A), visibleEntry (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) (.read orig q a) = none) →
      visible (entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) orig p).runFrom d.oracle os).journal) = [] := by
    intro R orig p
    induction p with
    | done _ => intro _ _; rfl
    | ask q next ih =>
      intro os hs
      simp only [plift, HonestCall.lift, embed, entries_runFrom_read, visible, List.filterMap_cons, hs]
      exact ih (effective os.patches d.oracle q) _ hs
  have hpcc_vis : ∀ (w : World) (i : Nat) (c : Ctx) (req : Request) (st : Store) (ss : SimStore)
      (os : OracleState Q A),
      visible (entries ((pcheckedCall RP w d i c req st ss).runFrom d.oracle os).journal) =
        [.called req] := by
    intro w i c req st ss os
    cases w with
    | real =>
      unfold pcheckedCall checkedCall
      split_ifs
      · unfold phaseCall Provider.honest
        simp only [embed, embed_bind, PTrace.runFrom, runFrom_bind, entries_inl_cons, entries_append,
          visible, List.filterMap_cons, List.filterMap_append, visibleEntry]
        have h1 : ∀ {R : Type} (p : HonestCall.Program Q A R) (os' : OracleState Q A),
            List.filterMap visibleEntry (entries ((embed (HonestCall.lift (Public := Public) (Request := Request)
              (Publication := Publication) (Ctx := Ctx) (.sampler i) p)).runFrom d.oracle os').journal) = [] :=
          fun p os' => hlift_nil (.sampler i) p os' (fun _ _ => rfl)
        have h2 : ∀ {R : Type} (p : HonestCall.Program Q A R) (os' : OracleState Q A),
            List.filterMap visibleEntry (entries ((embed (HonestCall.lift (Public := Public) (Request := Request)
              (Publication := Publication) (Ctx := Ctx) (.code i) p)).runFrom d.oracle os').journal) = [] :=
          fun p os' => hlift_nil (.code i) p os' (fun _ _ => rfl)
        rw [h1, h2]
        rfl
      · simp only [embed, PTrace.runFrom, entries_inl_cons, visible, List.filterMap_cons, visibleEntry]
        rfl
    | simulated =>
      unfold pcheckedCall
      dsimp only
      split_ifs
      · unfold simPhaseCall
        simp only [PTrace.runFrom, runFrom_bind, entries_inl_cons, entries_append,
          visible, List.filterMap_cons, List.filterMap_append, visibleEntry]
        have h1 : ∀ {R : Type} (p : HonestCall.Program Q A R) (os' : OracleState Q A),
            List.filterMap visibleEntry (entries ((plift (Public := Public) (Request := Request)
              (Publication := Publication) (Ctx := Ctx) (.simulator i .sampler) p).runFrom d.oracle os').journal) = [] :=
          fun p os' => hlift_nil (.simulator i .sampler) p os' (fun _ _ => rfl)
        have h2 : ∀ {R : Type} (p : HonestCall.Program Q A R) (os' : OracleState Q A),
            List.filterMap visibleEntry (entries ((plift (Public := Public) (Request := Request)
              (Publication := Publication) (Ctx := Ctx) (.simulator i .code) p).runFrom d.oracle os').journal) = [] :=
          fun p os' => hlift_nil (.simulator i .code) p os' (fun _ _ => rfl)
        have h3 : ∀ (l : List (Aux Q A)),
            entries (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
              (l.map Sum.inr) = [] := by
          intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
        rw [h1, h2, h3]
        rfl
      · simp only [PTrace.runFrom, entries_inl_cons, visible, List.filterMap_cons, visibleEntry]
        rfl
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intro c st ss i j o os
    simp only [pscheduled, pobservation, result_runFrom_read, entries_runFrom_read,
      visible, List.filterMap_cons, visibleEntry, reinsertDeadCalls]
    exact congrArg (fun p => (p.1, Seen.answer q (effective os.patches d.oracle q) :: p.2))
      (ih (effective os.patches d.oracle q) c _ _ i j o _)
  | advance proposed next ih =>
    intro c st ss i j o os
    simp only [pscheduled, PTrace.runFrom, pobservation, entries_inl_cons, visible, List.filterMap_cons,
      visibleEntry, reinsertDeadCalls]
    exact congrArg (fun p => (p.1, Seen.context (env.contextStep c proposed) :: p.2))
      (ih (env.contextStep c proposed) st ss i j o os)
  | call req del next ih =>
    intro c st ss i j o os
    let r1 := (pcheckedCall RP (mode i) d i c req st ss).runFrom d.oracle os
    have hvis_cc := hpcc_vis (mode i) i c req st ss os
    have hobs_eq : pobservation ((pscheduled RP env mode d (.call req del next) c st ss i j o).runFrom d.oracle os) =
        let tail := pobservation ((pscheduled RP env mode d
          (next (if del then some r1.result.1 else none)) c r1.result.2.1 r1.result.2.2 (i + 1) j o).runFrom d.oracle r1.final)
        (tail.1, .called req :: (if del then [.reply r1.result.1] else []) ++ tail.2) := by
      unfold pobservation
      simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_inl_cons, entries_append,
        visible, List.filterMap_append, List.filterMap_cons, visibleEntry]
      change (_, List.filterMap visibleEntry (entries r1.journal) ++ _) = _
      unfold visible at hvis_cc
      rw [hvis_cc]
      cases del <;> simp [visibleEntry, r1]
    rw [hobs_eq]
    have hih := ih (if del then some r1.result.1 else none) c r1.result.2.1 r1.result.2.2 (i + 1) j o r1.final
    cases del
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change reinsertDeadCalls (.call req false next) (fun _ => true) i _ = _
      unfold reinsertDeadCalls
      simp only [↓reduceIte, Bool.false_eq_true]
      exact congrArg (fun p => (p.1, Seen.called req :: p.2)) hih
    · simp only [↓reduceIte, List.cons_append, List.nil_append]
      change reinsertDeadCalls (.call req true next) (fun _ => true) i _ = _
      unfold reinsertDeadCalls
      simp only [↓reduceIte]
      exact congrArg (fun p => (p.1, Seen.called req :: Seen.reply r1.result.1 :: p.2)) hih
  | prove x wt next ih =>
    intro c st ss i j o os
    let prog := if @decide (RP.base.relation x wt) (RP.base.relationDecidable x wt)
      then env.ownProve c x wt (d.ownCoins o) else .done none
    let ext := embed (external RP.base (.ownProver o) prog st ss)
    let r1 := ext.runFrom d.oracle os
    have hobs_eq : pobservation ((pscheduled RP env mode d (.prove x wt next) c st ss i j o).runFrom d.oracle os) =
        let tail := pobservation ((pscheduled RP env mode d (next r1.result.1) c r1.result.2.1 r1.result.2.2 i j (o + 1)).runFrom d.oracle r1.final)
        (tail.1, visible (entries r1.journal) ++ .proved x r1.result.1 :: tail.2) := by
      unfold pobservation
      simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_inl_cons, entries_append,
        visible, List.filterMap_append, List.filterMap_cons, visibleEntry]
      rfl
    rw [hobs_eq]
    have hans := hext_ans (.ownProver o) prog st ss os (fun _ _ => Or.inl rfl)
    have hih := ih r1.result.1 c r1.result.2.1 r1.result.2.2 i j (o + 1) r1.final
    simp only [reinsertDeadCalls]
    rw [splitAtProved_append_answers (visible (entries r1.journal)) _ hans x r1.result.1]
    exact congrArg (fun p => (p.1, visible (entries r1.journal) ++ Seen.proved x r1.result.1 :: p.2)) hih
  | submit code next ih =>
    intro c st ss i j o os
    let ext1 := embed (external RP.base .requester code st ss)
    let r1 := ext1.runFrom d.oracle os
    let ext2 := embed (external RP.base (.verifier j) (env.verify r1.result.1) r1.result.2.1 r1.result.2.2)
    let r2 := ext2.runFrom d.oracle r1.final
    have hvis2 : visible (entries r2.journal) = [] := by
      have h : ∀ {R : Type} (p : HonestCall.Program Q A R) (st' : Store) (ss' : SimStore) (os' : OracleState Q A),
          visible (entries ((embed (external RP.base (.verifier j) p st' ss')).runFrom d.oracle os').journal) = [] := by
        intro R p
        induction p with
        | done _ => intros; rfl
        | ask q nxt ihp =>
          intro st' ss' os'
          simp only [external, embed, entries_runFrom_read, visible, List.filterMap_cons, visibleEntry]
          exact ihp (effective os'.patches d.oracle q) _ _ _
      exact h (env.verify r1.result.1) r1.result.2.1 r1.result.2.2 r1.final
    have hobs_eq : pobservation ((pscheduled RP env mode d (.submit code next) c st ss i j o).runFrom d.oracle os) =
        let tail := pobservation ((pscheduled RP env mode d (next r2.result.1) c r2.result.2.1 r2.result.2.2 i (j + 1) o).runFrom d.oracle r2.final)
        (tail.1, visible (entries r1.journal) ++ .verdict r1.result.1 r2.result.1 :: tail.2) := by
      unfold pobservation
      simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_inl_cons, entries_append,
        visible, List.filterMap_append, List.filterMap_cons, visibleEntry]
      change (_, List.filterMap visibleEntry (entries r1.journal) ++
        (List.filterMap visibleEntry (entries r2.journal) ++ _)) = _
      unfold visible at hvis2
      rw [hvis2, List.nil_append]
    rw [hobs_eq]
    have hans := hext_ans .requester code st ss os (fun _ _ => Or.inl rfl)
    have hih := ih r2.result.1 c r2.result.2.1 r2.result.2.2 i (j + 1) o r2.final
    simp only [reinsertDeadCalls]
    rw [splitAtVerdict_append_answers (visible (entries r1.journal)) _ hans r1.result.1 r2.result.1]
    exact congrArg (fun p => (p.1, visible (entries r1.journal) ++ Seen.verdict r1.result.1 r2.result.1 :: p.2)) hih

theorem reinsertDeadCalls_true_pexecution_sim
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (env : Environment Public Witness Publication Q A Ctx Seed) (c : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (d : Draw Secrets Q A Seed) :
    reinsertDeadCalls C (fun _ => true) 0 (pobservation (pexecution RP env .simulated c C d)) =
      pobservation (pexecution RP env .simulated c C d) :=
  reinsertDeadCalls_true_pscheduled RP env (fun _ => .simulated) C d c RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

#print axioms expectation_tapeLaw_perm
#print axioms multiCampaign_law_mass_perm
#print axioms multiCampaign_not_campaignFresh_le
#print axioms skipDeadCalls_cbounded
#print axioms reinsertDeadCalls_true_pexecution_sim

end PTOP.R2L.FixStore
end
