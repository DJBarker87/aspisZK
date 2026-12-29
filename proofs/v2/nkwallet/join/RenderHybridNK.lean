import nkwallet.join.RenderFrontierNK

/-!
# NK Frontier Hybrid Coupling, Swap Injectivity, and Observable Privacy (`B12P14HybridNK`)

Ports the frontier-coupling and swap-injectivity layer of `B12P14Hybrid.lean` to the
`V2-PIN-8` / `NKSPLIT` layout (`CoinsForNK`, `traceIdealNK`, `GoodIdealNK`, `swapCoinsNK`,
`execIdeal8NK`, `ideal8CampaignNK`, `interact12NK`, `ChangesNK`).

Provides:
1. `LeafKeyContractNK`: minimal replay-level contract for the deep-leaf key extractor `lk`
   (origin soundness, `deepAgreeNK` invariance, and uniqueness of swap endpoints on `¬ B1NK`).
2. `swapCoinsNK_word_of_swap`, `swapCoinsNK_ask_of_swap`, `swapCoinsNK_inj_all`: exact swap
   equations and global word distinctness across all `n` payments on `GoodIdealNK`.
3. `idealSummaryNK` and `traceIdealNK_eq_of_summary_eq`: reconstructs the entire ideal trace
   from its summary `(askKey, askStore, payReq, payOut)`.
4. `swapCoinsNK_inj`: proves injectivity of `swapCoinsNK` on `GoodIdealNK` from summary coupling.
5. `observableFrontierNK` and `observableFrontierNK_changes`: derives both
   `Close (μ.bind realExec) (ideal8CampaignNK ...) (chance μ (¬ GoodIdealNK))` and
   `Close (μ.bind realExec) (interact12NK ...) (samplingNK n + chance μ (¬ GoodIdealNK))`
   directly via `matchTapesNK`, `equal_nk`, and `view8_close_interact12NK`.
-/

noncomputable section
namespace V2.NKWallet.Join.RenderHybridNK

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5 V2.ZK5.Concrete
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK
open V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Mask.MatchNK V2.NKWallet.Join.RenderInjectNK V2.NKWallet.Join.RenderFrontierNK V2.NKWallet.Join.RealArithInstanceNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

/-! ## 1. Replay-level leaf-key contract and `swapCoinsNK` uniqueness / distinctness -/

/-- Replay-level contract for the deep-leaf key extractor `lk : I → AllWords → Event → Option Bytes`
connecting the `arith` lane's concrete replay to `mask`'s frontier swap map `swapCoinsNK`. -/
structure LeafKeyContractNK {I V : Type} {n r : ℕ}
    (U : Finset Bytes) (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (w8 : ∀ i, Witness8NK (statement (family i))) (t : Client I V n r)
    (lk : I → AllWords → Event → Option Bytes) : Prop where
  /-- Every extracted deep-leaf key on an injective tape has `origin2` at that leaf event. -/
  origin2_of_lk : ∀ (idx : I) (x : AllWords) (ev : Event) (b : Bytes),
    Function.Injective x → isDeepLeafNK e x ev → lk idx x ev = some b →
    origin2 x b ev
  /-- Extracted deep-leaf keys are invariant under `deepAgreeNK` between injective tapes. -/
  lk_deepAgreeNK : ∀ (idx : I) (x₁ x₂ : AllWords) (ev : Event),
    deepAgreeNK e x₁ x₂ → Function.Injective x₁ → Function.Injective x₂ →
    isDeepLeafNK e x₁ ev → lk idx x₁ ev = lk idx x₂ ev
  /-- On `¬ B1NK y`, each external query `j` matches at most one deep leaf `(m, ev)`. -/
  unique_pay : ∀ {y : CoinsForNK n r} (_ : ¬ B1NK y)
    {j : Fin r} {m₁ m₂ : Fin n} {ev₁ ev₂ : Event},
    IsSwapNK U e family w8 t lk y j m₁ ev₁ →
    IsSwapNK U e family w8 t lk y j m₂ ev₂ → m₁ = m₂ ∧ ev₁ = ev₂
  /-- On `¬ B1NK y`, each deep leaf `(m, ev)` swaps with at most one external query `j`. -/
  unique_ask : ∀ {y : CoinsForNK n r} (_ : ¬ B1NK y)
    {j₁ j₂ : Fin r} {m : Fin n} {ev : Event},
    IsSwapNK U e family w8 t lk y j₁ m ev →
    IsSwapNK U e family w8 t lk y j₂ m ev → j₁ = j₂

section SwapPropertiesNK
variable {I V : Type} {n r : ℕ} (U : Finset Bytes) (e : Fin orderF ≃ F)
  (family : I → PublicPayment)
  (w8 : ∀ i, Witness8NK (statement (family i))) (t : Client I V n r)
  (lk : I → AllWords → Event → Option Bytes)

theorem swapCoinsNK_word_of_swap (hc : LeafKeyContractNK U e family w8 t lk)
    {y : CoinsForNK n r} (hB1 : ¬ B1NK y)
    {j : Fin r} {m : Fin n} {ev : Event} (hs : IsSwapNK U e family w8 t lk y j m ev) :
    (swapCoinsNK U e family w8 t lk y).1 m (Online.slot ev) = y.2 j := by
  have hex : ∃ j' ev', IsSwapNK U e family w8 t lk y j' m ev' ∧ Online.slot ev' = Online.slot ev :=
    ⟨j, ev, hs, rfl⟩
  simp only [swapCoinsNK, dite_eq_left hex]
  have hev : hex.choose_spec.choose = ev := Online.distinct hex.choose_spec.choose_spec.2
  have hs' : IsSwapNK U e family w8 t lk y hex.choose m ev := by
    have h0 := hex.choose_spec.choose_spec.1
    rw [hev] at h0
    exact h0
  rw [hc.unique_ask hB1 hs' hs]

theorem swapCoinsNK_ask_of_swap (hc : LeafKeyContractNK U e family w8 t lk)
    {y : CoinsForNK n r} (hB1 : ¬ B1NK y)
    {j : Fin r} {m : Fin n} {ev : Event} (hs : IsSwapNK U e family w8 t lk y j m ev) :
    (swapCoinsNK U e family w8 t lk y).2 j = y.1 m (Online.slot ev) := by
  have hex : ∃ m' ev', IsSwapNK U e family w8 t lk y j m' ev' := ⟨m, ev, hs⟩
  simp only [swapCoinsNK, dite_eq_left hex]
  obtain ⟨hm, hev⟩ := hc.unique_pay hB1 hex.choose_spec.choose_spec hs
  rw [hev, hm]

/-- On `GoodIdealNK y`, all words of `(swapCoinsNK y).1` across all `n` payments are pairwise distinct. -/
theorem swapCoinsNK_inj_all (hc : LeafKeyContractNK U e family w8 t lk)
    {y : CoinsForNK n r} (hg : GoodIdealNK U e family w8 t y) :
    ∀ (m₁ m₂ : Fin n) (s₁ s₂ : Fin internal),
      (swapCoinsNK U e family w8 t lk y).1 m₁ s₁ = (swapCoinsNK U e family w8 t lk y).1 m₂ s₂ →
      (m₁, s₁) = (m₂, s₂) := by
  obtain ⟨hB1, _, _, _, _, _, hB4d, hB4e⟩ := hg
  have hinj_m (m : Fin n) : Function.Injective (y.1 m) := fun s₁ s₂ heq => by
    by_contra hne
    exact hB1 ⟨m, m, s₁, s₂, fun h => hne (Prod.mk.inj h).2, heq⟩
  intro m₁ m₂ s₁ s₂ heq
  by_cases h1 : ∃ j₁ ev₁, IsSwapNK U e family w8 t lk y j₁ m₁ ev₁ ∧ Online.slot ev₁ = s₁
  · obtain ⟨j₁, ev₁, hs₁, rfl⟩ := h1
    rw [swapCoinsNK_word_of_swap U e family w8 t lk hc hB1 hs₁] at heq
    by_cases h2 : ∃ j₂ ev₂, IsSwapNK U e family w8 t lk y j₂ m₂ ev₂ ∧ Online.slot ev₂ = s₂
    · obtain ⟨j₂, ev₂, hs₂, rfl⟩ := h2
      rw [swapCoinsNK_word_of_swap U e family w8 t lk hc hB1 hs₂] at heq
      have hj : j₁ = j₂ := by
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · obtain ⟨b₁, idx₁, ha₁, hst₁, _, _, hdl₁, hlk₁⟩ := hs₁
          have ho₁ := hc.origin2_of_lk idx₁ (y.1 m₁) ev₁ b₁ (hinj_m m₁) hdl₁ hlk₁
          obtain ⟨i₁, t₁, u₁, rfl, hnd₁⟩ := hdl₁
          exact False.elim (hB4e ⟨j₁, j₂, hlt,
            ⟨b₁, m₁, i₁, t₁, u₁, ha₁, hst₁, ⟨i₁, t₁, u₁, rfl, hnd₁⟩, ho₁⟩, heq.symm⟩)
        · rfl
        · obtain ⟨b₂, idx₂, ha₂, hst₂, _, _, hdl₂, hlk₂⟩ := hs₂
          have ho₂ := hc.origin2_of_lk idx₂ (y.1 m₂) ev₂ b₂ (hinj_m m₂) hdl₂ hlk₂
          obtain ⟨i₂, t₂, u₂, rfl, hnd₂⟩ := hdl₂
          exact False.elim (hB4e ⟨j₂, j₁, hgt,
            ⟨b₂, m₂, i₂, t₂, u₂, ha₂, hst₂, ⟨i₂, t₂, u₂, rfl, hnd₂⟩, ho₂⟩, heq⟩)
      subst hj
      obtain ⟨rfl, rfl⟩ := hc.unique_pay hB1 hs₁ hs₂
      rfl
    · rw [swapCoinsNK_word_of_not_swap U e family w8 t lk h2] at heq
      obtain ⟨b₁, idx₁, ha₁, hst₁, _, _, hdl₁, hlk₁⟩ := hs₁
      have ho₁ := hc.origin2_of_lk idx₁ (y.1 m₁) ev₁ b₁ (hinj_m m₁) hdl₁ hlk₁
      obtain ⟨i₁, t₁, u₁, rfl, hnd₁⟩ := hdl₁
      exact False.elim (hB4d ⟨j₁, b₁, m₁, i₁, t₁, u₁, m₂, s₂, ha₁, hst₁,
        ⟨i₁, t₁, u₁, rfl, hnd₁⟩, ho₁, heq⟩)
  · rw [swapCoinsNK_word_of_not_swap U e family w8 t lk h1] at heq
    by_cases h2 : ∃ j₂ ev₂, IsSwapNK U e family w8 t lk y j₂ m₂ ev₂ ∧ Online.slot ev₂ = s₂
    · obtain ⟨j₂, ev₂, hs₂, rfl⟩ := h2
      rw [swapCoinsNK_word_of_swap U e family w8 t lk hc hB1 hs₂] at heq
      obtain ⟨b₂, idx₂, ha₂, hst₂, _, _, hdl₂, hlk₂⟩ := hs₂
      have ho₂ := hc.origin2_of_lk idx₂ (y.1 m₂) ev₂ b₂ (hinj_m m₂) hdl₂ hlk₂
      obtain ⟨i₂, t₂, u₂, rfl, hnd₂⟩ := hdl₂
      exact False.elim (hB4d ⟨j₂, b₂, m₂, i₂, t₂, u₂, m₁, s₁, ha₂, hst₂,
        ⟨i₂, t₂, u₂, rfl, hnd₂⟩, ho₂, heq.symm⟩)
    · rw [swapCoinsNK_word_of_not_swap U e family w8 t lk h2] at heq
      by_contra hne
      exact hB1 ⟨m₁, m₂, s₁, s₂, hne, heq⟩

end SwapPropertiesNK

/-! ## 2. Execution summary reconstruction and `swapCoinsNK_inj` -/

/-- Execution summary of an `n`-payment, `r`-ask campaign recording visible oracle I/O and outcomes. -/
structure ExecSummaryNK (I : Type) (n r : ℕ) where
  askIO  : Fin r → Option (Bytes × V2.Sound.RO.Digest)
  payReq : Fin n → Option I
  payOut : Fin n → Option Outcome

/-- Ideal execution summary of `t` on tape `y : CoinsForNK n r`. -/
def idealSummaryNK {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i)) :
    {n r : ℕ} → Client I V n r → Store → CoinsForNK n r → ExecSummaryNK I n r
  | _, _, .done _, _, _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩
  | _, _, .ask b k, h, y =>
    let ans := response R h b (y.2 0)
    let sub := idealSummaryNK R e a w8 (k ans) (save R h b (y.2 0)) (y.1, Fin.tail y.2)
    ⟨Fin.cons (some (b, ans)) sub.askIO, sub.payReq, sub.payOut⟩
  | _, _, .pay i k, h, y =>
    let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    let sub := idealSummaryNK R e a w8 (k (serialise o)) (publish h o) (Fin.tail y.1, y.2)
    ⟨sub.askIO, Fin.cons (some i) sub.payReq, Fin.cons (some o) sub.payOut⟩

theorem traceIdealNK_eq_of_summary_eq {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i)) :
    ∀ {n r : ℕ} (t : Client I V n r) (h : Store) (y₁ y₂ : CoinsForNK n r) (pDone : ℕ),
      idealSummaryNK R e a w8 t h y₁ = idealSummaryNK R e a w8 t h y₂ →
      traceIdealNK R e a w8 t h y₁ pDone = traceIdealNK R e a w8 t h y₂ pDone
  | _, _, .done _, _, _, _, _, _ => rfl
  | _, _, .ask b k, h, y₁, y₂, pDone, hsum => by
    have h0 : response R h b (y₁.2 0) = response R h b (y₂.2 0) := by
      have hio := congrFun (congrArg ExecSummaryNK.askIO hsum) 0
      simp only [idealSummaryNK, Fin.cons_zero, Option.some.injEq, Prod.mk.injEq] at hio
      exact hio.2
    have hsave : save R h b (y₁.2 0) = save R h b (y₂.2 0) := by
      unfold save
      rw [h0]
    have hsub_sum :
        idealSummaryNK R e a w8 (k (response R h b (y₂.2 0))) (save R h b (y₂.2 0)) (y₁.1, Fin.tail y₁.2) =
        idealSummaryNK R e a w8 (k (response R h b (y₂.2 0))) (save R h b (y₂.2 0)) (y₂.1, Fin.tail y₂.2) := by
      simp only [idealSummaryNK, h0, hsave, ExecSummaryNK.mk.injEq] at hsum
      obtain ⟨hio, hpr, hpo⟩ := hsum
      have hio' := congrArg Fin.tail hio
      simp only [Fin.tail_cons] at hio'
      cases h1 : idealSummaryNK R e a w8 (k (response R h b (y₂.2 0))) (save R h b (y₂.2 0)) (y₁.1, Fin.tail y₁.2)
      cases h2 : idealSummaryNK R e a w8 (k (response R h b (y₂.2 0))) (save R h b (y₂.2 0)) (y₂.1, Fin.tail y₂.2)
      rw [h1, h2] at hio' hpr hpo
      simp only [ExecSummaryNK.mk.injEq]
      exact ⟨hio', hpr, hpo⟩
    simp only [traceIdealNK, h0, hsave]
    rw [traceIdealNK_eq_of_summary_eq R e a w8 (k (response R h b (y₂.2 0))) (save R h b (y₂.2 0))
      (y₁.1, Fin.tail y₁.2) (y₂.1, Fin.tail y₂.2) pDone hsub_sum]
  | _, _, .pay i k, h, y₁, y₂, pDone, hsum => by
    have ho : report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₁.1 0) =
        report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0) := by
      have hpo := congrFun (congrArg ExecSummaryNK.payOut hsum) 0
      simp only [idealSummaryNK, Fin.cons_zero, Option.some.injEq] at hpo
      exact hpo
    have hsub_sum :
        idealSummaryNK R e a w8
          (k (serialise (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0))))
          (publish h (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0)))
          (Fin.tail y₁.1, y₁.2) =
        idealSummaryNK R e a w8
          (k (serialise (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0))))
          (publish h (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0)))
          (Fin.tail y₂.1, y₂.2) := by
      simp only [idealSummaryNK, ho, ExecSummaryNK.mk.injEq] at hsum
      obtain ⟨hio, hpr, hpo⟩ := hsum
      have hpr' := congrArg Fin.tail hpr
      have hpo' := congrArg Fin.tail hpo
      simp only [Fin.tail_cons] at hpr' hpo'
      cases h1 : idealSummaryNK R e a w8
          (k (serialise (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0))))
          (publish h (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0)))
          (Fin.tail y₁.1, y₁.2)
      cases h2 : idealSummaryNK R e a w8
          (k (serialise (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0))))
          (publish h (report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0)))
          (Fin.tail y₂.1, y₂.2)
      rw [h1, h2] at hio hpr' hpo'
      simp only [ExecSummaryNK.mk.injEq]
      exact ⟨hio, hpr', hpo'⟩
    simp only [traceIdealNK, ho]
    rw [traceIdealNK_eq_of_summary_eq R e a w8 _ _ (Fin.tail y₁.1, y₁.2) (Fin.tail y₂.1, y₂.2) (pDone + 1) hsub_sum]

/-- **Injectivity of `swapCoinsNK` on `GoodIdealNK`**: if a real summary function `realSum`
agrees with `idealSummaryNK` under `swapCoinsNK` on `GoodIdealNK`, then `swapCoinsNK` is
injective on `GoodIdealNK`. -/
theorem swapCoinsNK_inj {I V : Type} {n r : ℕ}
    (U : Finset Bytes) (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (w8 : ∀ i, Witness8NK (statement (family i))) (t : Client I V n r)
    (lk : I → AllWords → Event → Option Bytes)
    (hc : LeafKeyContractNK U e family w8 t lk)
    (realSum : CoinsForNK n r → ExecSummaryNK I n r)
    (hcoupl : ∀ y, GoodIdealNK U e family w8 t y →
      realSum (swapCoinsNK U e family w8 t lk y) = idealSummaryNK U e (statement ∘ family) w8 t start y)
    {y₁ y₂ : CoinsForNK n r}
    (hg₁ : GoodIdealNK U e family w8 t y₁) (hg₂ : GoodIdealNK U e family w8 t y₂)
    (hphi : swapCoinsNK U e family w8 t lk y₁ = swapCoinsNK U e family w8 t lk y₂) :
    y₁ = y₂ := by
  let φ := swapCoinsNK U e family w8 t lk
  have hsum : idealSummaryNK U e (statement ∘ family) w8 t start y₁ =
      idealSummaryNK U e (statement ∘ family) w8 t start y₂ :=
    (hcoupl y₁ hg₁).symm.trans ((congrArg realSum hphi).trans (hcoupl y₂ hg₂))
  have htr : traceIdealNK U e (statement ∘ family) w8 t start y₁ 0 =
      traceIdealNK U e (statement ∘ family) w8 t start y₂ 0 :=
    traceIdealNK_eq_of_summary_eq U e (statement ∘ family) w8 t start y₁ y₂ 0 hsum
  have his_iff : ∀ j m ev,
      IsSwapNK U e family w8 t lk y₁ j m ev ↔ IsSwapNK U e family w8 t lk y₂ j m ev := by
    intro j m ev
    have hagr₁ := swapCoinsNK_deepAgreeNK U e family w8 t lk (y := y₁) m
    have hagr₂ := swapCoinsNK_deepAgreeNK U e family w8 t lk (y := y₂) m
    have hphi_m : (φ y₁).1 m = (φ y₂).1 m := congrFun (congrArg Prod.fst hphi) m
    have hinj₁ : Function.Injective (y₁.1 m) := fun s₁ s₂ heq => by
      by_contra hns; exact hg₁.1 ⟨m, m, s₁, s₂, fun h => hns (Prod.mk.inj h).2, heq⟩
    have hinj₂ : Function.Injective (y₂.1 m) := fun s₁ s₂ heq => by
      by_contra hns; exact hg₂.1 ⟨m, m, s₁, s₂, fun h => hns (Prod.mk.inj h).2, heq⟩
    have hinj_p1 : Function.Injective ((φ y₁).1 m) := fun s₁ s₂ heq =>
      (Prod.mk.inj (swapCoinsNK_inj_all U e family w8 t lk hc hg₁ m m s₁ s₂ heq)).2
    have hdl_iff : isDeepLeafNK e (y₁.1 m) ev ↔ isDeepLeafNK e (y₂.1 m) ev :=
      (deepAgreeNK_isDeepLeafNK hagr₁ ev).trans
        (by rw [hphi_m]; exact (deepAgreeNK_isDeepLeafNK hagr₂ ev).symm)
    have hlk_eq : ∀ idx, isDeepLeafNK e (y₁.1 m) ev →
        lk idx (y₁.1 m) ev = lk idx (y₂.1 m) ev := fun idx hdl₁ => by
      have h1 := hc.lk_deepAgreeNK idx (y₁.1 m) ((φ y₁).1 m) ev hagr₁ hinj₁ hinj_p1 hdl₁
      have h2 := hc.lk_deepAgreeNK idx (y₂.1 m) ((φ y₂).1 m) ev hagr₂ hinj₂
        (by rw [← hphi_m]; exact hinj_p1) (hdl_iff.mp hdl₁)
      rw [h1, hphi_m, ← h2]
    unfold IsSwapNK
    rw [htr]
    constructor
    · rintro ⟨b, idx, h1, h2, h3, h4, h5, h6⟩
      exact ⟨b, idx, h1, h2, h3, h4, hdl_iff.mp h5, (hlk_eq idx h5).symm.trans h6⟩
    · rintro ⟨b, idx, h1, h2, h3, h4, h5, h6⟩
      have h5' := hdl_iff.mpr h5
      exact ⟨b, idx, h1, h2, h3, h4, h5', (hlk_eq idx h5').trans h6⟩
  apply Prod.ext
  · funext m s
    by_cases h1 : ∃ j ev, IsSwapNK U e family w8 t lk y₁ j m ev ∧ Online.slot ev = s
    · obtain ⟨j, ev, hs₁, rfl⟩ := h1
      have hs₂ := (his_iff j m ev).mp hs₁
      have h2 := swapCoinsNK_ask_of_swap U e family w8 t lk hc hg₁.1 hs₁
      have h3 := swapCoinsNK_ask_of_swap U e family w8 t lk hc hg₂.1 hs₂
      have hp2 := congrFun (congrArg Prod.snd hphi) j
      exact h2.symm.trans (hp2.trans h3)
    · have h2 : ¬ ∃ j ev, IsSwapNK U e family w8 t lk y₂ j m ev ∧ Online.slot ev = s := by
        rintro ⟨j, ev, hs₂, hslot⟩; exact h1 ⟨j, ev, (his_iff j m ev).mpr hs₂, hslot⟩
      have he1 := swapCoinsNK_word_of_not_swap U e family w8 t lk h1
      have he2 := swapCoinsNK_word_of_not_swap U e family w8 t lk h2
      have hp1 := congrFun (congrFun (congrArg Prod.fst hphi) m) s
      exact he1.symm.trans (hp1.trans he2)
  · funext j
    by_cases h1 : ∃ m ev, IsSwapNK U e family w8 t lk y₁ j m ev
    · obtain ⟨m, ev, hs₁⟩ := h1
      have hs₂ := (his_iff j m ev).mp hs₁
      have h2 := swapCoinsNK_word_of_swap U e family w8 t lk hc hg₁.1 hs₁
      have h3 := swapCoinsNK_word_of_swap U e family w8 t lk hc hg₂.1 hs₂
      have hp1 := congrFun (congrFun (congrArg Prod.fst hphi) m) (Online.slot ev)
      exact h2.symm.trans (hp1.trans h3)
    · have h2 : ¬ ∃ m ev, IsSwapNK U e family w8 t lk y₂ j m ev := by
        rintro ⟨m, ev, hs₂⟩; exact h1 ⟨m, ev, (his_iff j m ev).mpr hs₂⟩
      have he1 := swapCoinsNK_ask_of_not_swap U e family w8 t lk h1
      have he2 := swapCoinsNK_ask_of_not_swap U e family w8 t lk h2
      have hp2 := congrFun (congrArg Prod.snd hphi) j
      exact he1.symm.trans (hp2.trans he2)

/-! ## 3. Observable NK frontier hybrid (`observableFrontierNK`) via `matchTapesNK` and `ChangesNK` -/

/-- **NK frontier hybrid coupling theorem (`observableFrontierNK`)**:
if `realExec` matches `execIdeal8NK` up to `ChangesNK` shifts along `swapCoinsNK` on every
`GoodIdealNK` tape and `swapCoinsNK` is injective on `GoodIdealNK`, then:
1. `(uniformOfFintype (CoinsForNK n r)).bind realExec` is within `chance μ (¬ GoodIdealNK)`
   of `ideal8CampaignNK`;
2. Composing with `view8_close_interact12NK`, it is within `samplingNK n + chance μ (¬ GoodIdealNK)`
   of the witness-independent NK simulator `interact12NK`. -/
theorem observableFrontierNK {I V : Type} {n r : ℕ}
    (U : Finset Bytes) (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (w8 : ∀ i, Witness8NK (statement (family i))) (t : Client I V n r)
    (lk : I → AllWords → Event → Option Bytes)
    (realExec : CoinsForNK n r → PMF V)
    (hinj : ∀ y₁ y₂, GoodIdealNK U e family w8 t y₁ → GoodIdealNK U e family w8 t y₂ →
      swapCoinsNK U e family w8 t lk y₁ = swapCoinsNK U e family w8 t lk y₂ → y₁ = y₂)
    (hshifts : ∀ y, GoodIdealNK U e family w8 t y →
      ChangesNK (execIdeal8NK U e (statement ∘ family) w8 t start y)
        (realExec (swapCoinsNK U e family w8 t lk y))) :
    let μ := V2.ZK3.uniformOfFintype (CoinsForNK n r)
    let badChance := V2.ZK3.Honest.chance μ (fun y => ¬ GoodIdealNK U e family w8 t y)
    V2.ZK3.Close (μ.bind realExec)
      (ideal8CampaignNK U e (statement ∘ family) w8 t start) badChance ∧
    V2.ZK3.Close (μ.bind realExec)
      (interact12NK U e (statement ∘ family) t start) (samplingNK n + badChance) := by
  intro μ badChance
  have h1 : V2.ZK3.Close
      (μ.bind (execIdeal8NK U e (statement ∘ family) w8 t start))
      (μ.bind realExec) badChance :=
    matchTapesNK (execIdeal8NK U e (statement ∘ family) w8 t start) realExec
      (swapCoinsNK U e family w8 t lk) (fun y => ¬ GoodIdealNK U e family w8 t y) badChance
      (fun y₁ y₂ h₁ h₂ hEq => hinj y₁ y₂ (not_not.mp h₁) (not_not.mp h₂) hEq)
      (fun y hy => equal_nk (hshifts y (not_not.mp hy)))
      le_rfl
  rw [ideal8CampaignNK_eq_bind U e (statement ∘ family) w8 t start] at h1
  have hsym : V2.ZK3.Close (μ.bind realExec)
      (ideal8CampaignNK U e (statement ∘ family) w8 t start) badChance :=
    fun k => by rw [abs_sub_comm]; exact h1 k
  refine ⟨hsym, ?_⟩
  have h2 := view8_close_interact12NK U e (statement ∘ family) w8 t start
  simpa only [add_comm] using hsym.trans h2

#print axioms swapCoinsNK_word_of_swap
#print axioms swapCoinsNK_ask_of_swap
#print axioms swapCoinsNK_inj_all
#print axioms traceIdealNK_eq_of_summary_eq
#print axioms swapCoinsNK_inj
#print axioms observableFrontierNK

end V2.NKWallet.Join.RenderHybridNK
