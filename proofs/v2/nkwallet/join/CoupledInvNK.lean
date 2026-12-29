import nkwallet.join.ReplayDeepNK
import nkwallet.join.RenderHybridNK
import B12P13Origin

/-!
# NK Coupled Store Invariants and `LeafKeyContractNK` (`CoupledInvNK`)
-/

noncomputable section
namespace V2.NKWallet.Join.CoupledInvNK

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment.NKCopy
open V2.Sound.IOP.Payment (baseNK)
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5 V2.ZK5.Concrete
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK3.Campaign.Seeded.Online.Wire.TrialHash (aligned fields capKey sameCircle salts whenTree openSlot agreeTo enabledPast allReady found enabledAll alwaysOpen markSize)
open V2.Coupling.NK.R3.Stop12
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK
open V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.MatchNK
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK
open V2.NKWallet.Join.ReplayJoinNK (execRealNK integratedNK integratedNK_eq_bind runPaymentNK replaySlotsNK wholeAtNK wholeNK activeNK stableNK)
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.RenderInjectNK
open V2.NKWallet.Join.RenderFrontierNK V2.NKWallet.Join.RenderHybridNK V2.NKWallet.Join.ReplayDeepNK
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node" => V2.ZK5.Honest.Trial.Domain.node
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

attribute [local irreducible] report8NK renderPaymentNK realArithNK realFamilyNK
  V2.ZK5.Concrete.column V2.ZK3.Concrete.column blocksNK correctedNK

def reqOf {I : Type} (family : I → PublicPayment) (arith : I → Online.Arithmetic) (i : I) : Request :=
  ⟨(statement (family i)).bytes, arith i⟩

def instantiateNK {I V : Type} (req : I → Request) :
    {n r : ℕ} → Client I V n r → Calls V n r
  | _, _, .done v => .done v
  | _, _, .ask b k => .ask b fun d => instantiateNK req (k d)
  | _, _, .pay i k => .pay (req i) fun o => instantiateNK req (k (Wire.serialise o))

def lkOf {I : Type} (U : Finset Bytes) (e : Fin orderF ≃ F) (family : I → PublicPayment)
    (arith : I → Online.Arithmetic) (idx : I) (x : AllWords) (ev : Event) : Option Bytes :=
  leafKeyOfNK U e (reqOf family arith idx) x ev

def realSummaryNK {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F) (req : I → Request) :
    {n r : ℕ} → Client I V n r → Store → CoinsForNK n r → ExecSummaryNK I n r
  | _, _, .done _, _, _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩
  | _, _, .ask b k, h, x =>
    let ans := response R h b (x.2 0)
    let sub := realSummaryNK R e req (k ans) (save R h b (x.2 0)) (x.1, Fin.tail x.2)
    ⟨Fin.cons (some (b, ans)) sub.askIO, sub.payReq, sub.payOut⟩
  | _, _, .pay i k, h, x =>
    let z := runPaymentNK R e (req i) h (x.1 0)
    let sub := realSummaryNK R e req (k (Wire.serialise z.1)) z.2 (Fin.tail x.1, x.2)
    ⟨sub.askIO, Fin.cons (some i) sub.payReq, Fin.cons (some z.1) sub.payOut⟩

section TraceNK
variable {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)
  (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i))

theorem traceIdealNK_mono {n r : ℕ} (t : Client I V n r) (h0 : Store) (y : CoinsForNK n r) (pDone : ℕ) :
    let tr := traceIdealNK R e a w8 t h0 y pDone
    (∀ j : Fin r, tr.askKey j ≠ none → ∀ k ∈ R, ∀ d, h0 k = some d → tr.askStore j k = some d) ∧
    (∀ m : Fin n, tr.payReq m ≠ none → ∀ k ∈ R, ∀ d, h0 k = some d → tr.payStore m k = some d) ∧
    (∀ j : Fin r, tr.askKey j ≠ none → pDone ≤ tr.askPay j) := by
  induction t generalizing h0 pDone with
  | done v =>
    refine ⟨fun _ h => False.elim (h rfl),fun _ h => False.elim (h rfl),fun _ h => False.elim (h rfl)⟩
  | ask b k ih =>
    have hsub := ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
    refine ⟨?_,?_,?_⟩
    · intro j hj key hmem d hk
      refine Fin.cases ?_ ?_ j hj
      · intro _; exact hk
      · intro j' hj'
        exact hsub.1 j' hj' key hmem d (save_mono R h0 b (y.2 0) key d hmem hk)
    · intro m hm key hmem d hk
      exact hsub.2.1 m hm key hmem d (save_mono R h0 b (y.2 0) key d hmem hk)
    · intro j hj
      refine Fin.cases ?_ ?_ j hj
      · intro _; exact le_rfl
      · intro j' hj'; exact hsub.2.2 j' hj'
  | pay i k ih =>
    let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    have hsub := ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)
    refine ⟨?_,?_,?_⟩
    · intro j hj key hmem d hk
      exact hsub.1 j hj key hmem d (publish_mono h0 o key d hk)
    · intro m hm key hmem d hk
      refine Fin.cases ?_ ?_ m hm
      · intro _; exact hk
      · intro m' hm'
        exact hsub.2.1 m' hm' key hmem d (publish_mono h0 o key d hk)
    · intro j hj
      have hle := hsub.2.2 j hj
      have heq : (traceIdealNK R e a w8 (.pay i k) h0 y pDone).askPay j =
          (traceIdealNK R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).askPay j := rfl
      rw [heq]; omega

theorem traceIdealNK_first_unique {n r : ℕ} (t : Client I V n r) (h0 : Store) (y : CoinsForNK n r) (pDone : ℕ) :
    ∀ j₁ j₂ : Fin r, ∀ k ∈ R,
      (traceIdealNK R e a w8 t h0 y pDone).askKey j₁ = some k →
      (traceIdealNK R e a w8 t h0 y pDone).askKey j₂ = some k →
      (traceIdealNK R e a w8 t h0 y pDone).askStore j₁ k = none →
      (traceIdealNK R e a w8 t h0 y pDone).askStore j₂ k = none → j₁ = j₂ := by
  induction t generalizing h0 pDone with
  | done v =>
    intro j₁ _ _ _ h1; simp only [traceIdealNK] at h1; cases h1
  | ask b k ih =>
    intro j₁ j₂ key hmem hk1 hk2 hs1 hs2
    refine Fin.cases ?_ ?_ j₁ hk1 hs1
    · intro hk1 hs1
      refine Fin.cases ?_ ?_ j₂ hk2 hs2
      · intro _ _; rfl
      · intro j₂' hk2' hs2'
        simp only [traceIdealNK,Fin.cons_zero,Fin.cons_succ] at hk1 hs1 hk2' hs2'
        have hkb : key = b := (Option.some.inj hk1).symm
        subst key
        have hsaved : save R h0 b (y.2 0) b = some (y.2 0) := by
          simp only [save,Function.update_self,Deferred.response,ite_eq_left hmem,hs1,Option.getD_none]
        have hmono := (traceIdealNK_mono R e a w8 (k (response R h0 b (y.2 0)))
          (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone).1 j₂' (by rw [hk2']; exact nofun) b hmem (y.2 0) hsaved
        rw [hmono] at hs2'; cases hs2'
    · intro j₁' hk1' hs1'
      refine Fin.cases ?_ ?_ j₂ hk2 hs2
      · intro hk2 hs2
        simp only [traceIdealNK,Fin.cons_zero,Fin.cons_succ] at hk1' hs1' hk2 hs2
        have hkb : key = b := (Option.some.inj hk2).symm
        subst key
        have hsaved : save R h0 b (y.2 0) b = some (y.2 0) := by
          simp only [save,Function.update_self,Deferred.response,ite_eq_left hmem,hs2,Option.getD_none]
        have hmono := (traceIdealNK_mono R e a w8 (k (response R h0 b (y.2 0)))
          (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone).1 j₁' (by rw [hk1']; exact nofun) b hmem (y.2 0) hsaved
        rw [hmono] at hs1'; cases hs1'
      · intro j₂' hk2' hs2'
        exact congrArg Fin.succ (ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
          j₁' j₂' key hmem hk1' hk2' hs1' hs2')
  | pay i k ih =>
    let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    exact ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)

theorem traceIdealNK_store_mem {n r : ℕ} (t : Client I V n r) (h0 : Store) (y : CoinsForNK n r) (pDone : ℕ) :
    let tr := traceIdealNK R e a w8 t h0 y pDone
    (∀ j : Fin r, tr.askKey j ≠ none → ∀ k ∈ R, ∀ d, tr.askStore j k = some d →
      h0 k = some d ∨
      (∃ j' : Fin r, j' < j ∧ tr.askKey j' = some k ∧ tr.askStore j' k = none ∧ y.2 j' = d) ∨
      (∃ m' : Fin n, pDone + m'.val < tr.askPay j ∧ tr.payReq m' ≠ none ∧
        ∃ ev, released (tr.payOut m') ev = some (k,d))) ∧
    (∀ m : Fin n, tr.payReq m ≠ none → ∀ k ∈ R, ∀ d, tr.payStore m k = some d →
      h0 k = some d ∨
      (∃ j' : Fin r, tr.askPay j' ≤ pDone + m.val ∧ tr.askKey j' = some k ∧
        tr.askStore j' k = none ∧ y.2 j' = d) ∨
      (∃ m' : Fin n, m' < m ∧ tr.payReq m' ≠ none ∧
        ∃ ev, released (tr.payOut m') ev = some (k,d))) := by
  induction t generalizing h0 pDone with
  | done v =>
    exact ⟨fun _ h => False.elim (h rfl),fun _ h => False.elim (h rfl)⟩
  | ask b k ih =>
    have hsub := ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
    refine ⟨?_,?_⟩
    · intro j hj key hmem d hs
      refine Fin.cases ?_ ?_ j hj hs
      · intro _ hs; exact Or.inl hs
      · intro j' hj' hs'
        rcases hsub.1 j' hj' key hmem d hs' with h1 | ⟨j₀,hlt,hk0,hs0,hd0⟩ | ⟨m',hlt,hm',ev,hrel⟩
        · rcases save_mem R h0 b (y.2 0) key d hmem h1 with h0k | ⟨rfl,h0n,hd⟩
          · exact Or.inl h0k
          · exact Or.inr (Or.inl ⟨0,Fin.succ_pos j',rfl,h0n,hd⟩)
        · exact Or.inr (Or.inl ⟨j₀.succ,Fin.succ_lt_succ_iff.mpr hlt,hk0,hs0,hd0⟩)
        · exact Or.inr (Or.inr ⟨m',hlt,hm',ev,hrel⟩)
    · intro m hm key hmem d hs
      rcases hsub.2 m hm key hmem d hs with h1 | ⟨j₀,hle,hk0,hs0,hd0⟩ | ⟨m',hlt,hm',ev,hrel⟩
      · rcases save_mem R h0 b (y.2 0) key d hmem h1 with h0k | ⟨rfl,h0n,hd⟩
        · exact Or.inl h0k
        · exact Or.inr (Or.inl ⟨0,Nat.le_add_right _ _,rfl,h0n,hd⟩)
      · exact Or.inr (Or.inl ⟨j₀.succ,hle,hk0,hs0,hd0⟩)
      · exact Or.inr (Or.inr ⟨m',hlt,hm',ev,hrel⟩)
  | @pay n' r' i k ih =>
    let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    have hsub := ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)
    have hge := (traceIdealNK_mono R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).2.2
    have hpay_eq : ∀ j, (traceIdealNK R e a w8 (.pay i k) h0 y pDone).askPay j =
        (traceIdealNK R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).askPay j := fun _ => rfl
    refine ⟨?_,?_⟩
    · intro j hj key hmem d hs
      rcases hsub.1 j hj key hmem d hs with h1 | ⟨j₀,hlt,hk0,hs0,hd0⟩ | ⟨m',hlt,hm',ev,hrel⟩
      · rcases publish_mem h0 o key d h1 with h0k | ⟨_,ev,hrel⟩
        · exact Or.inl h0k
        · have hlt0 : pDone + (0 : Fin (n' + 1)).val <
              (traceIdealNK R e a w8 (.pay i k) h0 y pDone).askPay j := by
            have := hge j hj; rw [hpay_eq j]; simp only [Fin.val_zero,add_zero]; omega
          exact Or.inr (Or.inr ⟨(0 : Fin (n' + 1)),hlt0,by simp [traceIdealNK],ev,hrel⟩)
      · exact Or.inr (Or.inl ⟨j₀,hlt,hk0,hs0,hd0⟩)
      · exact Or.inr (Or.inr ⟨m'.succ,by rw [hpay_eq j]; simp only [Fin.val_succ]; omega,hm',ev,hrel⟩)
    · intro m hm key hmem d hs
      refine Fin.cases ?_ ?_ m hm hs
      · intro _ hs; exact Or.inl hs
      · intro m' hm' hs'
        rcases hsub.2 m' hm' key hmem d hs' with h1 | ⟨j₀,hle,hk0,hs0,hd0⟩ | ⟨m₀,hlt,hm0,ev,hrel⟩
        · rcases publish_mem h0 o key d h1 with h0k | ⟨_,ev,hrel⟩
          · exact Or.inl h0k
          · exact Or.inr (Or.inr ⟨(0 : Fin (n' + 1)),Fin.succ_pos m',by simp [traceIdealNK],ev,hrel⟩)
        · exact Or.inr (Or.inl ⟨j₀,by rw [hpay_eq j₀]; simp only [Fin.val_succ]; omega,hk0,hs0,hd0⟩)
        · exact Or.inr (Or.inr ⟨m₀.succ,Fin.succ_lt_succ_iff.mpr hlt,hm0,ev,hrel⟩)


end TraceNK

section LeafContractNK
variable {I V : Type} {n r : ℕ} (U : Finset Bytes) (e : Fin orderF ≃ F)
  (family : I → PublicPayment) (arith : I → Online.Arithmetic)
  (w8 : ∀ i, Witness8NK (statement (family i))) (t : Client I V n r)

theorem leafKeyContractNK (all : TrialHash.complete U) :
    LeafKeyContractNK U e family w8 t (lkOf U e family arith) where
  origin2_of_lk := fun idx x ev b hinj hdl hlk => by
    obtain ⟨i, trIdx, u, rfl, _⟩ := hdl
    exact (leafKeyOfNK_origin2 U e (reqOf family arith idx) x hinj all i trIdx u hlk).1
  lk_deepAgreeNK := fun idx x₁ x₂ ev hagr h1 h2 hdl => by
    obtain ⟨i, trIdx, u, rfl, _⟩ := hdl
    exact (replay_leafKey_eqNK U e (reqOf family arith idx) start start x₁ x₂ hagr h1 h2 all
      (deepClearNK_start e x₁) (deepClearNK_start e x₂)).2 i trIdx u
  unique_pay := fun {y} hB1 {j m₁ m₂ ev₁ ev₂} h₁ h₂ => by
    obtain ⟨b₁, idx₁, ha₁, _, _, _, hdl₁, hlk₁⟩ := h₁
    obtain ⟨b₂, idx₂, ha₂, _, _, _, hdl₂, hlk₂⟩ := h₂
    have hb : b₁ = b₂ := Option.some.inj (ha₁.symm.trans ha₂)
    subst hb
    obtain ⟨i₁, t₁, u₁, rfl, _⟩ := hdl₁
    obtain ⟨i₂, t₂, u₂, rfl, _⟩ := hdl₂
    have hinj₁ : Function.Injective (y.1 m₁) := fun s₁ s₂ heq => by
      by_contra hne; exact hB1 ⟨m₁, m₁, s₁, s₂, fun h => hne (Prod.mk.inj h).2, heq⟩
    have hinj₂ : Function.Injective (y.1 m₂) := fun s₁ s₂ heq => by
      by_contra hne; exact hB1 ⟨m₂, m₂, s₁, s₂, fun h => hne (Prod.mk.inj h).2, heq⟩
    have ho₁ := (leafKeyOfNK_origin2 U e (reqOf family arith idx₁) (y.1 m₁) hinj₁ all i₁ t₁ u₁ hlk₁).1
    have ho₂ := (leafKeyOfNK_origin2 U e (reqOf family arith idx₂) (y.1 m₂) hinj₂ all i₂ t₂ u₂ hlk₂).1
    simp only [origin2, treeAt, Equiv.symm_apply_apply] at ho₁ ho₂
    have hdig : y.1 m₁ (treeSlot ((i₁, t₁), .inl u₁)) = y.1 m₂ (treeSlot ((i₂, t₂), .inl u₂)) :=
      ho₁.2.symm.trans ho₂.2
    have heq : (m₁, treeSlot ((i₁, t₁), .inl u₁)) = (m₂, treeSlot ((i₂, t₂), .inl u₂)) := by
      by_contra hne
      exact hB1 ⟨m₁, m₂, treeSlot ((i₁, t₁), .inl u₁), treeSlot ((i₂, t₂), .inl u₂), hne, hdig⟩
    obtain ⟨rfl, hs⟩ := Prod.mk.inj heq
    have hts := treeSlot_injective hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hts).1
    obtain rfl := Sum.inl.inj (Prod.mk.inj hts).2
    exact ⟨rfl, rfl⟩
  unique_ask := fun {y} hB1 {j₁ j₂ m ev} h₁ h₂ => by
    obtain ⟨b₁, idx₁, ha₁, hs₁, _, hr₁, hdl₁, hlk₁⟩ := h₁
    obtain ⟨b₂, idx₂, ha₂, hs₂, _, hr₂, _, hlk₂⟩ := h₂
    obtain rfl := Option.some.inj (hr₁.symm.trans hr₂)
    obtain rfl := Option.some.inj (hlk₁.symm.trans hlk₂)
    obtain ⟨i₁, t₁, u₁, rfl, _⟩ := hdl₁
    have hinj : Function.Injective (y.1 m) := fun s₁ s₂ heq => by
      by_contra hne; exact hB1 ⟨m, m, s₁, s₂, fun h => hne (Prod.mk.inj h).2, heq⟩
    have hcap := (leafKeyOfNK_origin2 U e (reqOf family arith idx₁) (y.1 m) hinj all i₁ t₁ u₁ hlk₁).2
    exact traceIdealNK_first_unique U e (statement ∘ family) w8 t start y 0 j₁ j₂ b₁ (all b₁ hcap)
      ha₁ ha₂ hs₁ hs₂

theorem isSwapNK_origin2 (all : TrialHash.complete U)
    {y : CoinsForNK n r} (hB1 : ¬ B1NK y) {j : Fin r} {m : Fin n} {ev : Event}
    (hs : IsSwapNK U e family w8 t (lkOf U e family arith) y j m ev) :
    ∃ b, (traceIdealNK U e (statement ∘ family) w8 t start y 0).askKey j = some b ∧
      origin2 (y.1 m) b ev ∧
      (traceIdealNK U e (statement ∘ family) w8 t start y 0).askStore j b = none := by
  obtain ⟨b, idx, ha, hst, _, _, hdl, hlk⟩ := hs
  have hinj : Function.Injective (y.1 m) := fun s₁ s₂ heq => by
    by_contra hne; exact hB1 ⟨m, m, s₁, s₂, fun h => hne (Prod.mk.inj h).2, heq⟩
  exact ⟨b, ha, (leafKeyContractNK U e family arith w8 t all).origin2_of_lk idx (y.1 m) ev b hinj hdl hlk, hst⟩

end LeafContractNK

theorem traceIdealNK_askPay_mono {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsForNK n r) (pDone : ℕ) :
    ∀ j₁ j₂ : Fin r, j₁ ≤ j₂ →
      (traceIdealNK R e a w8 t h0 y pDone).askKey j₂ ≠ none →
      (traceIdealNK R e a w8 t h0 y pDone).askPay j₁ ≤
      (traceIdealNK R e a w8 t h0 y pDone).askPay j₂ := by
  induction t generalizing h0 pDone with
  | done v => intro _ _ _ h; exact False.elim (h rfl)
  | ask b k ih =>
    intro j₁ j₂ hle hj₂
    refine Fin.cases ?_ ?_ j₁ hle
    · intro _
      refine Fin.cases ?_ ?_ j₂ hj₂
      · intro _; exact le_rfl
      · intro j₂' hj₂'
        exact (traceIdealNK_mono R e a w8 (k (response R h0 b (y.2 0)))
          (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone).2.2 j₂' hj₂'
    · intro j₁' hle
      refine Fin.cases ?_ ?_ j₂ hle hj₂
      · intro hle _; exact False.elim (Nat.not_lt_zero j₁'.val hle)
      · intro j₂' hle' hj₂'
        exact ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
          j₁' j₂' (Fin.succ_le_succ_iff.mp hle') hj₂'
  | pay i k ih =>
    let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    exact ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)

theorem askPay_lt_imp_lt {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsForNK n r) (pDone : ℕ)
    {j₁ j₂ : Fin r} (hj₁ : (traceIdealNK R e a w8 t h0 y pDone).askKey j₁ ≠ none)
    (hlt : (traceIdealNK R e a w8 t h0 y pDone).askPay j₁ <
           (traceIdealNK R e a w8 t h0 y pDone).askPay j₂) : j₁ < j₂ := by
  by_contra hge
  have hle : j₂ ≤ j₁ := not_lt.mp hge
  have hmono := traceIdealNK_askPay_mono R e a w8 t h0 y pDone j₂ j₁ hle hj₁
  omega

/-- `report8` is invariant under changing deep-leaf output slots. -/
theorem deepBranch_collision_origin2 {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} {h₁ : Store}
    {k : Bytes} {ev₁ ev₂ : Event}
    (hb : deepBranchShapeNK e x₁ h₁ ev₁ k) (ho : origin2 x₂ k ev₂) :
    ∃ s₁ s₂ : Fin internal, x₁ s₁ = x₂ s₂ := by
  obtain ⟨i,t,q,rfl,_,_,dL,dR,rfl,hd⟩ := hb
  have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
  have hhd : (branch dL dR).head? = some 0x52 := rfl
  rcases ev₂ with ⟨t₂,v₂⟩ | ⟨i₂,m₂⟩
  · obtain ⟨a₂,rfl⟩ := vertex.surjective v₂
    rcases a₂ with u₂ | q₂
    · simp only [origin2,Equiv.symm_apply_apply] at ho; omega
    · simp only [origin2,Equiv.symm_apply_apply] at ho
      rcases hd with ⟨hL,_⟩ | ⟨hR,_⟩
      · exact ⟨Online.slot (treeAt i t (Forest.left q)),Online.slot (.inl (t₂,Forest.left q₂)),
          hL.symm.trans ((Exchange.pieces dL dR).1.symm.trans ho.2.2.1)⟩
      · exact ⟨Online.slot (treeAt i t (Forest.right q)),Online.slot (.inl (t₂,Forest.right q₂)),
          hR.symm.trans ((Exchange.pieces dL dR).2.symm.trans ho.2.2.2)⟩
  · obtain ⟨o₂,_,_,_,hne52,_⟩ := ho.1
    exact False.elim (hne52 hlen hhd)


section CoupledInvSec
variable {I V : Type} {n0 r0 : ℕ} (U : Finset Bytes) (e : Fin orderF ≃ F)
  (family : I → PublicPayment)
  (arith : I → Online.Arithmetic)
  (w8 : ∀ i, Witness8NK (statement (family i)))
  (t0 : Client I V n0 r0)

local notation "tr0" => traceIdealNK U e (statement ∘ family) w8 t0 start
local notation "φ0" => swapCoinsNK U e family w8 t0 (lkOf U e family arith)

theorem report8NK_eq_of_w8_eq {a : Online.Input} {e : Fin orderF ≃ F}
    {w₁ w₂ : Witness8NK a} (h : w₁ = w₂) (x : AllWords) :
    report8NK e (renderPaymentNK e a) w₁.D w₁.vt w₁.f x =
    report8NK e (renderPaymentNK e a) w₂.D w₂.vt w₂.f x := by
  subst h; rfl

def ExtraEntryNK (y0 : CoinsForNK n0 r0) (pDone : ℕ) (k : Bytes) (d : Digest) : Prop :=
  ∃ (m : Fin n0) (idx : I) (ev : Event),
    m.val < pDone ∧ (tr0 y0 0).payReq m = some idx ∧
    ((isDeepLeafNK e (y0.1 m) ev ∧
      leafKeyOfNK U e (reqOf family arith idx) (y0.1 m) ev = some k ∧
      d = (φ0 y0).1 m (Online.slot ev)) ∨
     (¬ isDeepLeafNK e (y0.1 m) ev ∧
      (∀ i_w q_w, wonAttemptNK e (y0.1 m) i_w →
        chooseSet ((byQuery (y0.1 m)).1 i_w).2.2.1.2 = some q_w → ¬ disclose i_w q_w ev) ∧
      attemptLiveNK e (y0.1 m) (attemptOf ev) ∧
      d = (φ0 y0).1 m (Online.slot ev) ∧
      (origin2 ((φ0 y0).1 m) k ev ∨
       ∃ (i : Fin 8) (trIdx : Fin 3) (qp : Parent),
         ev = treeAt i trIdx (vertex (.inr qp)) ∧ N / 2 - 1 ≤ qp.val ∧
         isDeepLeafNK e (y0.1 m) (treeAt i trIdx (Forest.left qp)) ∧
         ∃ dL dR : Digest, k = branch dL dR ∧
           ((dL = (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.left qp))) ∧
             (dR = (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.right qp))) ∨
              ∃ jR bR, (tr0 y0 0).askKey jR = some bR ∧ (tr0 y0 0).askStore jR bR = none ∧
                origin2 (y0.1 m) bR (treeAt i trIdx (Forest.right qp)) ∧ dR = y0.2 jR)) ∨
            (dR = (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.right qp))) ∧
             (dL = (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.left qp))) ∨
              ∃ jL bL, (tr0 y0 0).askKey jL = some bL ∧ (tr0 y0 0).askStore jL bL = none ∧
                origin2 (y0.1 m) bL (treeAt i trIdx (Forest.left qp)) ∧ dL = y0.2 jL))))))

/-- Coupled invariant between real store `hR` (on `φ0 y0`) and ideal store `hI` (on `y0`)
after `pDone` completed payments. -/
def RealStoreInvNK (y0 : CoinsForNK n0 r0) (pDone : ℕ) (hR hI : Store) : Prop :=
  (∀ k d, hI k = some d → hR k = some d) ∧
  (∀ k d, hI k = none → hR k = some d → ExtraEntryNK U e family arith w8 t0 y0 pDone k d) ∧
  (∀ (m : Fin n0) (idx : I) (ev : Event) (k : Bytes),
    m.val < pDone → (tr0 y0 0).payReq m = some idx →
    isDeepLeafNK e (y0.1 m) ev →
    leafKeyOfNK U e (reqOf family arith idx) (y0.1 m) ev = some k →
    (tr0 y0 0).payStore m k = none →
    hR k = some ((φ0 y0).1 m (Online.slot ev)))

/-- Any extra entry from an earlier payment `m < pDone` cannot collide with a non-deep key of
a later payment `m' ≥ pDone` (`m'.val ≥ pDone`). -/
theorem extra_no_origin2_later (all : TrialHash.complete U) {y0 : CoinsForNK n0 r0}
    (hg : GoodIdealNK U e family w8 t0 y0) {pDone : ℕ} {k : Bytes} {d : Digest}
    (hex : ExtraEntryNK U e family arith w8 t0 y0 pDone k d)
    {m' : Fin n0} (hm' : pDone ≤ m'.val) {ev' : Event}
    (ho' : origin2 ((φ0 y0).1 m') k ev') : False := by
  have hinj := swapCoinsNK_inj_all U e family w8 t0 (lkOf U e family arith) (leafKeyContractNK U e family arith w8 t0 all) hg
  have hB1NK := hg.1
  obtain ⟨m,idx,ev,hlt,_,hcase⟩ := hex
  have hne : m ≠ m' := fun heq => by subst heq; omega
  rcases hcase with ⟨hdl,hlk,_⟩ | ⟨_,_,_,_,hshape⟩
  · obtain ⟨i,trIdx,u,rfl,_⟩ := hdl
    have hinjm : Function.Injective (y0.1 m) := fun s₁ s₂ heq => by
      by_contra hns; exact hB1NK ⟨m,m,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
    have ho_m := (leafKeyOfNK_origin2 U e (reqOf family arith idx) (y0.1 m) hinjm all i trIdx u hlk).1
    have ho_m' : origin2 ((φ0 y0).1 m) k (treeAt i trIdx (vertex (.inl u))) := by
      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho_m ⊢
      refine ⟨ho_m.1,ho_m.2.trans ?_⟩
      exact swapCoinsNK_deepAgreeNK U e family w8 t0 (lkOf U e family arith) (y := y0) m (treeSlot ((i,trIdx),.inl u))
        (fun ev₀ ⟨i₀,t₀,u₀,heq,_⟩ hs => by subst heq; exact slot_ne_salt (i₀,t₀) (i,trIdx) (vertex (.inl u₀)) u hs)
    obtain ⟨s₁,s₂,hcol⟩ := origin2_collision ho_m' ho'
    exact hne (Prod.mk.inj (hinj m m' s₁ s₂ hcol)).1
  · rcases hshape with ho_m | ⟨i,trIdx,qp,rfl,_,_,dL,dR,rfl,hd⟩
    · obtain ⟨s₁,s₂,hcol⟩ := origin2_collision ho_m ho'
      exact hne (Prod.mk.inj (hinj m m' s₁ s₂ hcol)).1
    · have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
      have hhd : (branch dL dR).head? = some 0x52 := rfl
      rcases ev' with ⟨t₂,v₂⟩ | ⟨i₂,m₂⟩
      · obtain ⟨a₂,rfl⟩ := vertex.surjective v₂
        rcases a₂ with u₂ | q₂
        · simp only [origin2,Equiv.symm_apply_apply] at ho'; omega
        · simp only [origin2,Equiv.symm_apply_apply] at ho'
          rcases hd with ⟨hL,_⟩ | ⟨hR,_⟩
          · have hcol : (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.left qp))) =
                (φ0 y0).1 m' (Online.slot (.inl (t₂,Forest.left q₂))) :=
              hL.symm.trans ((Exchange.pieces dL dR).1.symm.trans ho'.2.2.1)
            exact hne (Prod.mk.inj (hinj m m' _ _ hcol)).1
          · have hcol : (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.right qp))) =
                (φ0 y0).1 m' (Online.slot (.inl (t₂,Forest.right q₂))) :=
              hR.symm.trans ((Exchange.pieces dL dR).2.symm.trans ho'.2.2.2)
            exact hne (Prod.mk.inj (hinj m m' _ _ hcol)).1
      · obtain ⟨o₂,_,_,_,hne52,_⟩ := ho'.1
        exact hne52 hlen hhd

/-- Any extra entry from an earlier payment `m < pDone` cannot match a branch key whose half
equals a word of a later payment `m' ≥ pDone`. -/
theorem extra_no_branch_half_later (all : TrialHash.complete U) {y0 : CoinsForNK n0 r0}
    (hg : GoodIdealNK U e family w8 t0 y0) {pDone : ℕ} {dL dR : Digest} {d : Digest}
    (hex : ExtraEntryNK U e family arith w8 t0 y0 pDone (branch dL dR) d)
    {m' : Fin n0} (hm' : pDone ≤ m'.val) {s' : Fin internal}
    (hhalf : dL = (φ0 y0).1 m' s' ∨ dR = (φ0 y0).1 m' s')
    (hother : ∀ m : Fin n0, m.val < pDone → ∀ j b i t u,
      (tr0 y0 0).askKey j = some b → (tr0 y0 0).askStore j b = none →
      isDeepLeafNK e (y0.1 m) (treeAt i t (vertex (.inl u))) →
      origin2 (y0.1 m) b (treeAt i t (vertex (.inl u))) →
      y0.2 j ≠ (φ0 y0).1 m' s') : False := by
  have hinj := swapCoinsNK_inj_all U e family w8 t0 (lkOf U e family arith) (leafKeyContractNK U e family arith w8 t0 all) hg
  have hB1NK := hg.1
  obtain ⟨m,idx,ev,hlt,_,hcase⟩ := hex
  have hne : m ≠ m' := fun heq => by subst heq; omega
  have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
  have hhd : (branch dL dR).head? = some 0x52 := rfl
  rcases hcase with ⟨hdl,hlk,_⟩ | ⟨_,_,_,_,hshape⟩
  · obtain ⟨i,trIdx,u,rfl,_⟩ := hdl
    have hinjm : Function.Injective (y0.1 m) := fun s₁ s₂ heq => by
      by_contra hns; exact hB1NK ⟨m,m,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
    have ho := (leafKeyOfNK_origin2 U e (reqOf family arith idx) (y0.1 m) hinjm all i trIdx u hlk).1
    simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho; omega
  · rcases hshape with ho_m | ⟨i,trIdx,qp,rfl,hq,hdeepL,dL',dR',heq_br,hd⟩
    · rcases ev with ⟨t,v⟩ | ⟨i,k⟩
      · obtain ⟨a,rfl⟩ := vertex.surjective v
        rcases a with u | qp
        · simp only [origin2,Equiv.symm_apply_apply] at ho_m; omega
        · simp only [origin2,Equiv.symm_apply_apply] at ho_m
          rcases hhalf with h1 | h2
          · have hcol := ((Exchange.pieces dL dR).1.symm.trans ho_m.2.2.1).symm.trans h1
            exact hne (Prod.mk.inj (hinj m m' _ _ hcol)).1
          · have hcol := ((Exchange.pieces dL dR).2.symm.trans ho_m.2.2.2).symm.trans h2
            exact hne (Prod.mk.inj (hinj m m' _ _ hcol)).1
      · obtain ⟨_,_,_,_,hne52,_⟩ := ho_m.1; exact hne52 hlen hhd
    · obtain ⟨rfl,rfl⟩ := (branch_eq_iff dL dR dL' dR').mp heq_br
      have hdeepR := (left_right_deep_iff_NK e (y0.1 m) i trIdx qp).mp hdeepL
      rcases hd with ⟨hL,hR | ⟨jR,bR,haR,hsR,hoR,rfl⟩⟩ | ⟨hR,hL | ⟨jL,bL,haL,hsL,hoL,rfl⟩⟩
      · rcases hhalf with h1 | h2
        · exact hne (Prod.mk.inj (hinj m m' _ _ (hL.symm.trans h1))).1
        · exact hne (Prod.mk.inj (hinj m m' _ _ (hR.symm.trans h2))).1
      · rcases hhalf with h1 | h2
        · exact hne (Prod.mk.inj (hinj m m' _ _ (hL.symm.trans h1))).1
        · obtain ⟨iR,tR,uR,heqR,hndR⟩ := hdeepR
          rw [heqR] at hoR
          exact hother m hlt jR bR iR tR uR haR hsR ⟨iR,tR,uR,rfl,hndR⟩ hoR h2
      · rcases hhalf with h1 | h2
        · exact hne (Prod.mk.inj (hinj m m' _ _ (hL.symm.trans h1))).1
        · exact hne (Prod.mk.inj (hinj m m' _ _ (hR.symm.trans h2))).1
      · rcases hhalf with h1 | h2
        · obtain ⟨iL,tL,uL,heqL,hndL⟩ := hdeepL
          rw [heqL] at hoL
          exact hother m hlt jL bL iL tL uL haL hsL ⟨iL,tL,uL,rfl,hndL⟩ hoL h1
        · exact hne (Prod.mk.inj (hinj m m' _ _ (hR.symm.trans h2))).1


end CoupledInvSec

#print axioms leafKeyContractNK
#print axioms extra_no_branch_half_later

end V2.NKWallet.Join.CoupledInvNK
