import Priv.P14.Inject

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open Attempted
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node" => Trial.Domain.node
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace Joint
open TrialHash Sound.RO.Exchange.Strict.Sequential Concrete Concrete.Fibre

/-! ### Ideal execution trace, frontier bad events, and deep-leaf swap map `φ` -/

/-- Full deterministic trace of an ideal (`report8`) execution of a client `t`. -/
structure IdealTrace (I : Type) (n r : ℕ) where
  askKey   : Fin r → Option Bytes
  askStore : Fin r → Store
  askPay   : Fin r → ℕ
  payReq   : Fin n → Option I
  payStore : Fin n → Store
  payOut   : Fin n → Outcome

section Trace
variable {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)
  (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))

def traceIdeal : {n r : ℕ} → Client I V n r → Store → CoinsFor n r → ℕ → IdealTrace I n r
  | _,_,.done _,_,_,_ =>
    ⟨fun _ => none,fun _ => start,fun _ => 0,fun _ => none,fun _ => start,fun _ => .failedSeed⟩
  | _,_,.ask b k,h,y,pDone =>
    let ans := response R h b (y.2 0)
    let sub := traceIdeal (k ans) (save R h b (y.2 0)) (y.1,Fin.tail y.2) pDone
    ⟨Fin.cons (some b) sub.askKey,
     Fin.cons h sub.askStore,
     Fin.cons pDone sub.askPay,
     sub.payReq,sub.payStore,sub.payOut⟩
  | _,_,.pay i k,h,y,pDone =>
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
    let sub := traceIdeal (k (serialise o)) (publish h o) (Fin.tail y.1,y.2) (pDone + 1)
    ⟨sub.askKey,sub.askStore,sub.askPay,
     Fin.cons (some i) sub.payReq,
     Fin.cons h sub.payStore,
     Fin.cons o sub.payOut⟩

theorem save_mono (h : Store) (b : Bytes) (z : Digest) (k : Bytes) (d : Digest)
    (hmem : k ∈ R) (hk : h k = some d) : save R h b z k = some d := by
  unfold save
  by_cases hkb : k = b
  · subst k
    simp only [Function.update_self,Deferred.response,if_pos hmem,hk,Option.getD_some]
  · rw [Function.update_of_ne hkb]; exact hk

theorem save_mem (h : Store) (b : Bytes) (z : Digest) (k : Bytes) (d : Digest)
    (hmem : k ∈ R) (hs : save R h b z k = some d) :
    h k = some d ∨ (k = b ∧ h b = none ∧ z = d) := by
  unfold save at hs
  by_cases hkb : k = b
  · subst k
    rw [Function.update_self] at hs
    simp only [Deferred.response,if_pos hmem] at hs
    cases hh : h b with
    | none =>
      rw [hh,Option.getD_none] at hs
      exact Or.inr ⟨rfl,rfl,Option.some.inj hs⟩
    | some d' =>
      rw [hh,Option.getD_some] at hs
      exact Or.inl hs
  · rw [Function.update_of_ne hkb] at hs; exact Or.inl hs

theorem publish_mono (h : Store) (o : Outcome) (k : Bytes) (d : Digest)
    (hk : h k = some d) : publish h o k = some d := by
  unfold publish
  simp only [hk,Option.isSome_some,ite_true]

theorem publish_mem (h : Store) (o : Outcome) (k : Bytes) (d : Digest)
    (hp : publish h o k = some d) :
    h k = some d ∨ (h k = none ∧ ∃ ev, released o ev = some (k,d)) := by
  unfold publish at hp
  by_cases hm : (h k).isSome
  · rw [if_pos hm] at hp; exact Or.inl hp
  · rw [if_neg hm] at hp
    have hn : h k = none := Option.not_isSome_iff_eq_none.mp hm
    by_cases hit : ∃ z, ∃ ev, released o ev = some (k,z)
    · rw [dif_pos hit] at hp
      obtain rfl := Option.some.inj hp
      exact Or.inr ⟨hn,hit.choose_spec⟩
    · rw [dif_neg hit] at hp; cases hp

theorem traceIdeal_mono {n r : ℕ} (t : Client I V n r) (h0 : Store) (y : CoinsFor n r) (pDone : ℕ) :
    let tr := traceIdeal R e a w8 t h0 y pDone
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
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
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
      have heq : (traceIdeal R e a w8 (.pay i k) h0 y pDone).askPay j =
          (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).askPay j := rfl
      rw [heq]; omega

theorem traceIdeal_first_unique {n r : ℕ} (t : Client I V n r) (h0 : Store) (y : CoinsFor n r) (pDone : ℕ) :
    ∀ j₁ j₂ : Fin r, ∀ k ∈ R,
      (traceIdeal R e a w8 t h0 y pDone).askKey j₁ = some k →
      (traceIdeal R e a w8 t h0 y pDone).askKey j₂ = some k →
      (traceIdeal R e a w8 t h0 y pDone).askStore j₁ k = none →
      (traceIdeal R e a w8 t h0 y pDone).askStore j₂ k = none → j₁ = j₂ := by
  induction t generalizing h0 pDone with
  | done v =>
    intro j₁ _ _ _ h1; simp only [traceIdeal] at h1; cases h1
  | ask b k ih =>
    intro j₁ j₂ key hmem hk1 hk2 hs1 hs2
    refine Fin.cases ?_ ?_ j₁ hk1 hs1
    · intro hk1 hs1
      refine Fin.cases ?_ ?_ j₂ hk2 hs2
      · intro _ _; rfl
      · intro j₂' hk2' hs2'
        simp only [traceIdeal,Fin.cons_zero,Fin.cons_succ] at hk1 hs1 hk2' hs2'
        have hkb : key = b := (Option.some.inj hk1).symm
        subst key
        have hsaved : save R h0 b (y.2 0) b = some (y.2 0) := by
          simp only [save,Function.update_self,Deferred.response,if_pos hmem,hs1,Option.getD_none]
        have hmono := (traceIdeal_mono R e a w8 (k (response R h0 b (y.2 0)))
          (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone).1 j₂' (by rw [hk2']; exact nofun) b hmem (y.2 0) hsaved
        rw [hmono] at hs2'; cases hs2'
    · intro j₁' hk1' hs1'
      refine Fin.cases ?_ ?_ j₂ hk2 hs2
      · intro hk2 hs2
        simp only [traceIdeal,Fin.cons_zero,Fin.cons_succ] at hk1' hs1' hk2 hs2
        have hkb : key = b := (Option.some.inj hk2).symm
        subst key
        have hsaved : save R h0 b (y.2 0) b = some (y.2 0) := by
          simp only [save,Function.update_self,Deferred.response,if_pos hmem,hs2,Option.getD_none]
        have hmono := (traceIdeal_mono R e a w8 (k (response R h0 b (y.2 0)))
          (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone).1 j₁' (by rw [hk1']; exact nofun) b hmem (y.2 0) hsaved
        rw [hmono] at hs1'; cases hs1'
      · intro j₂' hk2' hs2'
        exact congrArg Fin.succ (ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
          j₁' j₂' key hmem hk1' hk2' hs1' hs2')
  | pay i k ih =>
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
    exact ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)

theorem traceIdeal_store_mem {n r : ℕ} (t : Client I V n r) (h0 : Store) (y : CoinsFor n r) (pDone : ℕ) :
    let tr := traceIdeal R e a w8 t h0 y pDone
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
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
    have hsub := ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)
    have hge := (traceIdeal_mono R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).2.2
    have hpay_eq : ∀ j, (traceIdeal R e a w8 (.pay i k) h0 y pDone).askPay j =
        (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).askPay j := fun _ => rfl
    refine ⟨?_,?_⟩
    · intro j hj key hmem d hs
      rcases hsub.1 j hj key hmem d hs with h1 | ⟨j₀,hlt,hk0,hs0,hd0⟩ | ⟨m',hlt,hm',ev,hrel⟩
      · rcases publish_mem h0 o key d h1 with h0k | ⟨_,ev,hrel⟩
        · exact Or.inl h0k
        · have hlt0 : pDone + (0 : Fin (n' + 1)).val <
              (traceIdeal R e a w8 (.pay i k) h0 y pDone).askPay j := by
            have := hge j hj; rw [hpay_eq j]; simp only [Fin.val_zero,add_zero]; omega
          exact Or.inr (Or.inr ⟨(0 : Fin (n' + 1)),hlt0,by simp [traceIdeal],ev,hrel⟩)
      · exact Or.inr (Or.inl ⟨j₀,hlt,hk0,hs0,hd0⟩)
      · exact Or.inr (Or.inr ⟨m'.succ,by rw [hpay_eq j]; simp only [Fin.val_succ]; omega,hm',ev,hrel⟩)
    · intro m hm key hmem d hs
      refine Fin.cases ?_ ?_ m hm hs
      · intro _ hs; exact Or.inl hs
      · intro m' hm' hs'
        rcases hsub.2 m' hm' key hmem d hs' with h1 | ⟨j₀,hle,hk0,hs0,hd0⟩ | ⟨m₀,hlt,hm0,ev,hrel⟩
        · rcases publish_mem h0 o key d h1 with h0k | ⟨_,ev,hrel⟩
          · exact Or.inl h0k
          · exact Or.inr (Or.inr ⟨(0 : Fin (n' + 1)),Fin.succ_pos m',by simp [traceIdeal],ev,hrel⟩)
        · exact Or.inr (Or.inl ⟨j₀,by rw [hpay_eq j₀]; simp only [Fin.val_succ]; omega,hk0,hs0,hd0⟩)
        · exact Or.inr (Or.inr ⟨m₀.succ,Fin.succ_lt_succ_iff.mpr hlt,hm0,ev,hrel⟩)

end Trace

/-! ### Deep-leaf output-slot invariance of `coinsAt`, `byQuery.1`, `isDeepLeaf`, and `leafKeyOf` -/

def isOpenedLeaf (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3) (u : Leaf) : Prop :=
  wonAttempt e x i ∧
    ∃ q : Sound.Sample, chooseSet ((byQuery x).1 i).2.2.1.2 = some q ∧
      ∃ l ∈ q.val, location t l = u.val

def isDisclosedParent (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3) (qp : Parent) : Prop :=
  wonAttempt e x i ∧
    ∃ q : Sound.Sample, chooseSet ((byQuery x).1 i).2.2.1.2 = some q ∧
      disclose i q (treeAt i t (vertex (.inr qp)))

/-- Pure leaf-key oracle for a payment request `c` and tape `x`, evaluated against the empty
store `start` (which trivially satisfies `deepClear e x start`). -/
def leafKeyOf (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (x : AllWords) (ev : Event) :
    Option Bytes :=
  ((replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) start (x ∘ reserve)).1 ev).map Prod.fst

theorem deepClear_start (e : Fin orderF ≃ F) (x : AllWords) : deepClear e x start :=
  ⟨fun _ _ _ _ _ => rfl,
   (fun _ _ _ _ _ h _ => by cases h),
   fun _ _ _ _ _ => ⟨by rintro ⟨⟨_,_,h⟩,_⟩; exact h rfl,fun _ _ _ => rfl⟩⟩

theorem treeSlot_injective : Function.Injective treeSlot := by
  intro a b h
  have h1 : Schedule.prior (out a) = Schedule.prior (out b) := h
  have h2 := Equiv.injective _ h1
  have h3 := Sum.inl.inj h2
  have h4 := Nat.add_left_cancel (congrArg Fin.val h3)
  have h5 : ((finProdFinEquiv.sumCongr ((finProdFinEquiv.prodCongr addressOrder).trans finProdFinEquiv)).trans finSumFinEquiv) (Sum.inr a) =
      ((finProdFinEquiv.sumCongr ((finProdFinEquiv.prodCongr addressOrder).trans finProdFinEquiv)).trans finSumFinEquiv) (Sum.inr b) :=
    Fin.ext h4
  exact Sum.inr.inj (Equiv.injective _ h5)

theorem slot_ne_selected (t : Forest.Tree) (v : Vertex) (a : Chosen) :
    Online.slot (.inl (t,v)) ≠ Schedule.selected a := by
  intro h
  exact treeSlot_not_selected t (.inr v) ⟨a,h.symm⟩

theorem slot_ne_salt (t₁ t₂ : Forest.Tree) (v : Vertex) (u : Leaf) :
    Online.slot (.inl (t₁,v)) ≠ treeSlot (t₂,.inl u) := by
  intro h
  have h1 := treeSlot_injective h
  cases (Prod.mk.inj h1).2

theorem slot_ne_hashAt (t : Forest.Tree) (v : Vertex) (i : Fin 8) (k : Fin 245) :
    Online.slot (.inl (t,v)) ≠ hashAt (i,k) := by
  intro h
  change Online.slot (.inl (t,v)) = Online.slot (.inr (i,k)) at h
  have h1 := Online.distinct h
  cases h1

/-- Two tapes agreeing on every slot that is NOT a deep-leaf output slot of `x₁`. -/
def deepAgree (e : Fin orderF ≃ F) (x₁ x₂ : AllWords) : Prop :=
  ∀ s : Fin internal, (∀ ev, isDeepLeaf e x₁ ev → Online.slot ev ≠ s) → x₁ s = x₂ s

theorem deepAgree_coinsAt {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} (h : deepAgree e x₁ x₂) :
    coinsAt e x₁ = coinsAt e x₂ := by
  apply Online.apart
  intro j hj
  apply h
  intro ev _ heq
  exact hj ⟨order ev,by rw [reserve,Equiv.symm_apply_apply]; exact heq⟩

theorem deepAgree_byQuery_fst {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} (h : deepAgree e x₁ x₂) :
    (byQuery x₁).1 = (byQuery x₂).1 := by
  have h1 : ∀ a : Chosen, x₁ (Schedule.selected a) = x₂ (Schedule.selected a) := fun a =>
    h (Schedule.selected a) (fun ev ⟨i,t,u,heq,_⟩ hs => by subst heq; exact slot_ne_selected (i,t) (vertex (.inl u)) a hs)
  have hpart : (partition Schedule.selected selectedInj x₁).1 = (partition Schedule.selected selectedInj x₂).1 :=
    funext h1
  change (Schedule.extract (partition Schedule.selected selectedInj x₁).1).1 =
    (Schedule.extract (partition Schedule.selected selectedInj x₂).1).1
  rw [hpart]

theorem deepAgree_attemptLive {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} (h : deepAgree e x₁ x₂) (i : Fin 8) :
    attemptLive e x₁ i ↔ attemptLive e x₂ i := by
  simp only [attemptLive,deepAgree_coinsAt h,deepAgree_byQuery_fst h]

theorem deepAgree_wonAttempt {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} (h : deepAgree e x₁ x₂) (i : Fin 8) :
    wonAttempt e x₁ i ↔ wonAttempt e x₂ i := by
  simp only [wonAttempt,deepAgree_attemptLive h,deepAgree_byQuery_fst h]

theorem deepAgree_isFrontierLeaf {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} (h : deepAgree e x₁ x₂)
    (i : Fin 8) (t : Fin 3) (u : Leaf) :
    isFrontierLeaf e x₁ i t u ↔ isFrontierLeaf e x₂ i t u := by
  simp only [isFrontierLeaf,deepAgree_wonAttempt h,deepAgree_byQuery_fst h]

theorem deepAgree_isDeepLeaf {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} (h : deepAgree e x₁ x₂) (ev : Event) :
    isDeepLeaf e x₁ ev ↔ isDeepLeaf e x₂ ev := by
  simp only [isDeepLeaf,deepAgree_isFrontierLeaf h]

theorem deepAgree_symm {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} (h : deepAgree e x₁ x₂) :
    deepAgree e x₂ x₁ := by
  intro s hs
  exact (h s (fun ev hd => hs ev ((deepAgree_isDeepLeaf h ev).mp hd))).symm

/-- For any two `deepAgree` injective tapes and any `deepClear` stores `h₁, h₂`, the replay logs
agree on every non-deep event's answer AND produce the exact same key (`map Prod.fst`) on every
leaf! -/
theorem replay_leafKey_eq (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request)
    (h₁ h₂ : Store) (x₁ x₂ : AllWords)
    (hagr : deepAgree e x₁ x₂)
    (inj₁ : Function.Injective x₁) (inj₂ : Function.Injective x₂)
    (all : complete R) (dc₁ : deepClear e x₁ h₁) (dc₂ : deepClear e x₂ h₂) :
    let l₁ := (replaySlots R e c (coinsAt e x₁) (8 * widthAttempt) order.symm (fun _ => none) h₁ (x₁ ∘ reserve)).1
    let l₂ := (replaySlots R e c (coinsAt e x₂) (8 * widthAttempt) order.symm (fun _ => none) h₂ (x₂ ∘ reserve)).1
    (∀ ev, ¬ isDeepLeaf e x₁ ev → answer l₁ ev = answer l₂ ev) ∧
    (∀ i t u, (l₁ (treeAt i t (vertex (.inl u)))).map Prod.fst =
              (l₂ (treeAt i t (vertex (.inl u)))).map Prod.fst) := by
  have hrep₁ := replayDeep R e c h₁ x₁ inj₁ all dc₁
  have hrep₂ := replayDeep R e c h₂ x₂ inj₂ all dc₂
  dsimp only at hrep₁ hrep₂ ⊢
  generalize (replaySlots R e c (coinsAt e x₁) (8 * widthAttempt) order.symm (fun _ => none) h₁ (x₁ ∘ reserve)).1 = l₁ at hrep₁ ⊢
  generalize (replaySlots R e c (coinsAt e x₂) (8 * widthAttempt) order.symm (fun _ => none) h₂ (x₂ ∘ reserve)).1 = l₂ at hrep₂ ⊢
  have hw : coinsAt e x₁ = coinsAt e x₂ := deepAgree_coinsAt hagr
  have hdl : ∀ ev, isDeepLeaf e x₁ ev ↔ isDeepLeaf e x₂ ev := deepAgree_isDeepLeaf hagr
  have hslot : ∀ ev, ¬ isDeepLeaf e x₁ ev → x₁ (Online.slot ev) = x₂ (Online.slot ev) := by
    intro ev hnd
    apply hagr
    intro ev' hd' hs
    exact hnd (by rw [Online.distinct hs.symm]; exact hd')
  have hmain : ∀ k : ℕ, k ≤ 8 * widthAttempt →
      (∀ ev, time ev < k → ¬ isDeepLeaf e x₁ ev → answer l₁ ev = answer l₂ ev) ∧
      (∀ i t u, time (treeAt i t (vertex (.inl u))) < k →
        (l₁ (treeAt i t (vertex (.inl u)))).map Prod.fst =
        (l₂ (treeAt i t (vertex (.inl u)))).map Prod.fst) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      intro hk
      obtain ⟨ihA,ihL⟩ := ih (Nat.le_of_succ_le hk)
      have hread_eq : ∀ ev, time ev = k → ∀ i' m', time (readAt i' m') < time ev →
          answer l₁ (readAt i' m') = answer l₂ (readAt i' m') := by
        intro ev hev i' m' hlt
        exact ihA (readAt i' m') (by omega) (readAt_not_deepLeaf e x₁ i' m')
      have hneed_eq : ∀ ev, time ev = k → ∀ i' n',
          (∀ m' : Fin 245, m'.val < n' → time (readAt i' m') < time ev) →
          (∀ j' < i', ∀ m' : Fin 245, time (readAt j' m') < time ev) →
          (needed e (coinsAt e x₁) (fun j' => if time j' < time ev then l₁ j' else none) i' n' ↔
           needed e (coinsAt e x₂) (fun j' => if time j' < time ev then l₂ j' else none) i' n') := by
        intro ev hev i' n' hm hj
        let lp₁ : Log := fun j' => if time j' < time ev then l₁ j' else none
        let lp₂ : Log := fun j' => if time j' < time ev then l₂ j' else none
        have hrep_j : ∀ j' < i', replies lp₁ j' = replies lp₂ j' := by
          intro j' hlt
          funext m'
          change answer lp₁ (readAt j' m') = answer lp₂ (readAt j' m')
          unfold answer
          simp only [lp₁,lp₂,if_pos (hj j' hlt m')]
          exact hread_eq ev hev j' m' (hj j' hlt m')
        have hagr_n : agreeTo (replies lp₁ i') (replies lp₂ i') n' := by
          intro m' hlt
          change answer lp₁ (readAt i' m') = answer lp₂ (readAt i' m')
          unfold answer
          simp only [lp₁,lp₂,if_pos (hm m' hlt)]
          exact hread_eq ev hev i' m' (hm m' hlt)
        rw [← hw]
        constructor <;> intro hn
        · have hlive : live e (coinsAt e x₁) lp₂ i' :=
            ⟨hn.1.1,fun j' hlt => by rw [verdict,← hrep_j j' hlt]; exact hn.1.2 j' hlt⟩
          have hagr_s : agreeTo (replies lp₂ i') (replies lp₁ i') n' := fun m' hm' => (hagr_n m' hm').symm
          have hen := enabledPast e (replies lp₂ i') (replies lp₁ i') n' n' le_rfl hagr_s ⟨hn.2.1,hn.2.2.1⟩
          refine ⟨hlive,hen.1,hen.2,fun h221 => ?_,fun h224 => ?_⟩
          · rw [← challengePast (replies lp₁ i') (replies lp₂ i') (fun m' hm' => hagr_n m' (hm'.trans_le h221))]
            exact hn.2.2.2.1 h221
          · rw [verdict,← challengePast (replies lp₁ i') (replies lp₂ i') (fun m' hm' => hagr_n m' (by omega))]
            exact hn.2.2.2.2 h224
        · have hlive : live e (coinsAt e x₁) lp₁ i' :=
            ⟨hn.1.1,fun j' hlt => by rw [verdict,hrep_j j' hlt]; exact hn.1.2 j' hlt⟩
          have hen := enabledPast e (replies lp₁ i') (replies lp₂ i') n' n' le_rfl hagr_n ⟨hn.2.1,hn.2.2.1⟩
          refine ⟨hlive,hen.1,hen.2,fun h221 => ?_,fun h224 => ?_⟩
          · rw [challengePast (replies lp₁ i') (replies lp₂ i') (fun m' hm' => hagr_n m' (hm'.trans_le h221))]
            exact hn.2.2.2.1 h221
          · rw [verdict,challengePast (replies lp₁ i') (replies lp₂ i') (fun m' hm' => hagr_n m' (by omega))]
            exact hn.2.2.2.2 h224
      refine ⟨?_,?_⟩
      · intro ev hlt hnd
        by_cases hlt' : time ev < k
        · exact ihA ev hlt' hnd
        · have hev : time ev = k := by omega
          have hrec₁ := hrep₁.2.2.2.2.2 ev (by omega)
          have hrec₂ := hrep₂.2.2.2.2.2 ev (by omega)
          simp only [if_neg hnd,if_neg ((hdl ev).not.mp hnd)] at hrec₁ hrec₂
          have his_eq : (next e c (coinsAt e x₁) (fun j' => if time j' < time ev then l₁ j' else none) ev).isSome =
              (next e c (coinsAt e x₂) (fun j' => if time j' < time ev then l₂ j' else none) ev).isSome := by
            rcases ev with ⟨⟨i,t⟩,v⟩ | ⟨i,m⟩
            · have hne := hneed_eq (treeAt i t v) hev i (whenTree t)
                (fun m' hm' => priorRead i m' (treeAt i t v) (Or.inr ⟨rfl,hm'⟩))
                (fun j' hj' m' => priorRead j' m' (treeAt i t v) (Or.inl hj'))
              change (if needed e (coinsAt e x₁) (fun j' => if time j' < time (treeAt i t v) then l₁ j' else none) i (whenTree t) then some _ else none).isSome =
                (if needed e (coinsAt e x₂) (fun j' => if time j' < time (treeAt i t v) then l₂ j' else none) i (whenTree t) then some _ else none).isSome
              by_cases hn : needed e (coinsAt e x₁) (fun j' => if time j' < time (treeAt i t v) then l₁ j' else none) i (whenTree t)
              · rw [if_pos hn,if_pos (hne.mp hn)]; simp only [Option.isSome_some]
              · rw [if_neg hn,if_neg (fun h' => hn (hne.mpr h'))]
            · have hne := hneed_eq (readAt i m) hev i m.val
                (fun m' hm' => priorRead i m' (readAt i m) (Or.inr ⟨rfl,hm'⟩))
                (fun j' hj' m' => priorRead j' m' (readAt i m) (Or.inl hj'))
              change (if needed e (coinsAt e x₁) (fun j' => if time j' < time (readAt i m) then l₁ j' else none) i m.val then Online.transcript e c (coinsAt e x₁) (fun j' => if time j' < time (readAt i m) then l₁ j' else none) i m else none).isSome =
                (if needed e (coinsAt e x₂) (fun j' => if time j' < time (readAt i m) then l₂ j' else none) i m.val then Online.transcript e c (coinsAt e x₂) (fun j' => if time j' < time (readAt i m) then l₂ j' else none) i m else none).isSome
              by_cases hn : needed e (coinsAt e x₁) (fun j' => if time j' < time (readAt i m) then l₁ j' else none) i m.val
              · rw [if_pos hn,if_pos (hne.mp hn)]
                have hagr_m : agreeTo (replies (fun j' => if time j' < time (readAt i m) then l₁ j' else none) i)
                    (replies (fun j' => if time j' < time (readAt i m) then l₂ j' else none) i) m.val := by
                  intro m' hm'
                  change answer _ (readAt i m') = answer _ (readAt i m')
                  unfold answer
                  have hltm := priorRead i m' (readAt i m) (Or.inr ⟨rfl,hm'⟩)
                  simp only [if_pos hltm]
                  exact hread_eq (readAt i m) hev i m' hltm
                have hop := operation_agreeTo e _ _ m.val hagr_m
                unfold Online.transcript
                dsimp only
                rw [hop]
                cases operation (stops e (replies (fun j' => if time j' < time (readAt i m) then l₂ j' else none) i)) m.val <;>
                  simp only [Option.isSome_some,Option.isSome_none,Option.isSome_map]
              · rw [if_neg hn,if_neg (fun h' => hn (hne.mpr h'))]
          unfold answer
          rw [hrec₁,hrec₂]
          cases hu₁ : next e c (coinsAt e x₁) (fun j' => if time j' < time ev then l₁ j' else none) ev with
          | none =>
            rw [hu₁] at his_eq
            cases hu₂ : next e c (coinsAt e x₂) (fun j' => if time j' < time ev then l₂ j' else none) ev with
            | none => rfl
            | some _ => rw [hu₂] at his_eq; cases his_eq
          | some _ =>
            rw [hu₁] at his_eq
            cases hu₂ : next e c (coinsAt e x₂) (fun j' => if time j' < time ev then l₂ j' else none) ev with
            | none => rw [hu₂] at his_eq; cases his_eq
            | some _ => simp only [Option.map_some,Option.getD_some,hslot ev hnd]
      · intro i t u hlt
        by_cases hlt' : time (treeAt i t (vertex (.inl u))) < k
        · exact ihL i t u hlt'
        · have hev : time (treeAt i t (vertex (.inl u))) = k := by omega
          have hrec₁ := hrep₁.2.2.2.2.2 (treeAt i t (vertex (.inl u))) (by omega)
          have hrec₂ := hrep₂.2.2.2.2.2 (treeAt i t (vertex (.inl u))) (by omega)
          rw [hrec₁,hrec₂,Option.map_map,Option.map_map]
          have hne := hneed_eq (treeAt i t (vertex (.inl u))) hev i (whenTree t)
            (fun m' hm' => priorRead i m' (treeAt i t (vertex (.inl u))) (Or.inr ⟨rfl,hm'⟩))
            (fun j' hj' m' => priorRead j' m' (treeAt i t (vertex (.inl u))) (Or.inl hj'))
          have hcomp : ∀ (f : Bytes → Digest), ((Prod.fst : Bytes × Digest → Bytes) ∘ fun k => (k,f k)) = id :=
            fun _ => rfl
          rw [hcomp,hcomp,Option.map_id]
          dsimp only [id]
          change (if needed e (coinsAt e x₁) (fun j' => if time j' < time (treeAt i t (vertex (.inl u))) then l₁ j' else none) i (whenTree t) then some (treeKey c (coinsAt e x₁) _ (i,t) (vertex (.inl u))) else none) =
            (if needed e (coinsAt e x₂) (fun j' => if time j' < time (treeAt i t (vertex (.inl u))) then l₂ j' else none) i (whenTree t) then some (treeKey c (coinsAt e x₂) _ (i,t) (vertex (.inl u))) else none)
          by_cases hn : needed e (coinsAt e x₁) (fun j' => if time j' < time (treeAt i t (vertex (.inl u))) then l₁ j' else none) i (whenTree t)
          · rw [if_pos hn,if_pos (hne.mp hn)]
            apply congrArg some
            have hreps : replies (fun j' => if time j' < time (treeAt i t (vertex (.inl u))) then l₁ j' else none) i =
                replies (fun j' => if time j' < time (treeAt i t (vertex (.inl u))) then l₂ j' else none) i := by
              funext m'
              change answer _ (readAt i m') = answer _ (readAt i m')
              unfold answer
              dsimp only
              by_cases hltm : time (readAt i m') < time (treeAt i t (vertex (.inl u)))
              · rw [if_pos hltm,if_pos hltm]
                exact hread_eq (treeAt i t (vertex (.inl u))) hev i m' hltm
              · rw [if_neg hltm,if_neg hltm]
            simp only [treeKey,Equiv.symm_apply_apply,hw,hreps]
          · rw [if_neg hn,if_neg (fun h' => hn (hne.mpr h'))]
  obtain ⟨hA,hL⟩ := hmain (8 * widthAttempt) le_rfl
  exact ⟨fun ev => hA ev (order ev).isLt,fun i t u => hL i t u (order _).isLt⟩

theorem leafKeyOf_origin2 (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (x : AllWords)
    (inj : Function.Injective x) (all : complete R)
    (i : Fin 8) (t : Fin 3) (u : Leaf) {b : Bytes}
    (hb : leafKeyOf R e c x (treeAt i t (vertex (.inl u))) = some b) :
    origin2 x b (treeAt i t (vertex (.inl u))) ∧ capKey b := by
  have hrep := replayDeep R e c start x inj all (deepClear_start e x)
  unfold leafKeyOf at hb
  cases hl : (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) start (x ∘ reserve)).1
      (treeAt i t (vertex (.inl u))) with
  | none => rw [hl] at hb; cases hb
  | some kv =>
    rw [hl,Option.map_some] at hb
    obtain rfl := Option.some.inj hb
    rcases hrep.2.2.1 (treeAt i t (vertex (.inl u))) kv.1 kv.2 (order _).isLt hl with ⟨ho,_,_⟩ | ⟨hb',_⟩
    · refine ⟨ho,?_⟩
      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho
      unfold capKey; omega
    · obtain ⟨i',t',q',heq,_⟩ := hb'
      have hv := vertex.injective (Prod.mk.inj (Sum.inl.inj heq)).2
      cases hv

/-! ### Frontier bad events and deep-leaf swap map `φ` -/

section FrontierDef
variable {I V : Type} {n r : ℕ} (U : Finset Bytes) (e : Fin orderF ≃ F)
  (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
  (w8 : ∀ i, Witness8 (statement (family i))) (t : Client I V n r)

local notation "trOf" => traceIdeal U e (statement ∘ family) w8 t start

/-- `B1`: two distinct `(payment, slot)` coordinates across all `n` payments collide. -/
def B1 (y : CoinsFor n r) : Prop :=
  ∃ (m₁ m₂ : Fin n) (s₁ s₂ : Fin internal), (m₁,s₁) ≠ (m₂,s₂) ∧ y.1 m₁ s₁ = y.1 m₂ s₂

/-- `B2`: an external query hits a frontier leaf (before payment `m`, or unopened sibling after). -/
def B2 (y : CoinsFor n r) : Prop :=
  let tr := trOf y 0
  ∃ (j : Fin r) (b : Bytes) (m : Fin n) (i : Fin 8) (trIdx : Fin 3) (u : Leaf),
    tr.askKey j = some b ∧ isFrontierLeaf e (y.1 m) i trIdx u ∧
    (tr.askPay j ≤ m.val ∨ ¬ isOpenedLeaf e (y.1 m) i trIdx u) ∧
    origin2 (y.1 m) b (treeAt i trIdx (vertex (.inl u)))

/-- `B3`: an external query hits a live transcript key (before payment `m`, or non-winning live attempt after). -/
def B3 (y : CoinsFor n r) : Prop :=
  let tr := trOf y 0
  ∃ (j : Fin r) (b : Bytes) (m : Fin n) (i : Fin 8) (k : Fin 245),
    tr.askKey j = some b ∧ attemptLive e (y.1 m) i ∧
    (tr.askPay j ≤ m.val ∨ ¬ wonAttempt e (y.1 m) i) ∧
    marked2 (y.1 m) b i k

/-- `B4a`: external queries hit both deep-leaf children of some height-1 parent. -/
def B4a (y : CoinsFor n r) : Prop :=
  let tr := trOf y 0
  ∃ (m : Fin n) (i : Fin 8) (trIdx : Fin 3) (qp : Parent),
    N / 2 - 1 ≤ qp.val ∧ isDeepLeaf e (y.1 m) (treeAt i trIdx (Forest.left qp)) ∧
    (∃ jL bL, tr.askKey jL = some bL ∧ origin2 (y.1 m) bL (treeAt i trIdx (Forest.left qp))) ∧
    (∃ jR bR, tr.askKey jR = some bR ∧ origin2 (y.1 m) bR (treeAt i trIdx (Forest.right qp)))

/-- `B4b`: one deep-leaf child is hit by an external query AND its sibling's digest appears in a branch query. -/
def B4b (y : CoinsFor n r) : Prop :=
  let tr := trOf y 0
  ∃ (m : Fin n) (i : Fin 8) (trIdx : Fin 3) (qp : Parent) (j₁ j₂ : Fin r) (b₁ b₂ : Bytes),
    N / 2 - 1 ≤ qp.val ∧ isDeepLeaf e (y.1 m) (treeAt i trIdx (Forest.left qp)) ∧
    tr.askKey j₁ = some b₁ ∧ tr.askKey j₂ = some b₂ ∧
    b₂.length = 66 ∧ b₂.head? = some 0x52 ∧
    ((origin2 (y.1 m) b₁ (treeAt i trIdx (Forest.left qp)) ∧
        digest b₂ 34 = y.1 m (Online.slot (treeAt i trIdx (Forest.right qp)))) ∨
     (origin2 (y.1 m) b₁ (treeAt i trIdx (Forest.right qp)) ∧
        digest b₂ 2 = y.1 m (Online.slot (treeAt i trIdx (Forest.left qp)))))

/-- `B4c`: an external query directly hits an internal branch node (before payment `m`, or undisclosed after). -/
def B4c (y : CoinsFor n r) : Prop :=
  let tr := trOf y 0
  ∃ (j : Fin r) (b : Bytes) (m : Fin n) (i : Fin 8) (trIdx : Fin 3) (qp : Parent),
    tr.askKey j = some b ∧
    (tr.askPay j ≤ m.val ∨ ¬ isDisclosedParent e (y.1 m) i trIdx qp) ∧
    origin2 (y.1 m) b (treeAt i trIdx (vertex (.inr qp)))

/-- `B4d`: a fresh external answer on a deep-leaf query collides with some payment word. -/
def B4d (y : CoinsFor n r) : Prop :=
  let tr := trOf y 0
  ∃ (j : Fin r) (b : Bytes) (m : Fin n) (i : Fin 8) (trIdx : Fin 3) (u : Leaf)
    (m' : Fin n) (s' : Fin internal),
    tr.askKey j = some b ∧ tr.askStore j b = none ∧
    isDeepLeaf e (y.1 m) (treeAt i trIdx (vertex (.inl u))) ∧
    origin2 (y.1 m) b (treeAt i trIdx (vertex (.inl u))) ∧
    y.2 j = y.1 m' s'

/-- `B4e`: two distinct external queries, the earlier hitting a deep leaf, receive equal fresh answers. -/
def B4e (y : CoinsFor n r) : Prop :=
  let tr := trOf y 0
  ∃ (j₁ j₂ : Fin r), j₁ < j₂ ∧
    (∃ (b₁ : Bytes) (m₁ : Fin n) (i₁ : Fin 8) (trIdx₁ : Fin 3) (u₁ : Leaf),
      tr.askKey j₁ = some b₁ ∧ tr.askStore j₁ b₁ = none ∧
      isDeepLeaf e (y.1 m₁) (treeAt i₁ trIdx₁ (vertex (.inl u₁))) ∧
      origin2 (y.1 m₁) b₁ (treeAt i₁ trIdx₁ (vertex (.inl u₁)))) ∧
    y.2 j₂ = y.2 j₁

def GoodIdeal (y : CoinsFor n r) : Prop :=
  ¬ B1 y ∧ ¬ B2 U e family w8 t y ∧ ¬ B3 U e family w8 t y ∧
  ¬ B4a U e family w8 t y ∧ ¬ B4b U e family w8 t y ∧
  ¬ B4c U e family w8 t y ∧ ¬ B4d U e family w8 t y ∧ ¬ B4e U e family w8 t y

/-- Swap relation between post-payment external query `j` and deep leaf `(m, ev)`. -/
def IsSwap (y : CoinsFor n r) (j : Fin r) (m : Fin n) (ev : Event) : Prop :=
  let tr := trOf y 0
  ∃ (b : Bytes) (idx : I),
    tr.askKey j = some b ∧ tr.askStore j b = none ∧
    m.val < tr.askPay j ∧ tr.payReq m = some idx ∧
    isDeepLeaf e (y.1 m) ev ∧
    leafKeyOf U e (request (w idx)) (y.1 m) ev = some b

theorem isSwap_origin2 (all : complete U) {y : CoinsFor n r} (hB1 : ¬ B1 y)
    {j : Fin r} {m : Fin n} {ev : Event} (hs : IsSwap U e family w w8 t y j m ev) :
    ∃ b, (trOf y 0).askKey j = some b ∧ origin2 (y.1 m) b ev ∧ capKey b := by
  obtain ⟨b,idx,hask,_,_,_,hdeep,hlk⟩ := hs
  obtain ⟨i,trIdx,u,rfl,_⟩ := hdeep
  have hinj : Function.Injective (y.1 m) := fun s₁ s₂ heq => by
    by_contra hne
    exact hB1 ⟨m,m,s₁,s₂,fun h => hne (Prod.mk.inj h).2,heq⟩
  obtain ⟨ho,hcap⟩ := leafKeyOf_origin2 U e (request (w idx)) (y.1 m) hinj all i trIdx u hlk
  exact ⟨b,hask,ho,hcap⟩

theorem isSwap_unique_pay (all : complete U) {y : CoinsFor n r} (hB1 : ¬ B1 y)
    {j : Fin r} {m₁ m₂ : Fin n} {ev₁ ev₂ : Event}
    (h₁ : IsSwap U e family w w8 t y j m₁ ev₁) (h₂ : IsSwap U e family w w8 t y j m₂ ev₂) :
    m₁ = m₂ ∧ ev₁ = ev₂ := by
  obtain ⟨b₁,ha₁,ho₁,_⟩ := isSwap_origin2 U e family w w8 t all hB1 h₁
  obtain ⟨b₂,ha₂,ho₂,_⟩ := isSwap_origin2 U e family w w8 t all hB1 h₂
  have hb : b₁ = b₂ := Option.some.inj (ha₁.symm.trans ha₂)
  subst hb
  obtain ⟨i₁,t₁,u₁,rfl,_⟩ := h₁.choose_spec.choose_spec.2.2.2.2.1
  obtain ⟨i₂,t₂,u₂,rfl,_⟩ := h₂.choose_spec.choose_spec.2.2.2.2.1
  simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho₁ ho₂
  have hdig : y.1 m₁ (treeSlot ((i₁,t₁),.inl u₁)) = y.1 m₂ (treeSlot ((i₂,t₂),.inl u₂)) :=
    ho₁.2.symm.trans ho₂.2
  have heq : (m₁,treeSlot ((i₁,t₁),.inl u₁)) = (m₂,treeSlot ((i₂,t₂),.inl u₂)) := by
    by_contra hne
    exact hB1 ⟨m₁,m₂,treeSlot ((i₁,t₁),.inl u₁),treeSlot ((i₂,t₂),.inl u₂),hne,hdig⟩
  obtain ⟨rfl,hs⟩ := Prod.mk.inj heq
  have hts := treeSlot_injective hs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj hts).1
  obtain rfl := Sum.inl.inj (Prod.mk.inj hts).2
  exact ⟨rfl,rfl⟩

theorem isSwap_unique_ask (all : complete U) {y : CoinsFor n r} (hB1 : ¬ B1 y)
    {j₁ j₂ : Fin r} {m : Fin n} {ev : Event}
    (h₁ : IsSwap U e family w w8 t y j₁ m ev) (h₂ : IsSwap U e family w w8 t y j₂ m ev) :
    j₁ = j₂ := by
  have h₁' := h₁
  obtain ⟨b₁,idx₁,ha₁,hs₁,_,hr₁,_,hlk₁⟩ := h₁
  obtain ⟨b₂,idx₂,ha₂,hs₂,_,hr₂,_,hlk₂⟩ := h₂
  obtain rfl := Option.some.inj (hr₁.symm.trans hr₂)
  obtain rfl := Option.some.inj (hlk₁.symm.trans hlk₂)
  obtain ⟨b',ha',_,hcap⟩ := isSwap_origin2 U e family w w8 t all hB1 h₁'
  obtain rfl := Option.some.inj (ha₁.symm.trans ha')
  exact traceIdeal_first_unique U e (statement ∘ family) w8 t start y 0 j₁ j₂ b₁ (all b₁ hcap)
    ha₁ ha₂ hs₁ hs₂

/-- The deep-leaf swap map `φ : CoinsFor n r → CoinsFor n r`: for every swapped pair `(j, (m, ev))`,
swaps `y.1 m (Online.slot ev)` with `y.2 j`. -/
def swapCoins (y : CoinsFor n r) : CoinsFor n r :=
  (fun m s =>
    if h : ∃ j ev, IsSwap U e family w w8 t y j m ev ∧ Online.slot ev = s then
      y.2 h.choose
    else y.1 m s,
   fun j =>
    if h : ∃ m ev, IsSwap U e family w w8 t y j m ev then
      y.1 h.choose (Online.slot h.choose_spec.choose)
    else y.2 j)

theorem swapCoins_word_of_swap (all : complete U) {y : CoinsFor n r} (hB1 : ¬ B1 y)
    {j : Fin r} {m : Fin n} {ev : Event} (hs : IsSwap U e family w w8 t y j m ev) :
    (swapCoins U e family w w8 t y).1 m (Online.slot ev) = y.2 j := by
  have hex : ∃ j' ev', IsSwap U e family w w8 t y j' m ev' ∧ Online.slot ev' = Online.slot ev :=
    ⟨j,ev,hs,rfl⟩
  simp only [swapCoins,dif_pos hex]
  obtain ⟨ev',hs',hslot⟩ := hex.choose_spec
  have hev : ev' = ev := Online.distinct hslot
  subst hev
  rw [isSwap_unique_ask U e family w w8 t all hB1 hs' hs]

theorem swapCoins_word_of_not_swap {y : CoinsFor n r} {m : Fin n} {s : Fin internal}
    (hns : ¬ ∃ j ev, IsSwap U e family w w8 t y j m ev ∧ Online.slot ev = s) :
    (swapCoins U e family w w8 t y).1 m s = y.1 m s := by
  simp only [swapCoins,dif_neg hns]

theorem swapCoins_ask_of_swap (all : complete U) {y : CoinsFor n r} (hB1 : ¬ B1 y)
    {j : Fin r} {m : Fin n} {ev : Event} (hs : IsSwap U e family w w8 t y j m ev) :
    (swapCoins U e family w w8 t y).2 j = y.1 m (Online.slot ev) := by
  have hex : ∃ m' ev', IsSwap U e family w w8 t y j m' ev' := ⟨m,ev,hs⟩
  simp only [swapCoins,dif_pos hex]
  have ⟨hm,hev⟩ := isSwap_unique_pay U e family w w8 t all hB1 hex.choose_spec.choose_spec hs
  rw [hev,hm]

theorem swapCoins_ask_of_not_swap {y : CoinsFor n r} {j : Fin r}
    (hns : ¬ ∃ m ev, IsSwap U e family w w8 t y j m ev) :
    (swapCoins U e family w w8 t y).2 j = y.2 j := by
  simp only [swapCoins,dif_neg hns]

theorem swapCoins_deepAgree {y : CoinsFor n r} (m : Fin n) :
    deepAgree e (y.1 m) ((swapCoins U e family w w8 t y).1 m) := by
  intro s hs
  symm
  apply swapCoins_word_of_not_swap
  rintro ⟨j,ev,hsw,rfl⟩
  exact hs ev hsw.choose_spec.choose_spec.2.2.2.2.1 rfl

/-- On `GoodIdeal y`, ALL words of `(swapCoins y).1` across ALL `n` payments are pairwise distinct! -/
theorem swapCoins_inj_all (all : complete U) {y : CoinsFor n r}
    (hg : GoodIdeal U e family w8 t y) :
    ∀ (m₁ m₂ : Fin n) (s₁ s₂ : Fin internal),
      (swapCoins U e family w w8 t y).1 m₁ s₁ = (swapCoins U e family w w8 t y).1 m₂ s₂ →
      (m₁,s₁) = (m₂,s₂) := by
  obtain ⟨hB1,_,_,_,_,_,hB4d,hB4e⟩ := hg
  intro m₁ m₂ s₁ s₂ heq
  by_cases h1 : ∃ j₁ ev₁, IsSwap U e family w w8 t y j₁ m₁ ev₁ ∧ Online.slot ev₁ = s₁
  · obtain ⟨j₁,ev₁,hs₁,rfl⟩ := h1
    rw [swapCoins_word_of_swap U e family w w8 t all hB1 hs₁] at heq
    by_cases h2 : ∃ j₂ ev₂, IsSwap U e family w w8 t y j₂ m₂ ev₂ ∧ Online.slot ev₂ = s₂
    · obtain ⟨j₂,ev₂,hs₂,rfl⟩ := h2
      rw [swapCoins_word_of_swap U e family w w8 t all hB1 hs₂] at heq
      have hj : j₁ = j₂ := by
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · obtain ⟨b₁,ha₁,ho₁,_⟩ := isSwap_origin2 U e family w w8 t all hB1 hs₁
          obtain ⟨i₁,t₁,u₁,heq1,hnd1⟩ := hs₁.choose_spec.choose_spec.2.2.2.2.1
          subst heq1
          have hst₁ : (trOf y 0).askStore j₁ b₁ = none := by
            obtain ⟨b',_,ha',hs',_⟩ := hs₁
            obtain rfl := Option.some.inj (ha₁.symm.trans ha'); exact hs'
          exact False.elim (hB4e ⟨j₁,j₂,hlt,⟨b₁,m₁,i₁,t₁,u₁,ha₁,hst₁,⟨i₁,t₁,u₁,rfl,hnd1⟩,ho₁⟩,heq.symm⟩)
        · rfl
        · obtain ⟨b₂,ha₂,ho₂,_⟩ := isSwap_origin2 U e family w w8 t all hB1 hs₂
          obtain ⟨i₂,t₂,u₂,heq2,hnd2⟩ := hs₂.choose_spec.choose_spec.2.2.2.2.1
          subst heq2
          have hst₂ : (trOf y 0).askStore j₂ b₂ = none := by
            obtain ⟨b',_,ha',hs',_⟩ := hs₂
            obtain rfl := Option.some.inj (ha₂.symm.trans ha'); exact hs'
          exact False.elim (hB4e ⟨j₂,j₁,hgt,⟨b₂,m₂,i₂,t₂,u₂,ha₂,hst₂,⟨i₂,t₂,u₂,rfl,hnd2⟩,ho₂⟩,heq⟩)
      subst hj
      obtain ⟨rfl,rfl⟩ := isSwap_unique_pay U e family w w8 t all hB1 hs₁ hs₂
      rfl
    · rw [swapCoins_word_of_not_swap U e family w w8 t h2] at heq
      obtain ⟨b₁,ha₁,ho₁,_⟩ := isSwap_origin2 U e family w w8 t all hB1 hs₁
      obtain ⟨i₁,t₁,u₁,heq1,hnd1⟩ := hs₁.choose_spec.choose_spec.2.2.2.2.1
      subst heq1
      have hst₁ : (trOf y 0).askStore j₁ b₁ = none := by
        obtain ⟨b',_,ha',hs',_⟩ := hs₁
        obtain rfl := Option.some.inj (ha₁.symm.trans ha'); exact hs'
      exact False.elim (hB4d ⟨j₁,b₁,m₁,i₁,t₁,u₁,m₂,s₂,ha₁,hst₁,⟨i₁,t₁,u₁,rfl,hnd1⟩,ho₁,heq⟩)
  · rw [swapCoins_word_of_not_swap U e family w w8 t h1] at heq
    by_cases h2 : ∃ j₂ ev₂, IsSwap U e family w w8 t y j₂ m₂ ev₂ ∧ Online.slot ev₂ = s₂
    · obtain ⟨j₂,ev₂,hs₂,rfl⟩ := h2
      rw [swapCoins_word_of_swap U e family w w8 t all hB1 hs₂] at heq
      obtain ⟨b₂,ha₂,ho₂,_⟩ := isSwap_origin2 U e family w w8 t all hB1 hs₂
      obtain ⟨i₂,t₂,u₂,heq2,hnd2⟩ := hs₂.choose_spec.choose_spec.2.2.2.2.1
      subst heq2
      have hst₂ : (trOf y 0).askStore j₂ b₂ = none := by
        obtain ⟨b',_,ha',hs',_⟩ := hs₂
        obtain rfl := Option.some.inj (ha₂.symm.trans ha'); exact hs'
      exact False.elim (hB4d ⟨j₂,b₂,m₂,i₂,t₂,u₂,m₁,s₁,ha₂,hst₂,⟨i₂,t₂,u₂,rfl,hnd2⟩,ho₂,heq.symm⟩)
    · rw [swapCoins_word_of_not_swap U e family w w8 t h2] at heq
      by_contra hne
      exact hB1 ⟨m₁,m₂,s₁,s₂,hne,heq⟩

end FrontierDef
end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
