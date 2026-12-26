import Priv.P14.Hybrid
import Priv.P13.Publication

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
local instance : NeZero N := ⟨by decide⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace Joint
open TrialHash
open Sound.RO.Exchange.Strict.Sequential

/-! ### Finite uniform probability and adaptive coordinate guessing on `CoinsFor n r` -/

abbrev Coord (n r : ℕ) := (Fin n × Fin internal) ⊕ Fin r

def getCoord {n r : ℕ} (y : CoinsFor n r) : Coord n r → Digest
  | .inl (m,s) => y.1 m s
  | .inr j => y.2 j

def setCoord {n r : ℕ} (y : CoinsFor n r) : Coord n r → Digest → CoinsFor n r
  | .inl (m,s),d => (Function.update y.1 m (Function.update (y.1 m) s d),y.2)
  | .inr j,d => (y.1,Function.update y.2 j d)

theorem getCoord_setCoord_self {n r : ℕ} (y : CoinsFor n r) (c : Coord n r) (d : Digest) :
    getCoord (setCoord y c d) c = d := by
  rcases c with ⟨m,s⟩ | j <;> simp [getCoord,setCoord]

theorem getCoord_setCoord_ne {n r : ℕ} (y : CoinsFor n r) {c₁ c₂ : Coord n r} (hne : c₁ ≠ c₂) (d : Digest) :
    getCoord (setCoord y c₁ d) c₂ = getCoord y c₂ := by
  rcases c₁ with ⟨m₁,s₁⟩ | j₁ <;> rcases c₂ with ⟨m₂,s₂⟩ | j₂
  · simp only [getCoord,setCoord]
    by_cases hm : m₂ = m₁
    · subst hm
      have hs : s₂ ≠ s₁ := fun h => hne (by rw [h])
      simp [Function.update_of_ne hs]
    · simp [Function.update_of_ne hm]
  · rfl
  · rfl
  · simp only [getCoord,setCoord]
    exact Function.update_of_ne (fun h => hne (congrArg Sum.inr h.symm)) d y.2

theorem setCoord_setCoord_self {n r : ℕ} (y : CoinsFor n r) (c : Coord n r) (d₁ d₂ : Digest) :
    setCoord (setCoord y c d₁) c d₂ = setCoord y c d₂ := by
  rcases c with ⟨m,s⟩ | j
  · apply Prod.ext
    · funext m' s'
      by_cases hm : m' = m
      · subst hm; simp [setCoord,Function.update_idem]
      · simp [setCoord,Function.update_of_ne hm]
    · rfl
  · apply Prod.ext
    · rfl
    · simp [setCoord,Function.update_idem]

theorem setCoord_getCoord {n r : ℕ} (y : CoinsFor n r) (c : Coord n r) :
    setCoord y c (getCoord y c) = y := by
  rcases c with ⟨m,s⟩ | j
  · apply Prod.ext
    · funext m' s'
      by_cases hm : m' = m
      · subst hm; simp [getCoord,setCoord]
      · simp [getCoord,setCoord]
    · rfl
  · apply Prod.ext
    · rfl
    · simp [getCoord,setCoord]

theorem chance_uniform_eq {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) [DecidablePred P] :
    chance (uniformOfFintype α) P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold chance avg
  simp only [uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    mul_ite,mul_one,mul_zero,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,
    zero_mul,add_zero,div_eq_mul_inv,mul_comm]

theorem chance_mono_uniform {α : Type} [Fintype α] [Nonempty α] {P Q : α → Prop}
    (h : ∀ x, P x → Q x) :
    chance (uniformOfFintype α) P ≤ chance (uniformOfFintype α) Q := by
  rw [chance_uniform_eq,chance_uniform_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢; exact h x hx)

theorem chance_le_one_uniform {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) :
    chance (uniformOfFintype α) P ≤ 1 := by
  rw [chance_uniform_eq]
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le _ _

theorem chance_union_uniform {α : Type} [Fintype α] [Nonempty α] (P Q : α → Prop) :
    chance (uniformOfFintype α) (fun x => P x ∨ Q x) ≤
      chance (uniformOfFintype α) P + chance (uniformOfFintype α) Q := by
  rw [chance_uniform_eq,chance_uniform_eq,chance_uniform_eq,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_cast
  calc (Finset.univ.filter (fun x => P x ∨ Q x)).card
      = (Finset.univ.filter P ∪ Finset.univ.filter Q).card := by
        congr 1; ext x; simp
    _ ≤ (Finset.univ.filter P).card + (Finset.univ.filter Q).card :=
        Finset.card_union_le _ _

theorem chance_exists_finset {α : Type} {β : Type*} [Fintype α] [Nonempty α] (S : Finset β) (P : β → α → Prop) :
    chance (uniformOfFintype α) (fun x => ∃ b ∈ S, P b x) ≤
      ∑ b ∈ S, chance (uniformOfFintype α) (P b) := by
  rw [chance_uniform_eq]
  simp_rw [chance_uniform_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  norm_cast
  calc (Finset.univ.filter (fun x => ∃ b ∈ S, P b x)).card
      ≤ (S.biUnion fun b => Finset.univ.filter (P b)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion] at hx ⊢
        exact hx
    _ ≤ ∑ b ∈ S, (Finset.univ.filter (P b)).card := Finset.card_biUnion_le

theorem chance_exists_fintype {α : Type} {β : Type*} [Fintype α] [Nonempty α] [Fintype β] (P : β → α → Prop) :
    chance (uniformOfFintype α) (fun x => ∃ b : β, P b x) ≤
      ∑ b : β, chance (uniformOfFintype α) (P b) := by
  simpa using chance_exists_finset (Finset.univ : Finset β) P

/-- Adaptive 1-coordinate guessing lemma: if `E`, `c`, and `f` are invariant under resampling `c y`,
then `P[E y ∧ getCoord y (c y) = f y] = P[E y] / radix`. -/
theorem chance_guess1_adapt {n r : ℕ}
    (E : CoinsFor n r → Prop) (c : CoinsFor n r → Coord n r) (f : CoinsFor n r → Digest)
    (hE : ∀ y d, E (setCoord y (c y) d) ↔ E y)
    (hc : ∀ y d, c (setCoord y (c y) d) = c y)
    (hf : ∀ y d, f (setCoord y (c y) d) = f y) :
    chance (uniformOfFintype (CoinsFor n r)) (fun y => E y ∧ getCoord y (c y) = f y) =
      chance (uniformOfFintype (CoinsFor n r)) E / (radix : ℝ) := by
  rw [chance_uniform_eq,chance_uniform_eq,div_div]
  have hbij : Fintype.card ({y : CoinsFor n r // E y ∧ getCoord y (c y) = f y} × Digest) =
      Fintype.card {y : CoinsFor n r // E y} := by
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨⟨y,hy⟩,d⟩ => ⟨setCoord y (c y) d,(hE y d).mpr hy.1⟩
        invFun := fun ⟨z,hz⟩ =>
          ⟨⟨setCoord z (c z) (f z),⟨(hE z (f z)).mpr hz,by rw [hc,getCoord_setCoord_self,hf]⟩⟩,
           getCoord z (c z)⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨⟨y,hy⟩,d⟩
      apply Prod.ext
      · apply Subtype.ext
        dsimp only
        rw [hc,hf,setCoord_setCoord_self,← hy.2,setCoord_getCoord]
      · dsimp only
        rw [hc,getCoord_setCoord_self]
    · rintro ⟨z,hz⟩
      apply Subtype.ext
      dsimp only
      rw [hc,setCoord_setCoord_self,setCoord_getCoord]
  have hcard : (Finset.univ.filter (fun y => E y ∧ getCoord y (c y) = f y)).card * radix =
      (Finset.univ.filter E).card := by
    have h1 := hbij
    rw [Fintype.card_prod,Fintype.card_fin] at h1
    simpa only [Fintype.card_subtype] using h1
  have hrad : (radix : ℝ) ≠ 0 := by exact_mod_cast (by decide : radix ≠ 0)
  have hcardR : ((Finset.univ.filter (fun y => E y ∧ getCoord y (c y) = f y)).card : ℝ) * (radix : ℝ) =
      ((Finset.univ.filter E).card : ℝ) := by exact_mod_cast hcard
  rw [← hcardR,mul_div_mul_right _ _ hrad]

/-- Adaptive 2-coordinate guessing lemma: if `c₁ y ≠ c₂ y` on `E y`, and `E, c₁, c₂, f₁, f₂` are
invariant under resampling either `c₁ y` or `c₂ y`, then the joint guessing probability is `P[E] / radix^2`. -/
theorem chance_guess2_adapt {n r : ℕ}
    (E : CoinsFor n r → Prop) (c₁ c₂ : CoinsFor n r → Coord n r) (f₁ f₂ : CoinsFor n r → Digest)
    (hne : ∀ y, E y → c₁ y ≠ c₂ y)
    (hE₁ : ∀ y d, E (setCoord y (c₁ y) d) ↔ E y)
    (hE₂ : ∀ y d, E (setCoord y (c₂ y) d) ↔ E y)
    (hc₁₁ : ∀ y d, c₁ (setCoord y (c₁ y) d) = c₁ y)
    (hc₁₂ : ∀ y d, c₁ (setCoord y (c₂ y) d) = c₁ y)
    (_hc₂₁ : ∀ y d, c₂ (setCoord y (c₁ y) d) = c₂ y)
    (hc₂₂ : ∀ y d, c₂ (setCoord y (c₂ y) d) = c₂ y)
    (hf₁₁ : ∀ y d, f₁ (setCoord y (c₁ y) d) = f₁ y)
    (hf₁₂ : ∀ y d, f₁ (setCoord y (c₂ y) d) = f₁ y)
    (_hf₂₁ : ∀ y d, f₂ (setCoord y (c₁ y) d) = f₂ y)
    (hf₂₂ : ∀ y d, f₂ (setCoord y (c₂ y) d) = f₂ y) :
    chance (uniformOfFintype (CoinsFor n r))
        (fun y => E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y) =
      chance (uniformOfFintype (CoinsFor n r)) E / ((radix : ℝ)^2) := by
  have step1 := chance_guess1_adapt
    (fun y => E y ∧ getCoord y (c₁ y) = f₁ y) c₂ f₂
    (fun y d => by
      constructor
      · intro ⟨he,h1⟩
        have hey := (hE₂ y d).mp he
        refine ⟨hey,?_⟩
        rw [hc₁₂,hf₁₂,getCoord_setCoord_ne _ (Ne.symm (hne y hey))] at h1
        exact h1
      · intro ⟨hey,h1⟩
        refine ⟨(hE₂ y d).mpr hey,?_⟩
        rw [hc₁₂,hf₁₂,getCoord_setCoord_ne _ (Ne.symm (hne y hey))]
        exact h1)
    hc₂₂ hf₂₂
  have step2 := chance_guess1_adapt E c₁ f₁ hE₁ hc₁₁ hf₁₁
  have heq : (fun y => E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y) =
      (fun y => (E y ∧ getCoord y (c₁ y) = f₁ y) ∧ getCoord y (c₂ y) = f₂ y) := by
    funext y; exact propext and_assoc.symm
  rw [heq,step1,step2,div_div,sq]

/-- Coordinate projection of `chance` from `CoinsFor n r` to `AllWords` at payment `m`. -/
theorem chance_proj_word {n r : ℕ} (m : Fin n) (P : AllWords → Prop) :
    chance (uniformOfFintype (CoinsFor n r)) (fun y => P (y.1 m)) =
      chance (uniformOfFintype AllWords) P := by
  rw [chance_uniform_eq,chance_uniform_eq]
  let Other := ({k : Fin n // k ≠ m} → AllWords) × (Fin r → Digest)
  let eSplit : CoinsFor n r ≃ AllWords × Other :=
    { toFun := fun y => (y.1 m,(fun k => y.1 k.1,y.2))
      invFun := fun ⟨x,(a,b)⟩ => (fun k => if h : k = m then x else a ⟨k,h⟩,b)
      left_inv := fun y => by
        apply Prod.ext
        · funext k; by_cases h : k = m
          · subst h; simp
          · simp [h]
        · rfl
      right_inv := fun ⟨x,(a,b)⟩ => by
        apply Prod.ext
        · simp
        · apply Prod.ext
          · funext ⟨k,hk⟩; simp [hk]
          · rfl }
  have hcard_tot : Fintype.card (CoinsFor n r) = Fintype.card AllWords * Fintype.card Other := by
    rw [Fintype.card_congr eSplit,Fintype.card_prod]
  have hcard_sub : (Finset.univ.filter (fun y : CoinsFor n r => P (y.1 m))).card =
      (Finset.univ.filter P).card * Fintype.card Other := by
    have hbij : Fintype.card {y : CoinsFor n r // P (y.1 m)} =
        Fintype.card ({x : AllWords // P x} × Other) := by
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨y,hy⟩ => (⟨y.1 m,hy⟩,(fun k => y.1 k.1,y.2))
          invFun := fun ⟨⟨x,hx⟩,(a,b)⟩ =>
            ⟨(fun k => if h : k = m then x else a ⟨k,h⟩,b),by simpa using hx⟩
          left_inv := fun ⟨y,_⟩ => Subtype.ext (eSplit.left_inv y)
          right_inv := fun ⟨⟨x,_⟩,(a,b)⟩ => by
            apply Prod.ext
            · apply Subtype.ext; simp
            · apply Prod.ext
              · funext ⟨k,hk⟩; simp [hk]
              · rfl }
    rw [Fintype.card_prod] at hbij
    simpa only [Fintype.card_subtype] using hbij
  have hpos : (Fintype.card Other : ℝ) ≠ 0 := by
    haveI : Nonempty Other := ⟨(fun _ _ => 0,fun _ => 0)⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard_sub,hcard_tot,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ hpos]

/-! ### Geometric decay of `attemptLive` across retry attempts `0..7` -/

theorem attemptLive_prob_allWords (e : Fin orderF ≃ F) (i : Fin 8) :
    chance (uniformOfFintype AllWords) (fun x => attemptLive e x i) ≤
      (Trial.Four.cost : ℝ) ^ i.val := by
  let BadPool : Trial.Pool → Prop := fun z => StrictRank.check e node z ≠ .inr (some z)
  have hsub : ∀ x : AllWords, attemptLive e x i →
      ∀ j : Fin 8, j.val < i.val → BadPool ((byQuery x).1 j).2.2 := by
    intro x hal j hlt heq
    have hleft := (hal.2 j hlt).2
    rw [heq] at hleft
    simp only [Sum.isLeft_inr,Bool.false_eq_true] at hleft
  refine (chance_mono_uniform hsub).trans ?_
  rw [chance_uniform_eq]
  let P8 : (Fin 8 → Trial.Pool) → Prop := fun p => ∀ j : Fin 8, j.val < i.val → BadPool (p j)
  let RowHead := PrivateDraws.Row × Observer.Expansion
  let eRow : Observer.Sample ≃ RowHead × Trial.Pool :=
    { toFun := fun s => ((s.1,s.2.1),s.2.2)
      invFun := fun ⟨(a,b),c⟩ => (a,b,c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eAll : AllWords ≃ (Fin 8 → Trial.Pool) × ((Fin 8 → RowHead) × Schedule.Rest) :=
    byQuery.trans <|
      (Equiv.prodCongr
        ((Equiv.piCongrRight fun _ => eRow).trans (Equiv.arrowProdEquivProdArrow _ _ _))
        (Equiv.refl _)).trans
        ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  let Aux := (Fin 8 → RowHead) × Schedule.Rest
  have htot : Fintype.card AllWords = Fintype.card (Fin 8 → Trial.Pool) * Fintype.card Aux := by
    rw [Fintype.card_congr eAll,Fintype.card_prod]
  have hfilt : (Finset.univ.filter (fun x : AllWords => ∀ j : Fin 8, j.val < i.val → BadPool ((byQuery x).1 j).2.2)).card =
      (Finset.univ.filter P8).card * Fintype.card Aux := by
    have hbij : Fintype.card {x : AllWords // ∀ j : Fin 8, j.val < i.val → BadPool ((byQuery x).1 j).2.2} =
        Fintype.card ({p : Fin 8 → Trial.Pool // P8 p} × Aux) := by
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨x,hx⟩ => (⟨(eAll x).1,hx⟩,(eAll x).2)
          invFun := fun ⟨⟨p,hp⟩,a⟩ => ⟨eAll.symm (p,a),by
            have h1 : (eAll (eAll.symm (p,a))).1 = p := congrArg Prod.fst (eAll.apply_symm_apply (p,a))
            intro j hj
            change BadPool ((eAll (eAll.symm (p,a))).1 j)
            rw [h1]; exact hp j hj⟩
          left_inv := fun ⟨x,_⟩ => Subtype.ext (eAll.symm_apply_apply x)
          right_inv := fun ⟨⟨p,_⟩,a⟩ => by
            dsimp only
            have h := eAll.apply_symm_apply (p,a)
            apply Prod.ext
            · apply Subtype.ext; dsimp only; rw [h]
            · dsimp only; rw [h] }
    rw [Fintype.card_prod] at hbij
    simpa only [Fintype.card_subtype] using hbij
  have haux : (Fintype.card Aux : ℝ) ≠ 0 := by
    haveI : Nonempty Aux := ⟨((fun _ => (0,fun _ => 0)),(fun _ _ => 0,fun _ => 0))⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hfilt,htot,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ haux]
  have hP8 : (Finset.univ.filter P8).card =
      (Finset.univ.filter BadPool).card ^ i.val * Fintype.card Trial.Pool ^ (8 - i.val) := by
    let eSplit8 : {p : Fin 8 → Trial.Pool // P8 p} ≃
        (Fin i.val → {z : Trial.Pool // BadPool z}) × (Fin (8 - i.val) → Trial.Pool) :=
      { toFun := fun ⟨p,hp⟩ =>
          (fun j => ⟨p ⟨j.val,lt_trans j.isLt i.isLt⟩,hp ⟨j.val,lt_trans j.isLt i.isLt⟩ j.isLt⟩,
           fun k => p ⟨i.val + k.val,by omega⟩)
        invFun := fun ⟨a,b⟩ =>
          ⟨fun j => if h : j.val < i.val then (a ⟨j.val,h⟩).1 else b ⟨j.val - i.val,by omega⟩,
           fun j hj => by simp only [dif_pos hj]; exact (a ⟨j.val,hj⟩).2⟩
        left_inv := fun ⟨p,_⟩ => by
          apply Subtype.ext; funext j
          by_cases h : j.val < i.val
          · simp only [dif_pos h]
          · simp only [dif_neg h]; exact congrArg p (Fin.ext (by dsimp only; omega))
        right_inv := fun ⟨a,b⟩ => by
          apply Prod.ext
          · funext j; apply Subtype.ext; simp [j.isLt]
          · funext k
            have hn : ¬ (i.val + k.val < i.val) := by omega
            simp only [dif_neg hn]; exact congrArg b (Fin.ext (by dsimp only; omega)) }
    have hc := Fintype.card_congr eSplit8
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
    simpa only [Fintype.card_subtype] using hc
  rw [hP8,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow]
  have hpool : (Fintype.card Trial.Pool : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow : (Fintype.card Trial.Pool : ℝ) ^ 8 =
      (Fintype.card Trial.Pool : ℝ) ^ i.val * (Fintype.card Trial.Pool : ℝ) ^ (8 - i.val) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt i.isLt)]
  rw [hpow,mul_div_mul_right _ _ (pow_ne_zero _ hpool),← div_pow]
  have hsingle : ((Finset.univ.filter BadPool).card : ℝ) / (Fintype.card Trial.Pool : ℝ) ≤
      (Trial.Four.cost : ℝ) := by
    rw [← chance_uniform_eq BadPool]
    exact Trial.Four.failure e Packed.Eval.tests
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hsingle i.val

theorem attemptLive_prob {n r : ℕ} (e : Fin orderF ≃ F) (m : Fin n) (i : Fin 8) :
    chance (uniformOfFintype (CoinsFor n r)) (fun y => attemptLive e (y.1 m) i) ≤
      (Trial.Four.cost : ℝ) ^ i.val := by
  rw [chance_proj_word m (fun x => attemptLive e x i)]
  exact attemptLive_prob_allWords e i

/-! ### Slot-update invariance lemmas for `(byQuery x).1`, `(coinsAt e x).ok`, `report8`, and `traceIdeal` -/

theorem update_treeSlot_byQuery_fst (x : AllWords) (t : Forest.Tree) (a : Leaf ⊕ Vertex) (d : Digest) :
    (byQuery (Function.update x (treeSlot (t,a)) d)).1 = (byQuery x).1 := by
  have h1 : ∀ c : Chosen, Function.update x (treeSlot (t,a)) d (Schedule.selected c) = x (Schedule.selected c) :=
    fun c => Function.update_of_ne (fun h => treeSlot_not_selected t a ⟨c,h⟩) d x
  have hpart : (partition Schedule.selected selectedInj (Function.update x (treeSlot (t,a)) d)).1 =
      (partition Schedule.selected selectedInj x).1 := funext h1
  change (Schedule.extract (partition Schedule.selected selectedInj (Function.update x (treeSlot (t,a)) d)).1).1 =
    (Schedule.extract (partition Schedule.selected selectedInj x).1).1
  rw [hpart]

private theorem location_lt (t : Fin 3) (u : Line₁) : location t u < N := by
  unfold location; split_ifs
  · exact u.1.isLt.trans (by decide : N / 4 < N)
  · exact (Exchange.line u).isLt

theorem update_treeSlot_coinsAt_ok (e : Fin orderF ≃ F) (x : AllWords) (t : Forest.Tree)
    (a : Leaf ⊕ Vertex) (d : Digest) :
    (coinsAt e (Function.update x (treeSlot (t,a)) d)).ok = (coinsAt e x).ok := by
  have hrow (i : Fin 8) : ((alloc (Function.update x (treeSlot (t,a)) d)).1.1 i).1 = ((alloc x).1.1 i).1 := by
    funext j
    rw [Forest.Derivation.Extended.Schedule.rows,Forest.Derivation.Extended.Schedule.rows]
    rw [Function.update_of_ne]
    intro h; simp only [treeSlot,Schedule.prior,Forest.Derivation.Extended.old,
      Forest.Derivation.Extended.out,Equiv.apply_eq_iff_eq,Sum.inl.injEq,reduceCtorEq] at h
  have hblk (i : Fin 8) : ((alloc (Function.update x (treeSlot (t,a)) d)).1.1 i).2.1 = ((alloc x).1.1 i).2.1 := by
    funext j
    rw [Forest.Derivation.Extended.Schedule.blocks,Forest.Derivation.Extended.Schedule.blocks]
    rw [Function.update_of_ne]
    intro h; simp only [treeSlot,Schedule.prior,Schedule.blockAt,Equiv.apply_eq_iff_eq,reduceCtorEq] at h
  simp only [coinsAt,privateCoins,material,supply,hrow,hblk]

theorem hashAt_ne_selected_ne (i j : Fin 8) (k : Fin 245) (r : Schedule.Row) (hne : i ≠ j) :
    hashAt (i,k) ≠ Schedule.selected (j,r) := by
  intro h
  rcases r with r | r | r <;>
    simp only [hashAt,Schedule.selected,Schedule.atRow,Forest.Derivation.Extended.old,
      Equiv.apply_eq_iff_eq,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq,reduceCtorEq] at h
  exact hne h.1

theorem update_hashAt_byQuery_ne (x : AllWords) (i : Fin 8) (k : Fin 245) (d : Digest)
    {j : Fin 8} (hne : j ≠ i) :
    (byQuery (Function.update x (hashAt (i,k)) d)).1 j = (byQuery x).1 j := by
  have hrow : (fun r : Schedule.Row => Function.update x (hashAt (i,k)) d (Schedule.selected (j,r))) =
      (fun r : Schedule.Row => x (Schedule.selected (j,r))) := funext fun r =>
    Function.update_of_ne (Ne.symm (hashAt_ne_selected_ne i j k r (Ne.symm hne))) d x
  change (Schedule.rowSplit (fun r => Function.update x (hashAt (i,k)) d (Schedule.selected (j,r)))).1 =
    (Schedule.rowSplit (fun r => x (Schedule.selected (j,r)))).1
  rw [hrow]

theorem update_hashAt_coinsAt_ok (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (k : Fin 245) (d : Digest) :
    (coinsAt e (Function.update x (hashAt (i,k)) d)).ok = (coinsAt e x).ok := by
  have hrow (j : Fin 8) : ((alloc (Function.update x (hashAt (i,k)) d)).1.1 j).1 = ((alloc x).1.1 j).1 := by
    funext l
    rw [Forest.Derivation.Extended.Schedule.rows,Forest.Derivation.Extended.Schedule.rows]
    rw [Function.update_of_ne]
    intro h; simp only [hashAt,Schedule.prior,Equiv.apply_eq_iff_eq,reduceCtorEq] at h
  have hblk (j : Fin 8) : ((alloc (Function.update x (hashAt (i,k)) d)).1.1 j).2.1 = ((alloc x).1.1 j).2.1 := by
    funext l
    rw [Forest.Derivation.Extended.Schedule.blocks,Forest.Derivation.Extended.Schedule.blocks]
    rw [Function.update_of_ne]
    intro h; simp only [hashAt,Schedule.blockAt,Equiv.apply_eq_iff_eq,Sum.inr.injEq,reduceCtorEq] at h
  simp only [coinsAt,privateCoins,material,supply,hrow,hblk]

theorem update_hashAt_attemptLive (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (k : Fin 245) (d : Digest) :
    attemptLive e (Function.update x (hashAt (i,k)) d) i ↔ attemptLive e x i := by
  unfold attemptLive
  rw [update_hashAt_coinsAt_ok]
  constructor
  · intro ⟨h1,h2⟩
    refine ⟨h1,fun j hj => ?_⟩
    have hne : j ≠ i := Fin.ne_of_lt hj
    have := h2 j hj
    rwa [update_hashAt_byQuery_ne x i k d hne] at this
  · intro ⟨h1,h2⟩
    refine ⟨h1,fun j hj => ?_⟩
    have hne : j ≠ i := Fin.ne_of_lt hj
    rw [update_hashAt_byQuery_ne x i k d hne]
    exact h2 j hj

/-- General congruence for `report8`: if two tapes agree on `(byQuery ·).1`, `(coinsAt e ·).ok`,
and every slot disclosed by the winning attempt (if any), they produce identical `report8` outcomes. -/
theorem report8_congr_disclosed (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (actOf : ActiveFn)
    {x₁ x₂ : AllWords}
    (hq : (byQuery x₁).1 = (byQuery x₂).1)
    (hok : (coinsAt e x₁).ok = (coinsAt e x₂).ok)
    (hhash : ∀ i, wonAttempt e x₁ i → ∀ m : Fin 245, x₁ (hashAt (i,m)) = x₂ (hashAt (i,m)))
    (hroot : ∀ i, wonAttempt e x₁ i → ∀ t : Fin 3, x₁ (Online.slot (treeAt i t 0)) = x₂ (Online.slot (treeAt i t 0)))
    (hsalt : ∀ i, wonAttempt e x₁ i → ∀ t : Fin 3, ∀ u : Leaf, isOpenedLeaf e x₁ i t u →
      x₁ (treeSlot ((i,t),.inl u)) = x₂ (treeSlot ((i,t),.inl u)))
    (hvert : ∀ i q, wonAttempt e x₁ i → chooseSet ((byQuery x₁).1 i).2.2.1.2 = some q →
      ∀ t : Fin 3, ∀ v : Vertex, disclose i q (treeAt i t v) →
      x₁ (Online.slot (treeAt i t v)) = x₂ (Online.slot (treeAt i t v)))
    (hchild : ∀ i q, wonAttempt e x₁ i → chooseSet ((byQuery x₁).1 i).2.2.1.2 = some q →
      ∀ t : Fin 3, ∀ qp : Parent, disclose i q (treeAt i t (vertex (.inr qp))) →
      x₁ (Online.slot (treeAt i t (Forest.left qp))) = x₂ (Online.slot (treeAt i t (Forest.left qp))) ∧
      x₁ (Online.slot (treeAt i t (Forest.right qp))) = x₂ (Online.slot (treeAt i t (Forest.right qp)))) :
    report8 e (renderPayment e a) D vt (realFamily e a D actOf) x₁ =
    report8 e (renderPayment e a) D vt (realFamily e a D actOf) x₂ := by
  have hobs₁ := observe8_cases e a D vt actOf x₁ 8 (Nat.le_refl 8) [] rfl (fun _ h => by omega)
  have hobs₂ := observe8_cases e a D vt actOf x₂ 8 (Nat.le_refl 8) [] rfl (fun _ h => by omega)
  have hfn : ∀ x : AllWords, report8 e (renderPayment e a) D vt (realFamily e a D actOf) x =
      observe8 e (coeffRelation a.statement D)
        (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k))
        vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) 8
        (fun k => (byQuery x).1 ⟨8 - 8 + k.val,by omega⟩) [] := fun x => by
    unfold report8 projected8
    congr 1
  rw [hfn x₁,hfn x₂]
  have hal : ∀ i : Fin 8, attemptLive e x₁ i ↔ attemptLive e x₂ i := fun i => by
    simp only [attemptLive,hok,hq]
  have hwon : ∀ i : Fin 8, wonAttempt e x₁ i ↔ wonAttempt e x₂ i := fun i => by
    simp only [wonAttempt,hal,hq]
  by_cases hw : ∃ i : Fin 8, wonAttempt e x₁ i
  · obtain ⟨i,hi⟩ := hw
    obtain ⟨rs₁,hrs₁,hres₁⟩ := hobs₁.1 i (Nat.zero_le _) hi
    obtain ⟨rs₂,hrs₂,hres₂⟩ := hobs₂.1 i (Nat.zero_le _) ((hwon i).mp hi)
    rw [hres₁,hres₂]
    have hraw : replies (nodes (tape (byQuery x₁).2 ((byQuery x₁).1 i).2.2)) i =
        replies (nodes (tape (byQuery x₂).2 ((byQuery x₂).1 i).2.2)) i := by
      funext k
      change tape (byQuery x₁).2 ((byQuery x₁).1 i).2.2 (hashAt (i,k)) =
        tape (byQuery x₂).2 ((byQuery x₂).1 i).2.2 (hashAt (i,k))
      rw [tape_hashAt_same x₁ i k,tape_hashAt_same x₂ i k]
      exact hhash i hi k
    have hi1 : Fin.ofNat 8 rs₁.length = i := Fin.ext (by rw [hrs₁]; exact Nat.mod_eq_of_lt i.isLt)
    have hi2 : Fin.ofNat 8 rs₂.length = i := Fin.ext (by rw [hrs₂]; exact Nat.mod_eq_of_lt i.isLt)
    simp only [renderPayment,assemble,hi1,hi2]
    unfold conclude
    rw [assembledScan,assembledScan,hraw]
    have hch : challenges (replies (nodes (tape (byQuery x₂).2 ((byQuery x₂).1 i).2.2)) i) =
        ((byQuery x₂).1 i).2.2 := challenged _ _ i
    rw [hch]
    cases hqset : chooseSet ((byQuery x₂).1 i).2.2.1.2 with
    | none => rfl
    | some q =>
      have hqset₁ : chooseSet ((byQuery x₁).1 i).2.2.1.2 = some q := by rw [hq,hqset]
      apply congrArg (Outcome.published i q)
      funext ev
      unfold release
      by_cases hdisc : disclose i q ev
      · rw [if_pos hdisc,if_pos hdisc]
        rcases ev with ⟨⟨i',t⟩,v⟩ | ⟨i',m⟩
        · have hi' : i' = i := hdisc.1; subst i'
          change some (tree (tape (byQuery x₁).2 ((byQuery x₁).1 i).2.2) _ (i,t) v,
              tape (byQuery x₁).2 ((byQuery x₁).1 i).2.2 (Online.slot (treeAt i t v))) =
            some (tree (tape (byQuery x₂).2 ((byQuery x₂).1 i).2.2) _ (i,t) v,
              tape (byQuery x₂).2 ((byQuery x₂).1 i).2.2 (Online.slot (treeAt i t v)))
          rw [hq,Option.some.injEq,Prod.mk.injEq]
          refine ⟨?_,?_⟩
          · obtain ⟨av,rfl⟩ := vertex.surjective v
            rcases av with ul | qp
            · simp only [tree,Equiv.symm_apply_apply]
              rw [tape_treeSlot x₁ _ (i,t) (.inl ul),tape_treeSlot x₂ _ (i,t) (.inl ul)]
              have hop : isOpenedLeaf e x₁ i t ul :=
                ⟨hi,q,hqset₁,disclose_leaf_eq i q t ul hdisc⟩
              rw [hsalt i hi t ul hop]
            · simp only [tree,Equiv.symm_apply_apply]
              have hchp := hchild i q hi hqset₁ t qp hdisc
              change branch (tape (byQuery x₁).2 _ (treeSlot ((i,t),.inr (Forest.left qp))))
                  (tape (byQuery x₁).2 _ (treeSlot ((i,t),.inr (Forest.right qp)))) =
                branch (tape (byQuery x₂).2 _ (treeSlot ((i,t),.inr (Forest.left qp))))
                  (tape (byQuery x₂).2 _ (treeSlot ((i,t),.inr (Forest.right qp))))
              rw [tape_treeSlot,tape_treeSlot,tape_treeSlot,tape_treeSlot]
              exact congrArg₂ branch hchp.1 hchp.2
          · change tape (byQuery x₁).2 _ (treeSlot ((i,t),.inr v)) = tape (byQuery x₂).2 _ (treeSlot ((i,t),.inr v))
            rw [tape_treeSlot,tape_treeSlot]
            exact hvert i q hi hqset₁ t v hdisc
        · have hi' : i' = i := hdisc; subst i'
          change (absorb (tape (byQuery x₁).2 _) _ e a i m).map (fun k => (k,tape (byQuery x₁).2 _ (hashAt (i,m)))) =
            (absorb (tape (byQuery x₂).2 _) _ e a i m).map (fun k => (k,tape (byQuery x₂).2 _ (hashAt (i,m))))
          rw [tape_hashAt_same x₁ i m,tape_hashAt_same x₂ i m,hq,hhash i hi m]
          apply congrArg (Option.map (fun k => (k,x₂ (hashAt (i,m)))))
          have hraw' : replies (nodes (tape (byQuery x₁).2 ((byQuery x₂).1 i).2.2)) i =
              replies (nodes (tape (byQuery x₂).2 ((byQuery x₂).1 i).2.2)) i := by
            have h := hraw; rw [hq] at h; exact h
          have hrt : ∀ t : Fin 3, root (nodes (tape (byQuery x₁).2 ((byQuery x₂).1 i).2.2)) i t =
              root (nodes (tape (byQuery x₂).2 ((byQuery x₂).1 i).2.2)) i t := fun t => by
            change tape (byQuery x₁).2 _ (treeSlot ((i,t),.inr 0)) = tape (byQuery x₂).2 _ (treeSlot ((i,t),.inr 0))
            rw [tape_treeSlot,tape_treeSlot]
            exact hroot i hi t
          unfold absorb contents
          simp only [hraw',hrt]
      · rw [if_neg hdisc,if_neg hdisc]
  · by_cases hs : ∃ i : Fin 8, attemptLive e x₁ i ∧ StrictRank.check e node ((byQuery x₁).1 i).2.2 = .inr none
    · obtain ⟨i,hl,hn⟩ := hs
      rw [hobs₁.2.1 ⟨i,Nat.zero_le _,hl,hn⟩,
          hobs₂.2.1 ⟨i,Nat.zero_le _,(hal i).mp hl,by rw [← hq]; exact hn⟩]
    · by_cases hall : ∀ i : Fin 8, (coinsAt e x₁).ok i = true
      · have hleft : ∀ i : Fin 8, 8 - 8 ≤ i.val →
            (coinsAt e x₁).ok i = true ∧ (StrictRank.check e node ((byQuery x₁).1 i).2.2).isLeft = true := by
          intro i _
          induction i using WellFoundedLT.induction with
          | ind i ih =>
            refine ⟨hall i,?_⟩
            have hlive : attemptLive e x₁ i := ⟨hall i,fun j hj => ih j hj (Nat.zero_le _)⟩
            cases hchk : StrictRank.check e node ((byQuery x₁).1 i).2.2 with
            | inl _ => rfl
            | inr opt =>
              cases opt with
              | none => exact False.elim (hs ⟨i,hlive,hchk⟩)
              | some z =>
                have hz := check_inr_some_eq e _ _ hchk
                subst hz
                exact False.elim (hw ⟨i,hlive,hchk⟩)
        rw [hobs₁.2.2.1 hleft,hobs₂.2.2.1 (fun i hi => by rw [← hok,← hq]; exact hleft i hi)]
      · rw [hobs₁.2.2.2 (fun ⟨i,_,hw'⟩ => hw ⟨i,hw'⟩) (fun ⟨i,_,hl,hn⟩ => hs ⟨i,hl,hn⟩) hall,
            hobs₂.2.2.2 (fun ⟨i,_,hw'⟩ => hw ⟨i,(hwon i).mpr hw'⟩)
              (fun ⟨i,_,hl,hn⟩ => hs ⟨i,(hal i).mpr hl,by rw [hq]; exact hn⟩)
              (fun h => hall (by rw [hok]; exact h))]

theorem report8_indep_unopened_salt (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (actOf : ActiveFn)
    (x : AllWords) (i : Fin 8) (t : Fin 3) (u : Leaf) (d : Digest)
    (hnop : ¬ isOpenedLeaf e x i t u) :
    report8 e (renderPayment e a) D vt (realFamily e a D actOf)
      (Function.update x (treeSlot ((i,t),.inl u)) d) =
    report8 e (renderPayment e a) D vt (realFamily e a D actOf) x := by
  symm
  apply report8_congr_disclosed e a D vt actOf
  · exact (update_treeSlot_byQuery_fst x (i,t) (.inl u) d).symm
  · exact (update_treeSlot_coinsAt_ok e x (i,t) (.inl u) d).symm
  · intro i' _ m'
    have hne : hashAt (i',m') ≠ treeSlot ((i,t),.inl u) := by
      intro h; simp only [hashAt,treeSlot,Schedule.prior,Equiv.apply_eq_iff_eq,reduceCtorEq] at h
    exact (Function.update_of_ne hne d x).symm
  · intro i' _ t'
    dsimp only [treeAt]
    rw [Function.update_of_ne (slot_ne_salt (i',t') (i,t) 0 u)]
  · intro i' _ t' u' hop'
    have hne : treeSlot ((i',t'),.inl u') ≠ treeSlot ((i,t),.inl u) := by
      intro h
      have heq := treeSlot_injective h
      rcases Prod.mk.inj heq with ⟨ht,hu⟩
      rcases Prod.mk.inj ht with ⟨rfl,rfl⟩
      obtain rfl := Sum.inl.inj hu
      exact hnop hop'
    rw [Function.update_of_ne hne]
  · intro i' _ _ _ t' v' _
    dsimp only [treeAt]
    rw [Function.update_of_ne (slot_ne_salt (i',t') (i,t) v' u)]
  · intro i' _ _ _ t' qp' _
    dsimp only [treeAt]
    exact ⟨(Function.update_of_ne (slot_ne_salt (i',t') (i,t) (Forest.left qp') u) d x).symm,
           (Function.update_of_ne (slot_ne_salt (i',t') (i,t) (Forest.right qp') u) d x).symm⟩

theorem disclose_child_imp_parent (i : Fin 8) (q : Sound.Sample) (t : Fin 3) (qp : Parent) :
    (disclose i q (treeAt i t (Forest.left qp)) → disclose i q (treeAt i t (vertex (.inr qp)))) ∧
    (disclose i q (treeAt i t (Forest.right qp)) → disclose i q (treeAt i t (vertex (.inr qp)))) := by
  have hv : (vertex (.inr qp)).val = qp.val := rfl
  constructor
  · rintro ⟨_,ln,hln,d,hd⟩
    have hlv : (Forest.left qp).val = 2 * qp.val + 1 := rfl
    rw [hlv] at hd
    have hlt21 : d.val < 21 := by
      by_contra hge
      have h21 : d.val = 21 := by omega
      rw [h21] at hd
      have hltN : location t ln < N := location_lt t ln
      have hN : N = 2 ^ 21 := rfl
      have : (N + location t ln) / 2 ^ 21 < 2 := by rw [hN] at hltN ⊢; omega
      omega
    refine ⟨rfl,ln,hln,⟨d.val + 1,by omega⟩,?_⟩
    rw [hv,pow_succ,← Nat.div_div_eq_div_mul,hd]; omega
  · rintro ⟨_,ln,hln,d,hd⟩
    have hrv : (Forest.right qp).val = 2 * qp.val + 2 := rfl
    rw [hrv] at hd
    have hlt21 : d.val < 21 := by
      by_contra hge
      have h21 : d.val = 21 := by omega
      rw [h21] at hd
      have hltN : location t ln < N := location_lt t ln
      have hN : N = 2 ^ 21 := rfl
      have : (N + location t ln) / 2 ^ 21 < 2 := by rw [hN] at hltN ⊢; omega
      omega
    refine ⟨rfl,ln,hln,⟨d.val + 1,by omega⟩,?_⟩
    rw [hv,pow_succ,← Nat.div_div_eq_div_mul,hd]; omega

theorem report8_indep_undisclosed_child (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (actOf : ActiveFn)
    (x : AllWords) (i : Fin 8) (t : Fin 3) (qp : Parent) (isRight : Bool) (d : Digest)
    (hndp : ¬ isDisclosedParent e x i t qp) :
    let vCh := if isRight then Forest.right qp else Forest.left qp
    report8 e (renderPayment e a) D vt (realFamily e a D actOf)
      (Function.update x (Online.slot (treeAt i t vCh)) d) =
    report8 e (renderPayment e a) D vt (realFamily e a D actOf) x := by
  intro vCh
  symm
  have hv_pos : 0 < vCh.val := by
    cases isRight <;> simp only [vCh,Bool.false_eq_true,if_false,if_true]
    · show 0 < 2 * qp.val + 1; omega
    · show 0 < 2 * qp.val + 2; omega
  have hslot_eq : Online.slot (treeAt i t vCh) = treeSlot ((i,t),.inr vCh) := rfl
  apply report8_congr_disclosed e a D vt actOf
  · rw [hslot_eq]; exact (update_treeSlot_byQuery_fst x (i,t) (.inr vCh) d).symm
  · rw [hslot_eq]; exact (update_treeSlot_coinsAt_ok e x (i,t) (.inr vCh) d).symm
  · intro i' _ m'
    dsimp only [treeAt]
    rw [Function.update_of_ne (Ne.symm (slot_ne_hashAt (i,t) vCh i' m'))]
  · intro i' _ t'
    have hne : Online.slot (treeAt i' t' 0) ≠ Online.slot (treeAt i t vCh) := by
      intro h
      have heq := Prod.mk.inj (Sum.inl.inj (Online.distinct h))
      have hv0 : (0 : Vertex).val = vCh.val := congrArg Fin.val heq.2
      simp only [Fin.val_zero] at hv0; omega
    rw [Function.update_of_ne hne]
  · intro i' _ t' u' _
    dsimp only [treeAt]
    rw [Function.update_of_ne (Ne.symm (slot_ne_salt (i,t) (i',t') vCh u'))]
  · intro i' q' hwon' hq' t' v' hdisc'
    have hne : Online.slot (treeAt i' t' v') ≠ Online.slot (treeAt i t vCh) := by
      intro h
      have heq := Prod.mk.inj (Sum.inl.inj (Online.distinct h))
      rcases Prod.mk.inj heq.1 with ⟨rfl,rfl⟩
      rw [heq.2] at hdisc'
      cases isRight <;> simp only [vCh,Bool.false_eq_true,if_false,if_true] at hdisc'
      · exact hndp ⟨hwon',q',hq',(disclose_child_imp_parent i' q' t' qp).1 hdisc'⟩
      · exact hndp ⟨hwon',q',hq',(disclose_child_imp_parent i' q' t' qp).2 hdisc'⟩
    rw [Function.update_of_ne hne]
  · intro i' q' hwon' hq' t' qp' hdisc'
    constructor
    · have hne : Online.slot (treeAt i' t' (Forest.left qp')) ≠ Online.slot (treeAt i t vCh) := by
        intro h
        have heq := Prod.mk.inj (Sum.inl.inj (Online.distinct h))
        rcases Prod.mk.inj heq.1 with ⟨rfl,rfl⟩
        have hval := congrArg Fin.val heq.2
        cases isRight <;> simp only [vCh,Bool.false_eq_true,if_false,if_true] at hval
        · have hqp : qp' = qp := Fin.ext (by change 2 * qp'.val + 1 = 2 * qp.val + 1 at hval; omega)
          subst hqp; exact hndp ⟨hwon',q',hq',hdisc'⟩
        · change 2 * qp'.val + 1 = 2 * qp.val + 2 at hval; omega
      rw [Function.update_of_ne hne]
    · have hne : Online.slot (treeAt i' t' (Forest.right qp')) ≠ Online.slot (treeAt i t vCh) := by
        intro h
        have heq := Prod.mk.inj (Sum.inl.inj (Online.distinct h))
        rcases Prod.mk.inj heq.1 with ⟨rfl,rfl⟩
        have hval := congrArg Fin.val heq.2
        cases isRight <;> simp only [vCh,Bool.false_eq_true,if_false,if_true] at hval
        · change 2 * qp'.val + 2 = 2 * qp.val + 1 at hval; omega
        · have hqp : qp' = qp := Fin.ext (by change 2 * qp'.val + 2 = 2 * qp.val + 2 at hval; omega)
          subst hqp; exact hndp ⟨hwon',q',hq',hdisc'⟩
      rw [Function.update_of_ne hne]

theorem report8_indep_nonwin_root (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (actOf : ActiveFn)
    (x : AllWords) (i : Fin 8) (d : Digest) (hnw : ¬ wonAttempt e x i) :
    report8 e (renderPayment e a) D vt (realFamily e a D actOf)
      (Function.update x (Online.slot (treeAt i 0 0)) d) =
    report8 e (renderPayment e a) D vt (realFamily e a D actOf) x := by
  symm
  have hslot_eq : Online.slot (treeAt i 0 0) = treeSlot ((i,0),.inr 0) := rfl
  apply report8_congr_disclosed e a D vt actOf
  · rw [hslot_eq]; exact (update_treeSlot_byQuery_fst x (i,0) (.inr 0) d).symm
  · rw [hslot_eq]; exact (update_treeSlot_coinsAt_ok e x (i,0) (.inr 0) d).symm
  · intro i' _ m'
    dsimp only [treeAt]
    rw [Function.update_of_ne (Ne.symm (slot_ne_hashAt (i,0) 0 i' m'))]
  · intro i' hwon' t'
    have hne : Online.slot (treeAt i' t' 0) ≠ Online.slot (treeAt i 0 0) := by
      intro h
      have heq := Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Online.distinct h))).1
      rw [heq.1] at hwon'; exact hnw hwon'
    rw [Function.update_of_ne hne]
  · intro i' _ t' u' _
    dsimp only [treeAt]
    rw [Function.update_of_ne (Ne.symm (slot_ne_salt (i,0) (i',t') 0 u'))]
  · intro i' _ hwon' _ t' v' _
    have hne : Online.slot (treeAt i' t' v') ≠ Online.slot (treeAt i 0 0) := by
      intro h
      have heq := Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Online.distinct h))).1
      rw [heq.1] at hwon'; exact hnw hwon'
    rw [Function.update_of_ne hne]
  · intro i' _ hwon' _ t' qp' _
    have hneL : Online.slot (treeAt i' t' (Forest.left qp')) ≠ Online.slot (treeAt i 0 0) := by
      intro h
      have heq := Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Online.distinct h))).1
      rw [heq.1] at hwon'; exact hnw hwon'
    have hneR : Online.slot (treeAt i' t' (Forest.right qp')) ≠ Online.slot (treeAt i 0 0) := by
      intro h
      have heq := Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Online.distinct h))).1
      rw [heq.1] at hwon'; exact hnw hwon'
    exact ⟨(Function.update_of_ne hneL d x).symm,(Function.update_of_ne hneR d x).symm⟩

/-! ### Two-outcome decomposition of `report8` when varying `hashAt (i, k)` on a non-winning live attempt -/

theorem observe8_rs_length {Z : Type} (e : Fin orderF ≃ F) (air : Relation M F)
    (c : Fin 8 → Computation (Trial.model e node) air) (v : ValidTrace air)
    (encode : List Reason → Trial.Pool → Base M → V F 600 × V F 270 → Z)
    (hencode : ∀ rs₁ rs₂ z b p, rs₁.length = rs₂.length → encode rs₁ z b p = encode rs₂ z b p)
    (error : List Reason → Bool → Z) (herror : ∀ rs₁ rs₂ b, error rs₁ b = error rs₂ b)
    (failure : List Reason → Z) (hfailure : ∀ rs₁ rs₂, failure rs₁ = failure rs₂) :
    ∀ (m : ℕ) (t : Fin m → Observer.Sample) (rs₁ rs₂ : List Reason),
      rs₁.length = rs₂.length →
      observe8 e air c v encode error failure m t rs₁ =
      observe8 e air c v encode error failure m t rs₂ := by
  intro m
  induction m with
  | zero => intro _ rs₁ rs₂ _; rw [observe8,observe8]; exact herror rs₁ rs₂ false
  | succ m ih =>
    intro t rs₁ rs₂ hlen
    rw [observe8,observe8]
    dsimp only
    split_ifs
    · exact hfailure rs₁ rs₂
    · exact hfailure rs₁ rs₂
    · exact hfailure rs₁ rs₂
    · unfold Observer.readVec
      split_ifs
      · cases StrictRank.check e node (t 0).2.2 with
        | inl r => exact ih (Fin.tail t) (rs₁ ++ [r]) (rs₂ ++ [r]) (by simp [hlen])
        | inr opt =>
          cases opt with
          | none => exact herror rs₁ rs₂ true
          | some i =>
            rw [hlen]
            exact hencode rs₁ rs₂ i _ _ hlen
      · exact hfailure rs₁ rs₂
      · exact hfailure rs₁ rs₂
      · exact hfailure rs₁ rs₂

/-- Fixed outcome of `report8` when attempt `i` is assumed to reject (skipping straight to attempts `> i`),
completely independent of `x (hashAt (i, k))` for all `k : Fin 245`. -/
def report8Skip (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (actOf : ActiveFn)
    (i : Fin 8) (x : AllWords) : Outcome :=
  let b := (byQuery x).1
  let u := (byQuery x).2
  let rem := 7 - i.val
  observe8 e (coeffRelation a.statement D)
    (fun k => coeffPayment a.statement e D (realFamily e a D actOf u k))
    vt (renderPayment e a u) Online.failed (fun _ => .failedSeed)
    rem (fun k => b ⟨i.val + 1 + k.val,by omega⟩) (List.replicate (i.val + 1) Reason.circle)

theorem tape_update_hashAt_ne (x : AllWords) (i : Fin 8) (k : Fin 245) (d : Digest)
    (z : Trial.Pool) {j : Fin 8} (hne : j ≠ i) :
    (∀ k' : Fin 245, tape (byQuery (Function.update x (hashAt (i,k)) d)).2 z (hashAt (j,k')) =
      tape (byQuery x).2 z (hashAt (j,k'))) ∧
    (∀ (t : Fin 3) (b : Leaf ⊕ Vertex),
      tape (byQuery (Function.update x (hashAt (i,k)) d)).2 z (treeSlot ((j,t),b)) =
      tape (byQuery x).2 z (treeSlot ((j,t),b))) := by
  let x' := Function.update x (hashAt (i,k)) d
  constructor
  · intro k'
    by_cases h : ∃ a : Challenge, number a = k'
    · obtain ⟨a,rfl⟩ := h
      let y₁ := tape (byQuery x').2 z
      let y₂ := tape (byQuery x).2 z
      have hy₁ : byQuery y₁ = (bundle z,(byQuery x').2) := byQuery.apply_symm_apply _
      have hy₂ : byQuery y₂ = (bundle z,(byQuery x).2) := byQuery.apply_symm_apply _
      have h1 : (parts (fun c : Challenge => y₁ (hashAt (j,number c)))).1 =
          (parts (fun c : Challenge => y₂ (hashAt (j,number c)))).1 := by
        rw [← byQuery_parts_fst y₁ j,← byQuery_parts_fst y₂ j,hy₁,hy₂]
      have h2 : (parts (fun c : Challenge => y₁ (hashAt (j,number c)))).2 =
          (parts (fun c : Challenge => y₂ (hashAt (j,number c)))).2 := by
        rw [← byQuery_parts_snd y₁ j,← byQuery_parts_snd y₂ j,hy₁,hy₂]
        change (byQuery x').2.1 j = (byQuery x).2.1 j
        rw [byQuery_parts_snd,byQuery_parts_snd]
        apply congrArg (fun f => (parts f).2)
        funext c
        exact Function.update_of_ne (fun heq => hne (Prod.mk.inj (Sum.inr.inj (Online.distinct heq))).1) d x
      exact congrFun (parts.injective (Prod.ext h1 h2)) a
    · have hns : hashAt (j,k') ∉ Set.range selected := by
        rintro ⟨⟨j',a|a|a⟩,eq⟩
        · simp only [selected,atRow,old,hashAt,Equiv.apply_eq_iff_eq,reduceCtorEq] at eq
        · simp only [selected,atRow,hashAt,Equiv.apply_eq_iff_eq,Sum.inr.injEq,reduceCtorEq] at eq
        · simp only [selected,atRow,hashAt,Equiv.apply_eq_iff_eq,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at eq
          exact h ⟨a,eq.2⟩
      rw [tape_eq_rest x' z _ hns,tape_eq_rest x z _ hns]
      exact Function.update_of_ne (fun heq => hne (Prod.mk.inj (Sum.inr.inj (Online.distinct heq))).1) d x
  · intro t b
    rw [tape_treeSlot x' z (j,t) b,tape_treeSlot x z (j,t) b]
    have hne' : treeSlot ((j,t),b) ≠ hashAt (i,k) := by
      intro heq
      rcases b with u | v
      · simp only [treeSlot,hashAt,Schedule.prior,Equiv.apply_eq_iff_eq,reduceCtorEq] at heq
      · exact slot_ne_hashAt (j,t) v i k heq
    exact Function.update_of_ne hne' d x

theorem report8Skip_indep_hashAt (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (actOf : ActiveFn)
    (i : Fin 8) (k : Fin 245) (x : AllWords) (d : Digest) :
    report8Skip e a D vt actOf i (Function.update x (hashAt (i,k)) d) =
    report8Skip e a D vt actOf i x := by
  let x' := Function.update x (hashAt (i,k)) d
  have hrec : ∀ (m : ℕ) (hm : m ≤ 7 - i.val) (rs : List Reason),
      rs.length = 8 - m →
      observe8 e (coeffRelation a.statement D)
        (fun idx => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x').2 idx))
        vt (renderPayment e a (byQuery x').2) Online.failed (fun _ => .failedSeed)
        m (fun j => (byQuery x').1 ⟨8 - m + j.val,by omega⟩) rs =
      observe8 e (coeffRelation a.statement D)
        (fun idx => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 idx))
        vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        m (fun j => (byQuery x).1 ⟨8 - m + j.val,by omega⟩) rs := by
    intro m
    induction m with
    | zero => intro _ _ _; rw [observe8,observe8]
    | succ m ih =>
      intro hm rs hlen
      let j0 : Fin 8 := ⟨8 - (m + 1),by omega⟩
      have hj0_ne : j0 ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp only [j0] at this; omega
      have hb0 : (byQuery x').1 j0 = (byQuery x).1 j0 := update_hashAt_byQuery_ne x i k d hj0_ne
      have h0_eq : (⟨8 - (m + 1) + (0 : Fin (m + 1)).val,by omega⟩ : Fin 8) = j0 := Fin.ext (by simp [j0])
      rw [observe8,observe8]
      dsimp only
      rw [h0_eq,hb0]
      split_ifs
      · rfl
      · rfl
      · rfl
      · unfold Observer.readVec
        split_ifs
        · cases StrictRank.check e node ((byQuery x).1 j0).2.2 with
          | inl r =>
            have htail1 : (Fin.tail fun j : Fin (m + 1) => (byQuery x').1 ⟨8 - (m + 1) + j.val,by omega⟩) =
                (fun j : Fin m => (byQuery x').1 ⟨8 - m + j.val,by omega⟩) := by
              funext j; apply congrArg (byQuery x').1; apply Fin.ext; simp only [Fin.val_succ]; omega
            have htail2 : (Fin.tail fun j : Fin (m + 1) => (byQuery x).1 ⟨8 - (m + 1) + j.val,by omega⟩) =
                (fun j : Fin m => (byQuery x).1 ⟨8 - m + j.val,by omega⟩) := by
              funext j; apply congrArg (byQuery x).1; apply Fin.ext; simp only [Fin.val_succ]; omega
            rw [htail1,htail2]
            exact ih (by omega) (rs ++ [r]) (by simp [hlen]; omega)
          | inr opt =>
            cases opt with
            | none => rfl
            | some z =>
              have hfin : Fin.ofNat 8 rs.length = j0 := Fin.ext (by
                rw [hlen]; dsimp only [j0]; exact Nat.mod_eq_of_lt (by omega))
              have hraw0 : replies (nodes (tape (byQuery x').2 zeroPool)) j0 =
                  replies (nodes (tape (byQuery x).2 zeroPool)) j0 :=
                funext fun k' => (tape_update_hashAt_ne x i k d zeroPool hj0_ne).1 k'
              have hfam : realFamily e a D actOf (byQuery x').2 j0 =
                  realFamily e a D actOf (byQuery x).2 j0 := by
                funext vt' xv' rv'; unfold realFamily; dsimp only; rw [hraw0]
              rw [hfin,hfam]
              have htape := tape_update_hashAt_ne x i k d z hj0_ne
              have hraw : replies (nodes (tape (byQuery x').2 z)) j0 =
                  replies (nodes (tape (byQuery x).2 z)) j0 := funext fun k' => htape.1 k'
              dsimp only [renderPayment,assemble]
              rw [hfin]
              unfold conclude
              rw [assembledScan,assembledScan,hraw]
              cases chooseSet (challenges (replies (nodes (tape (byQuery x).2 z)) j0)).1.2 with
              | none => rfl
              | some q =>
                apply congrArg (Outcome.published j0 q)
                funext ev
                unfold release
                by_cases hdisc : disclose j0 q ev
                · rw [if_pos hdisc,if_pos hdisc]
                  rcases ev with ⟨⟨j',t⟩,v⟩ | ⟨j',m'⟩
                  · have hj' : j' = j0 := hdisc.1; subst j'
                    change some (tree (tape (byQuery x').2 z) _ (j0,t) v,
                        tape (byQuery x').2 z (treeSlot ((j0,t),.inr v))) =
                      some (tree (tape (byQuery x).2 z) _ (j0,t) v,
                        tape (byQuery x).2 z (treeSlot ((j0,t),.inr v)))
                    rw [htape.2 t (.inr v),Option.some.injEq,Prod.mk.injEq]
                    refine ⟨?_,rfl⟩
                    obtain ⟨av,rfl⟩ := vertex.surjective v
                    rcases av with ul | qp
                    · simp only [tree,Equiv.symm_apply_apply]
                      dsimp only [x']
                      rw [htape.2 t (.inl ul)]
                    · simp only [tree,Equiv.symm_apply_apply]
                      change branch (tape (byQuery x').2 z (treeSlot ((j0,t),.inr (Forest.left qp))))
                          (tape (byQuery x').2 z (treeSlot ((j0,t),.inr (Forest.right qp)))) =
                        branch (tape (byQuery x).2 z (treeSlot ((j0,t),.inr (Forest.left qp))))
                          (tape (byQuery x).2 z (treeSlot ((j0,t),.inr (Forest.right qp))))
                      rw [htape.2 t (.inr (Forest.left qp)),htape.2 t (.inr (Forest.right qp))]
                  · have hj' : j' = j0 := hdisc; subst j'
                    change (absorb (tape (byQuery x').2 z) _ e a j0 m').map (fun k => (k,tape (byQuery x').2 z (hashAt (j0,m')))) =
                      (absorb (tape (byQuery x).2 z) _ e a j0 m').map (fun k => (k,tape (byQuery x).2 z (hashAt (j0,m'))))
                    rw [htape.1 m']
                    have hrt : ∀ t : Fin 3, root (nodes (tape (byQuery x').2 z)) j0 t =
                        root (nodes (tape (byQuery x).2 z)) j0 t := fun t => htape.2 t (.inr 0)
                    unfold absorb contents
                    simp only [hraw,hrt]
                · rw [if_neg hdisc,if_neg hdisc]
        · rfl
        · rfl
        · rfl
  unfold report8Skip
  dsimp only
  change observe8 e (coeffRelation a.statement D)
      (fun idx => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x').2 idx))
      vt (renderPayment e a (byQuery x').2) Online.failed (fun _ => .failedSeed)
      (7 - i.val) (fun k => (byQuery x').1 ⟨i.val + 1 + k.val,by omega⟩) (List.replicate (i.val + 1) Reason.circle) =
    observe8 e (coeffRelation a.statement D)
      (fun idx => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 idx))
      vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
      (7 - i.val) (fun k => (byQuery x).1 ⟨i.val + 1 + k.val,by omega⟩) (List.replicate (i.val + 1) Reason.circle)
  have h1 : (fun k : Fin (7 - i.val) => (byQuery x').1 ⟨i.val + 1 + k.val,by omega⟩) =
      (fun k : Fin (7 - i.val) => (byQuery x').1 ⟨8 - (7 - i.val) + k.val,by omega⟩) := by
    funext k; apply congrArg (byQuery x').1; apply Fin.ext; dsimp only; omega
  have h2 : (fun k : Fin (7 - i.val) => (byQuery x).1 ⟨i.val + 1 + k.val,by omega⟩) =
      (fun k : Fin (7 - i.val) => (byQuery x).1 ⟨8 - (7 - i.val) + k.val,by omega⟩) := by
    funext k; apply congrArg (byQuery x).1; apply Fin.ext; dsimp only; omega
  rw [h1,h2]
  exact hrec (7 - i.val) le_rfl (List.replicate (i.val + 1) Reason.circle) (by simp; omega)

/-- On any live, non-winning attempt `i`, `report8` takes at most TWO values: `.failedScan` or `report8Skip ... i x`! -/
theorem report8_two_outcomes (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (actOf : ActiveFn)
    (x : AllWords) (i : Fin 8) (hal : attemptLive e x i) (hnw : ¬ wonAttempt e x i) :
    report8 e (renderPayment e a) D vt (realFamily e a D actOf) x = .failedScan ∨
    report8 e (renderPayment e a) D vt (realFamily e a D actOf) x = report8Skip e a D vt actOf i x := by
  have hstep : ∀ (rem : ℕ) (hrem : rem ≤ i.val) (rs : List Reason),
      rs.length = i.val - rem →
      observe8 e (coeffRelation a.statement D)
        (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k))
        vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        (8 - (i.val - rem)) (fun k => (byQuery x).1 ⟨(i.val - rem) + k.val,by omega⟩) rs =
      observe8 e (coeffRelation a.statement D)
        (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k))
        vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        (8 - i.val) (fun k => (byQuery x).1 ⟨i.val + k.val,by omega⟩) (List.replicate i.val Reason.circle) := by
    intro rem
    induction rem with
    | zero =>
      intro _ rs hlen
      simp only [Nat.sub_zero] at hlen ⊢
      exact observe8_rs_length e _ _ vt _
        (fun rs₁ rs₂ z b v hl => by simp only [renderPayment,assemble,hl])
        _ (fun _ _ _ => rfl) _ (fun _ _ => rfl)
        (8 - i.val) _ rs _ (by simp [hlen])
    | succ rem ih =>
      intro hrem rs hlen
      let st : ℕ := i.val - (rem + 1)
      have hst_lt : st < i.val := by dsimp only [st]; omega
      have hst_succ : st + 1 = i.val - rem := by dsimp only [st]; omega
      let j : Fin 8 := ⟨st,by omega⟩
      have hprev := hal.2 j hst_lt
      obtain ⟨h1,h2,h3,hus⟩ := (supply_ok_iff e (byQuery x).1 j).mp hprev.1
      obtain ⟨hx0,hx1,hy⟩ := (usable_iff_readVec e ((byQuery x).1 j).2.1).mp hus
      have h8 : 8 - st = (8 - (i.val - rem)) + 1 := by omega
      have hcast : ∀ (m : ℕ) (hm : m = 8 - st) (t : Fin m → Observer.Sample),
          (∀ k : Fin m, t k = (byQuery x).1 ⟨st + k.val,by omega⟩) →
          observe8 e (coeffRelation a.statement D)
            (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k))
            vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) m t rs =
          observe8 e (coeffRelation a.statement D)
            (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k))
            vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
            (8 - st) (fun k => (byQuery x).1 ⟨st + k.val,by omega⟩) rs := by
        intro m hm t ht; subst hm; congr 1; funext k; exact ht k
      change observe8 e (coeffRelation a.statement D)
        (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k))
        vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        (8 - st) (fun k => (byQuery x).1 ⟨st + k.val,by omega⟩) rs = _
      rw [← hcast ((8 - (i.val - rem)) + 1) h8.symm (fun k => (byQuery x).1 ⟨st + k.val,by omega⟩) (fun _ => rfl)]
      rw [observe8]
      have h0j : (⟨st + (0 : Fin ((8 - (i.val - rem)) + 1)).val,by omega⟩ : Fin 8) = j := Fin.ext (by simp [j])
      simp only [h0j,if_neg h1,if_neg h2,if_neg h3,Observer.readVec,dif_pos hx0,dif_pos hx1,dif_pos hy]
      cases hchk : StrictRank.check e node ((byQuery x).1 j).2.2 with
      | inl r =>
        have htail : (Fin.tail fun k : Fin ((8 - (i.val - rem)) + 1) => (byQuery x).1 ⟨st + k.val,by omega⟩) =
            (fun k : Fin (8 - (i.val - rem)) => (byQuery x).1 ⟨(i.val - rem) + k.val,by omega⟩) := by
          funext k; apply congrArg (byQuery x).1; apply Fin.ext; simp only [Fin.val_succ]; omega
        rw [htail]
        exact ih (by omega) (rs ++ [r]) (by simp [hlen]; omega)
      | inr _ =>
        have hbad := hprev.2; rw [hchk] at hbad; simp at hbad
  have hrep_at_i : report8 e (renderPayment e a) D vt (realFamily e a D actOf) x =
      observe8 e (coeffRelation a.statement D)
        (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k))
        vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        (8 - i.val) (fun k => (byQuery x).1 ⟨i.val + k.val,by omega⟩) (List.replicate i.val Reason.circle) := by
    have h0 := hstep i.val le_rfl [] (by simp)
    have hcast0 : ∀ (z : ℕ) (hz : z = 0),
        observe8 e (coeffRelation a.statement D)
          (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k))
          vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
          (8 - z) (fun k => (byQuery x).1 ⟨z + k.val,by omega⟩) [] =
        report8 e (renderPayment e a) D vt (realFamily e a D actOf) x := by
      intro z hz; subst hz; unfold report8 projected8; rfl
    exact (hcast0 (i.val - i.val) (Nat.sub_self i.val)).symm.trans h0
  rw [hrep_at_i]
  have h8i : 8 - i.val = (7 - i.val) + 1 := by omega
  have hcast : ∀ (m : ℕ) (hm : m = 8 - i.val) (t : Fin m → Observer.Sample),
      (∀ k : Fin m, t k = (byQuery x).1 ⟨i.val + k.val,by omega⟩) →
      observe8 e (coeffRelation a.statement D)
        (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k))
        vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) m t (List.replicate i.val Reason.circle) =
      observe8 e (coeffRelation a.statement D)
        (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k))
        vt (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        (8 - i.val) (fun k => (byQuery x).1 ⟨i.val + k.val,by omega⟩) (List.replicate i.val Reason.circle) := by
    intro m hm t ht; subst hm; congr 1; funext k; exact ht k
  rw [← hcast ((7 - i.val) + 1) h8i.symm (fun k => (byQuery x).1 ⟨i.val + k.val,by omega⟩) (fun _ => rfl)]
  obtain ⟨h1,h2,h3,hus⟩ := (supply_ok_iff e (byQuery x).1 i).mp hal.1
  obtain ⟨hx0,hx1,hy⟩ := (usable_iff_readVec e ((byQuery x).1 i).2.1).mp hus
  rw [observe8]
  have h0i : (⟨i.val + (0 : Fin ((7 - i.val) + 1)).val,by omega⟩ : Fin 8) = i := Fin.ext (by simp)
  simp only [h0i,if_neg h1,if_neg h2,if_neg h3,Observer.readVec,dif_pos hx0,dif_pos hx1,dif_pos hy]
  cases hchk : StrictRank.check e node ((byQuery x).1 i).2.2 with
  | inl r =>
    right
    unfold report8Skip
    have htail : (Fin.tail fun k : Fin ((7 - i.val) + 1) => (byQuery x).1 ⟨i.val + k.val,by omega⟩) =
        (fun k : Fin (7 - i.val) => (byQuery x).1 ⟨i.val + 1 + k.val,by omega⟩) := by
      funext k; apply congrArg (byQuery x).1; apply Fin.ext; simp only [Fin.val_succ]; omega
    rw [htail]
    exact observe8_rs_length e _ _ vt _
      (fun rs₁ rs₂ z b v hl => by simp only [renderPayment,assemble,hl])
      _ (fun _ _ _ => rfl) _ (fun _ _ => rfl)
      (7 - i.val) _ _ _ (by simp)
  | inr opt =>
    cases opt with
    | none => left; rfl
    | some z =>
      have hz := check_inr_some_eq e _ _ hchk
      subst hz
      exact False.elim (hnw ⟨hal,hchk⟩)

/-! ### Ideal trace invariance and override helpers -/

/-- `traceIdealOverride`: ideal trace where payment `target` (when reached) uses fixed outcome `oFix`. -/
def traceIdealOverride {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i)) :
    {n r : ℕ} → Client I V n r → Store → CoinsFor n r → ℕ → ℕ → Outcome → IdealTrace I n r
  | _,_,.done _,_,_,_,_,_ => ⟨fun _ => none,fun _ => start,fun _ => 0,fun _ => none,fun _ => start,fun _ => .failedSeed⟩
  | _,_,.ask b k,h,y,pDone,target,oFix =>
    let ans := response R h b (y.2 0)
    let sub := traceIdealOverride R e a w8 (k ans) (save R h b (y.2 0)) (y.1,Fin.tail y.2) pDone target oFix
    ⟨Fin.cons (some b) sub.askKey,Fin.cons h sub.askStore,Fin.cons pDone sub.askPay,
     sub.payReq,sub.payStore,sub.payOut⟩
  | _,_,.pay i k,h,y,pDone,target,oFix =>
    let o := if pDone = target then oFix
             else report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
    let sub := traceIdealOverride R e a w8 (k (serialise o)) (publish h o) (Fin.tail y.1,y.2) (pDone + 1) target oFix
    ⟨sub.askKey,sub.askStore,sub.askPay,Fin.cons (some i) sub.payReq,Fin.cons h sub.payStore,Fin.cons o sub.payOut⟩

theorem traceIdealOverride_indep_target {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y₁ y₂ : CoinsFor n r) (pDone target : ℕ) (oFix : Outcome)
    (h2 : y₁.2 = y₂.2)
    (h1 : ∀ m : Fin n, pDone + m.val ≠ target → y₁.1 m = y₂.1 m) :
    traceIdealOverride R e a w8 t h0 y₁ pDone target oFix =
    traceIdealOverride R e a w8 t h0 y₂ pDone target oFix := by
  induction t generalizing h0 pDone with
  | done v => rfl
  | ask b k ih =>
    have h02 : y₁.2 0 = y₂.2 0 := congrFun h2 0
    have htail2 : Fin.tail y₁.2 = Fin.tail y₂.2 := by rw [h2]
    have hsub := ih (response R h0 b (y₁.2 0)) (save R h0 b (y₁.2 0))
      (y₁.1,Fin.tail y₁.2) (y₂.1,Fin.tail y₂.2) pDone htail2 h1
    dsimp only [traceIdealOverride]
    rw [hsub,h02]
  | pay i k ih =>
    have htail1 : ∀ m' : Fin _, (pDone + 1) + m'.val ≠ target → Fin.tail y₁.1 m' = Fin.tail y₂.1 m' :=
      fun m' hne => h1 m'.succ (by simp only [Fin.val_succ]; omega)
    by_cases heq : pDone = target
    · have hsub := ih (serialise oFix) (publish h0 oFix) (Fin.tail y₁.1,y₁.2) (Fin.tail y₂.1,y₂.2)
        (pDone + 1) h2 htail1
      dsimp only [traceIdealOverride]
      rw [if_pos heq,if_pos heq,hsub]
    · have hy0 : y₁.1 0 = y₂.1 0 := h1 0 (by simp; omega)
      let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y₁.1 0)
      have hsub := ih (serialise o) (publish h0 o) (Fin.tail y₁.1,y₁.2) (Fin.tail y₂.1,y₂.2)
        (pDone + 1) h2 htail1
      dsimp only [traceIdealOverride]
      rw [if_neg heq,if_neg heq]
      change IdealTrace.mk
        (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1) target oFix).askKey
        (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1) target oFix).askStore
        (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1) target oFix).askPay
        (Fin.cons (some i) (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1) target oFix).payReq)
        (Fin.cons h0 (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1) target oFix).payStore)
        (Fin.cons o (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1) target oFix).payOut) = _
      rw [hsub]
      simp only [o,hy0]

theorem traceIdealOverride_askPay_ge {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsFor n r) (pDone target : ℕ) (oFix : Outcome) :
    ∀ j : Fin r, (traceIdealOverride R e a w8 t h0 y pDone target oFix).askKey j ≠ none →
      pDone ≤ (traceIdealOverride R e a w8 t h0 y pDone target oFix).askPay j := by
  induction t generalizing h0 pDone with
  | done v => intro j hj; exact False.elim (hj rfl)
  | ask b k ih =>
    intro j hj
    refine Fin.cases (fun _ => le_rfl) (fun j' hj' => ih _ _ _ _ j' hj') j hj
  | pay i k ih =>
    intro j hj
    exact Nat.le_of_succ_le (ih _ _ _ (pDone + 1) j hj)

theorem traceIdealOverride_eq_before {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsFor n r) (pDone target : ℕ) (oFix : Outcome) :
    (∀ j : Fin r,
      ((traceIdeal R e a w8 t h0 y pDone).askKey j ≠ none ∧ (traceIdeal R e a w8 t h0 y pDone).askPay j ≤ target) ↔
      ((traceIdealOverride R e a w8 t h0 y pDone target oFix).askKey j ≠ none ∧
       (traceIdealOverride R e a w8 t h0 y pDone target oFix).askPay j ≤ target)) ∧
    (∀ j : Fin r, (traceIdeal R e a w8 t h0 y pDone).askKey j ≠ none →
      (traceIdeal R e a w8 t h0 y pDone).askPay j ≤ target →
      (traceIdeal R e a w8 t h0 y pDone).askKey j = (traceIdealOverride R e a w8 t h0 y pDone target oFix).askKey j ∧
      (traceIdeal R e a w8 t h0 y pDone).askStore j = (traceIdealOverride R e a w8 t h0 y pDone target oFix).askStore j ∧
      (traceIdeal R e a w8 t h0 y pDone).askPay j = (traceIdealOverride R e a w8 t h0 y pDone target oFix).askPay j) ∧
    (∀ m : Fin n, pDone + m.val ≤ target →
      (traceIdeal R e a w8 t h0 y pDone).payReq m = (traceIdealOverride R e a w8 t h0 y pDone target oFix).payReq m) := by
  induction t generalizing h0 pDone with
  | done v =>
    refine ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun m => Fin.elim0 m⟩
  | ask b k ih =>
    have hsub := ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
    refine ⟨fun j => Fin.cases Iff.rfl hsub.1 j,
            fun j => Fin.cases (fun _ _ => ⟨rfl,rfl,rfl⟩) hsub.2.1 j,
            hsub.2.2⟩
  | pay i k ih =>
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
    by_cases hlt : pDone < target
    · have hne : pDone ≠ target := ne_of_lt hlt
      have hsub := ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)
      have heq_ov : traceIdealOverride R e a w8 (.pay i k) h0 y pDone target oFix =
          ⟨(traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).askKey,
           (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).askStore,
           (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).askPay,
           Fin.cons (some i) (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).payReq,
           Fin.cons h0 (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).payStore,
           Fin.cons o (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).payOut⟩ := by
        dsimp only [traceIdealOverride]; rw [if_neg hne]
      rw [heq_ov]
      refine ⟨hsub.1,hsub.2.1,fun m => Fin.cases (fun _ => rfl) (fun m' hm' => hsub.2.2 m' (by simp at hm'; omega)) m⟩
    · refine ⟨?_,?_,?_⟩
      · intro j
        constructor
        · intro ⟨hne,hle⟩
          dsimp only [traceIdeal] at hne hle
          have hge := (traceIdeal_mono R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).2.2 j hne
          dsimp only [o] at hge; omega
        · intro ⟨hne,hle⟩
          dsimp only [traceIdealOverride] at hne hle
          have hge := traceIdealOverride_askPay_ge R e a w8 (k (serialise _)) (publish h0 _)
            (Fin.tail y.1,y.2) (pDone + 1) target oFix j hne
          omega
      · intro j hne hle
        dsimp only [traceIdeal] at hne hle
        have hge := (traceIdeal_mono R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).2.2 j hne
        dsimp only [o] at hge; omega
      · intro m hm
        refine Fin.cases (fun _ => rfl) (fun m' hm' => by simp only [Fin.val_succ] at hm'; omega) m hm

theorem traceIdealOverride_eq_of_eq {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsFor n r) (pDone target : ℕ) (oFix : Outcome)
    (heq : ∀ (m : Fin n) (idx : I), pDone + m.val = target →
      (traceIdeal R e a w8 t h0 y pDone).payReq m = some idx →
      report8 e (renderPayment e (a idx)) (w8 idx).1 (w8 idx).2.1 (w8 idx).2.2 (y.1 m) = oFix) :
    traceIdealOverride R e a w8 t h0 y pDone target oFix =
    traceIdeal R e a w8 t h0 y pDone := by
  induction t generalizing h0 pDone with
  | done v => rfl
  | ask b k ih =>
    have hsub := ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone heq
    dsimp only [traceIdealOverride,traceIdeal]
    rw [hsub]
  | pay i k ih =>
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
    have htail : ∀ (m' : Fin _) (idx : I), (pDone + 1) + m'.val = target →
        (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).payReq m' = some idx →
        report8 e (renderPayment e (a idx)) (w8 idx).1 (w8 idx).2.1 (w8 idx).2.2 (Fin.tail y.1 m') = oFix :=
      fun m' idx hsum hreq => heq m'.succ idx (by simp only [Fin.val_succ]; omega) hreq
    have hsub := ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) htail
    by_cases hp : pDone = target
    · have ho : o = oFix := heq 0 i (by simp [hp]) rfl
      dsimp only [traceIdealOverride,traceIdeal]
      rw [if_pos hp]
      change IdealTrace.mk
        (traceIdealOverride R e a w8 (k (serialise oFix)) (publish h0 oFix) (Fin.tail y.1,y.2) (pDone + 1) target oFix).askKey
        (traceIdealOverride R e a w8 (k (serialise oFix)) (publish h0 oFix) (Fin.tail y.1,y.2) (pDone + 1) target oFix).askStore
        (traceIdealOverride R e a w8 (k (serialise oFix)) (publish h0 oFix) (Fin.tail y.1,y.2) (pDone + 1) target oFix).askPay
        (Fin.cons (some i) (traceIdealOverride R e a w8 (k (serialise oFix)) (publish h0 oFix) (Fin.tail y.1,y.2) (pDone + 1) target oFix).payReq)
        (Fin.cons h0 (traceIdealOverride R e a w8 (k (serialise oFix)) (publish h0 oFix) (Fin.tail y.1,y.2) (pDone + 1) target oFix).payStore)
        (Fin.cons oFix (traceIdealOverride R e a w8 (k (serialise oFix)) (publish h0 oFix) (Fin.tail y.1,y.2) (pDone + 1) target oFix).payOut) = _
      rw [← ho] at hsub
      rw [← ho,hsub]
    · dsimp only [traceIdealOverride,traceIdeal]
      rw [if_neg hp]
      change IdealTrace.mk
        (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).askKey
        (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).askStore
        (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).askPay
        (Fin.cons (some i) (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).payReq)
        (Fin.cons h0 (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).payStore)
        (Fin.cons o (traceIdealOverride R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) target oFix).payOut) = _
      rw [hsub]

theorem traceIdeal_eq_of_payOut_eq {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y₁ y₂ : CoinsFor n r) (pDone : ℕ)
    (h2 : y₁.2 = y₂.2)
    (h1 : ∀ m : Fin n, ∀ idx : I,
      report8 e (renderPayment e (a idx)) (w8 idx).1 (w8 idx).2.1 (w8 idx).2.2 (y₁.1 m) =
      report8 e (renderPayment e (a idx)) (w8 idx).1 (w8 idx).2.1 (w8 idx).2.2 (y₂.1 m)) :
    traceIdeal R e a w8 t h0 y₁ pDone = traceIdeal R e a w8 t h0 y₂ pDone := by
  induction t generalizing h0 pDone with
  | done v => rfl
  | ask b k ih =>
    have h02 : y₁.2 0 = y₂.2 0 := congrFun h2 0
    have htail2 : Fin.tail y₁.2 = Fin.tail y₂.2 := by rw [h2]
    have hsub := ih (response R h0 b (y₁.2 0)) (save R h0 b (y₁.2 0))
      (y₁.1,Fin.tail y₁.2) (y₂.1,Fin.tail y₂.2) pDone htail2 h1
    dsimp only [traceIdeal]
    rw [hsub,h02]
  | pay i k ih =>
    have ho : report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y₁.1 0) =
        report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y₂.1 0) := h1 0 i
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y₁.1 0)
    have hsub := ih (serialise o) (publish h0 o) (Fin.tail y₁.1,y₁.2) (Fin.tail y₂.1,y₂.2)
      (pDone + 1) h2 (fun m' idx => h1 m'.succ idx)
    dsimp only [traceIdeal]
    change IdealTrace.mk
      (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).askKey
      (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).askStore
      (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).askPay
      (Fin.cons (some i) (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).payReq)
      (Fin.cons h0 (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).payStore)
      (Fin.cons o (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).payOut) = _
    rw [hsub]
    simp only [o,ho]

theorem traceIdeal_ask_indep_ge {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y₁ y₂ : CoinsFor n r) (pDone : ℕ) (j : Fin r)
    (h1 : y₁.1 = y₂.1) (h2 : ∀ j' : Fin r, j' < j → y₁.2 j' = y₂.2 j') :
    (traceIdeal R e a w8 t h0 y₁ pDone).askKey j = (traceIdeal R e a w8 t h0 y₂ pDone).askKey j ∧
    (traceIdeal R e a w8 t h0 y₁ pDone).askStore j = (traceIdeal R e a w8 t h0 y₂ pDone).askStore j ∧
    (traceIdeal R e a w8 t h0 y₁ pDone).askPay j = (traceIdeal R e a w8 t h0 y₂ pDone).askPay j := by
  induction t generalizing h0 pDone with
  | done v => exact Fin.elim0 j
  | ask b k ih =>
    refine Fin.cases ?_ ?_ j h2
    · intro _; exact ⟨rfl,rfl,rfl⟩
    · intro j' hj'
      have h02 : y₁.2 0 = y₂.2 0 := hj' 0 (Fin.succ_pos j')
      have hsub := ih (response R h0 b (y₁.2 0)) (save R h0 b (y₁.2 0))
        (y₁.1,Fin.tail y₁.2) (y₂.1,Fin.tail y₂.2) pDone j' h1
        (fun k' hk' => hj' k'.succ (Fin.succ_lt_succ_iff.mpr hk'))
      simp only [traceIdeal,Fin.cons_succ,h02] at hsub ⊢
      exact hsub
  | pay i k ih =>
    have hy0 : y₁.1 0 = y₂.1 0 := congrFun h1 0
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y₁.1 0)
    have hsub := ih (serialise o) (publish h0 o) (Fin.tail y₁.1,y₁.2) (Fin.tail y₂.1,y₂.2)
      (pDone + 1) j (by rw [h1]) h2
    dsimp only [traceIdeal]
    rw [← hy0]; exact hsub

/-! ### Deterministic digest extractors for `origin2` and `marked2` -/

def leafDigest (b : Bytes) : Digest := digest b (b.length - 32)
def leftDigest (b : Bytes) : Digest := digest b 2
def rightDigest (b : Bytes) : Digest := digest b 34

def markedDigest (b : Bytes) : Digest :=
  if h : ∃ o : Op, extent o b.length then digest b (offset h.choose) else 0

theorem markedDigest_eq (b : Bytes) (o : Op) (hext : extent o b.length) :
    markedDigest b = digest b (offset o) := by
  have hex : ∃ o' : Op, extent o' b.length := ⟨o,hext⟩
  unfold markedDigest
  rw [dif_pos hex]
  obtain ⟨_,hoff⟩ := classes hex.choose o b.length hex.choose_spec hext
  exact congrArg (digest b) hoff

/-! ### Probability bounds for all eight bad events `B1`..`B4e` -/

section BadBounds
variable {I V : Type} {n r : ℕ} (U : Finset Bytes) (e : Fin orderF ≃ F)
  (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
  (w8 : ∀ i, Witness8 (statement (family i)))
  (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)

local notation "μ" => uniformOfFintype (CoinsFor n r)
local notation "trOf" => traceIdeal U e (statement ∘ family) w8 t start
local notation "trOv" => traceIdealOverride U e (statement ∘ family) w8 t start

/-- Helper: `B1` probability bound `≤ (n * internal)^2 / radix`. -/
theorem prob_B1 :
    chance μ (B1 (n := n) (r := r)) ≤ ((n * internal : ℝ) ^ 2) / (radix : ℝ) := by
  have hsub : ∀ y : CoinsFor n r, B1 y →
      ∃ p : (Fin n × Fin internal) × (Fin n × Fin internal),
        p.1 ≠ p.2 ∧ y.1 p.1.1 p.1.2 = y.1 p.2.1 p.2.2 := by
    rintro y ⟨m₁,m₂,s₁,s₂,hne,heq⟩; exact ⟨((m₁,s₁),(m₂,s₂)),hne,heq⟩
  refine (chance_mono_uniform hsub).trans ?_
  refine (chance_exists_fintype _).trans ?_
  have hterm : ∀ p : (Fin n × Fin internal) × (Fin n × Fin internal),
      chance μ (fun y => p.1 ≠ p.2 ∧ y.1 p.1.1 p.1.2 = y.1 p.2.1 p.2.2) ≤ 1 / (radix : ℝ) := by
    intro ⟨⟨m₁,s₁⟩,⟨m₂,s₂⟩⟩
    by_cases hne : (m₁,s₁) = (m₂,s₂)
    · have h0 : chance μ (fun y => (m₁,s₁) ≠ (m₂,s₂) ∧ y.1 m₁ s₁ = y.1 m₂ s₂) = 0 := by
        rw [chance_uniform_eq]
        have : Finset.univ.filter (fun y : CoinsFor n r => (m₁,s₁) ≠ (m₂,s₂) ∧ y.1 m₁ s₁ = y.1 m₂ s₂) = ∅ := by
          ext y; simp [hne]
        rw [this,Finset.card_empty,Nat.cast_zero,zero_div]
      rw [h0]; exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · have h1 := chance_guess1_adapt (n := n) (r := r) (fun _ => True)
        (fun _ => .inl (m₁,s₁)) (fun y => y.1 m₂ s₂)
        (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fun y d => getCoord_setCoord_ne y (c₁ := .inl (m₁,s₁)) (c₂ := .inl (m₂,s₂))
          (fun h => hne (Sum.inl.inj h)) d)
      have heq : (fun y : CoinsFor n r => (m₁,s₁) ≠ (m₂,s₂) ∧ y.1 m₁ s₁ = y.1 m₂ s₂) =
          (fun y => True ∧ getCoord y (.inl (m₁,s₁)) = y.1 m₂ s₂) := by
        funext y; exact propext ⟨fun h => ⟨trivial,h.2⟩,fun h => ⟨hne,h.2⟩⟩
      rw [heq,h1]
      exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

/-- Adaptive frontier-leaf index `(i_w, u)` determined by `(t : Fin 3, idx : Fin 21, bit : Bool)`
from `(byQuery x).1` and `(coinsAt e x).ok`, completely invariant under all leaf salts! -/
def frontierTarget (e : Fin orderF ≃ F) (x : AllWords) (trIdx : Fin 3) (idx : Fin 21) (bit : Bool) :
    Fin 8 × Leaf :=
  if h : ∃ i : Fin 8, wonAttempt e x i ∧ (chooseSet ((byQuery x).1 i).2.2.1.2).isSome then
    let i := h.choose
    let q := (chooseSet ((byQuery x).1 i).2.2.1.2).get h.choose_spec.2
    let loc := location trIdx (IOP.order q idx).val
    let base := 2 * (loc / 2) + if bit then 1 else 0
    have hlt : base < N := by
      have hloc := location_lt trIdx (IOP.order q idx).val
      have hN : N = 2 ^ 21 := rfl
      cases bit <;> simp only [base,Bool.false_eq_true,if_false,if_true] <;> rw [hN] at hloc ⊢ <;> omega
    (i,⟨base,hlt⟩)
  else (0,0)

theorem frontierTarget_indep_treeSlot (x : AllWords) (trIdx : Fin 3) (idx : Fin 21) (bit : Bool)
    (t0 : Forest.Tree) (a0 : Leaf ⊕ Vertex) (d : Digest) :
    frontierTarget e (Function.update x (treeSlot (t0,a0)) d) trIdx idx bit =
    frontierTarget e x trIdx idx bit := by
  have hq := update_treeSlot_byQuery_fst x t0 a0 d
  have hok := update_treeSlot_coinsAt_ok e x t0 a0 d
  have hwon : ∀ i, wonAttempt e (Function.update x (treeSlot (t0,a0)) d) i ↔ wonAttempt e x i := fun i => by
    simp only [wonAttempt,attemptLive,hq,hok]
  unfold frontierTarget
  by_cases h : ∃ i : Fin 8, wonAttempt e x i ∧ (chooseSet ((byQuery x).1 i).2.2.1.2).isSome
  · have h' : ∃ i : Fin 8, wonAttempt e (Function.update x (treeSlot (t0,a0)) d) i ∧
        (chooseSet ((byQuery (Function.update x (treeSlot (t0,a0)) d)).1 i).2.2.1.2).isSome := by
      simpa only [hwon,hq] using h
    rw [dif_pos h',dif_pos h]
    have hich : h'.choose = h.choose :=
      wonAttempt_unique e x ((hwon _).mp h'.choose_spec.1) h.choose_spec.1
    apply Prod.ext
    · exact hich
    · apply Fin.ext; dsimp only
      have hqeq : (chooseSet ((byQuery (Function.update x (treeSlot (t0,a0)) d)).1 h'.choose).2.2.1.2).get h'.choose_spec.2 =
          (chooseSet ((byQuery x).1 h.choose).2.2.1.2).get h.choose_spec.2 := by
        apply Option.some.inj
        rw [Option.some_get,Option.some_get,hich]
        exact congrArg (fun b => chooseSet (b h.choose).2.2.1.2) hq
      rw [hqeq]
  · have h' : ¬ ∃ i : Fin 8, wonAttempt e (Function.update x (treeSlot (t0,a0)) d) i ∧
        (chooseSet ((byQuery (Function.update x (treeSlot (t0,a0)) d)).1 i).2.2.1.2).isSome := by
      simpa only [hwon,hq] using h
    rw [dif_neg h',dif_neg h]

theorem frontierTarget_covers (x : AllWords) (i : Fin 8) (trIdx : Fin 3) (u : Leaf)
    (hfr : isFrontierLeaf e x i trIdx u) :
    ∃ (idx : Fin 21) (bit : Bool), frontierTarget e x trIdx idx bit = (i,u) := by
  obtain ⟨hwon,q,hq,ln,hln,hdiv⟩ := hfr
  obtain ⟨idx,hidx⟩ := (IOP.order q).surjective ⟨ln,hln⟩
  have hsome : (chooseSet ((byQuery x).1 i).2.2.1.2).isSome = true := by rw [hq]; rfl
  have hex : ∃ i' : Fin 8, wonAttempt e x i' ∧ (chooseSet ((byQuery x).1 i').2.2.1.2).isSome :=
    ⟨i,hwon,hsome⟩
  have hich : hex.choose = i := wonAttempt_unique e x hex.choose_spec.1 hwon
  let bit : Bool := decide (u.val % 2 = 1)
  refine ⟨idx,bit,?_⟩
  unfold frontierTarget
  rw [dif_pos hex]
  have hq_eq : (chooseSet ((byQuery x).1 hex.choose).2.2.1.2).get hex.choose_spec.2 = q := by
    have h1 : chooseSet ((byQuery x).1 hex.choose).2.2.1.2 = some q := by rw [hich,hq]
    exact Option.some.inj (by rw [← h1,Option.some_get])
  apply Prod.ext
  · exact hich
  · apply Fin.ext
    dsimp only
    rw [hq_eq,hidx]
    change 2 * (location trIdx ln / 2) + (if decide (u.val % 2 = 1) then 1 else 0) = u.val
    rw [hdiv]
    by_cases hodd : u.val % 2 = 1 <;> simp [hodd] <;> omega

/-- `B2` probability bound: `≤ 126 * n * r / radix`. -/
theorem prob_B2 (hw8 : w8 = witness8Of e family w actOf) :
    chance μ (B2 U e family w8 t) ≤ 126 * (n : ℝ) * (r : ℝ) / (radix : ℝ) := by
  -- Parametrize every frontier leaf by `(j, m, trIdx, idx, bit) : Fin r × Fin n × Fin 3 × Fin 21 × Bool`!
  let Ev (j : Fin r) (m : Fin n) (trIdx : Fin 3) (idx : Fin 21) (bit : Bool) (y : CoinsFor n r) : Prop :=
    let iu := frontierTarget e (y.1 m) trIdx idx bit
    let tr := trOf y 0
    (tr.askKey j ≠ none ∧ (tr.askPay j ≤ m.val ∨ ¬ isOpenedLeaf e (y.1 m) iu.1 trIdx iu.2)) ∧
    getCoord y (.inl (m,treeSlot ((iu.1,trIdx),.inl iu.2))) = leafDigest ((tr.askKey j).getD [])
  have hsub : ∀ y : CoinsFor n r, B2 U e family w8 t y →
      ∃ p : Fin r × Fin n × Fin 3 × Fin 21 × Bool, Ev p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 y := by
    rintro y ⟨j,b,m,i,trIdx,u,hak,hfr,hor,ho⟩
    obtain ⟨idx,bit,htgt⟩ := frontierTarget_covers e (y.1 m) i trIdx u hfr
    refine ⟨(j,m,trIdx,idx,bit),?_⟩
    dsimp only [Ev]
    rw [htgt]
    simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho
    refine ⟨⟨by rw [hak]; exact nofun,hor⟩,?_⟩
    change y.1 m (treeSlot ((i,trIdx),.inl u)) = leafDigest (( (trOf y 0).askKey j ).getD [])
    rw [hak,Option.getD_some]
    exact ho.2.symm
  refine (chance_mono_uniform hsub).trans ?_
  refine (chance_exists_fintype _).trans ?_
  have hterm : ∀ p : Fin r × Fin n × Fin 3 × Fin 21 × Bool,
      chance μ (Ev p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ≤ 1 / (radix : ℝ) := by
    intro ⟨j,m,trIdx,idx,bit⟩
    let c : CoinsFor n r → Coord n r := fun y =>
      let iu := frontierTarget e (y.1 m) trIdx idx bit
      .inl (m,treeSlot ((iu.1,trIdx),.inl iu.2))
    let E : CoinsFor n r → Prop := fun y =>
      let iu := frontierTarget e (y.1 m) trIdx idx bit
      let tr := trOf y 0
      tr.askKey j ≠ none ∧ (tr.askPay j ≤ m.val ∨ ¬ isOpenedLeaf e (y.1 m) iu.1 trIdx iu.2)
    let f : CoinsFor n r → Digest := fun y =>
      let iu := frontierTarget e (y.1 m) trIdx idx bit
      if isOpenedLeaf e (y.1 m) iu.1 trIdx iu.2 then
        leafDigest (((trOv y 0 m.val .failedScan).askKey j).getD [])
      else
        leafDigest (((trOf y 0).askKey j).getD [])
    have hc_inv : ∀ y d, c (setCoord y (c y) d) = c y := fun y d => by
      dsimp only [c,setCoord]
      rw [Function.update_self,frontierTarget_indep_treeSlot]
    have hop_inv : ∀ y d,
        isOpenedLeaf e ((setCoord y (c y) d).1 m) (frontierTarget e ((setCoord y (c y) d).1 m) trIdx idx bit).1 trIdx
          (frontierTarget e ((setCoord y (c y) d).1 m) trIdx idx bit).2 ↔
        isOpenedLeaf e (y.1 m) (frontierTarget e (y.1 m) trIdx idx bit).1 trIdx
          (frontierTarget e (y.1 m) trIdx idx bit).2 := fun y d => by
      dsimp only [c,setCoord]
      rw [Function.update_self,frontierTarget_indep_treeSlot]
      simp only [isOpenedLeaf,wonAttempt,attemptLive,
        update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
    have htr_unop : ∀ y d, ¬ isOpenedLeaf e (y.1 m) (frontierTarget e (y.1 m) trIdx idx bit).1 trIdx
        (frontierTarget e (y.1 m) trIdx idx bit).2 →
        trOf (setCoord y (c y) d) 0 = trOf y 0 := fun y d hnop => by
      apply traceIdeal_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'
          dsimp only [c,setCoord]; rw [Function.update_self]
          have hw8i : w8 idx' = witness8Of e family w actOf idx' := congrFun hw8 idx'
          rw [hw8i]; dsimp only [witness8Of]
          exact report8_indep_unopened_salt e (statement (family idx')) (w idx').1 (toCoeffTrace (w idx').2.1) (actOf idx')
            (y.1 m') _ trIdx _ d hnop
        · dsimp only [c,setCoord]; rw [Function.update_of_ne hm']
    have htrOv_inv : ∀ y d, trOv (setCoord y (c y) d) 0 m.val .failedScan = trOv y 0 m.val .failedScan :=
      fun y d => by
        apply traceIdealOverride_indep_target
        · rfl
        · intro m' hne
          have hm' : m' ≠ m := fun h => hne (by rw [h]; simp)
          dsimp only [c,setCoord]; rw [Function.update_of_ne hm']
    have hE_inv : ∀ y d, E (setCoord y (c y) d) ↔ E y := fun y d => by
      let iu := frontierTarget e (y.1 m) trIdx idx bit
      let iu' := frontierTarget e ((setCoord y (c y) d).1 m) trIdx idx bit
      by_cases hop : isOpenedLeaf e (y.1 m) iu.1 trIdx iu.2
      · have hop' : isOpenedLeaf e ((setCoord y (c y) d).1 m) iu'.1 trIdx iu'.2 := (hop_inv y d).mpr hop
        dsimp only [E]
        have h1 : ((trOf (setCoord y (c y) d) 0).askKey j ≠ none ∧
            ((trOf (setCoord y (c y) d) 0).askPay j ≤ m.val ∨
             ¬ isOpenedLeaf e ((setCoord y (c y) d).1 m) iu'.1 trIdx iu'.2)) ↔
            ((trOf (setCoord y (c y) d) 0).askKey j ≠ none ∧
             (trOf (setCoord y (c y) d) 0).askPay j ≤ m.val) := by
          simp only [hop',not_true_eq_false,or_false]
        have h2 : ((trOf y 0).askKey j ≠ none ∧
            ((trOf y 0).askPay j ≤ m.val ∨ ¬ isOpenedLeaf e (y.1 m) iu.1 trIdx iu.2)) ↔
            ((trOf y 0).askKey j ≠ none ∧ (trOf y 0).askPay j ≤ m.val) := by
          simp only [hop,not_true_eq_false,or_false]
        change ((trOf (setCoord y (c y) d) 0).askKey j ≠ none ∧
            ((trOf (setCoord y (c y) d) 0).askPay j ≤ m.val ∨
             ¬ isOpenedLeaf e ((setCoord y (c y) d).1 m) iu'.1 trIdx iu'.2)) ↔
          ((trOf y 0).askKey j ≠ none ∧
            ((trOf y 0).askPay j ≤ m.val ∨ ¬ isOpenedLeaf e (y.1 m) iu.1 trIdx iu.2))
        rw [h1,h2,
          (traceIdealOverride_eq_before U e (statement ∘ family) w8 t start (setCoord y (c y) d) 0 m.val .failedScan).1 j,
          (traceIdealOverride_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).1 j,
          htrOv_inv y d]
      · have hop' : ¬ isOpenedLeaf e ((setCoord y (c y) d).1 m) iu'.1 trIdx iu'.2 := mt (hop_inv y d).mp hop
        dsimp only [E]
        change ((trOf (setCoord y (c y) d) 0).askKey j ≠ none ∧
            ((trOf (setCoord y (c y) d) 0).askPay j ≤ m.val ∨
             ¬ isOpenedLeaf e ((setCoord y (c y) d).1 m) iu'.1 trIdx iu'.2)) ↔
          ((trOf y 0).askKey j ≠ none ∧
            ((trOf y 0).askPay j ≤ m.val ∨ ¬ isOpenedLeaf e (y.1 m) iu.1 trIdx iu.2))
        rw [htr_unop y d hop]
        simp only [hop,hop',not_false_eq_true,or_true]
    have hf_inv : ∀ y d, f (setCoord y (c y) d) = f y := fun y d => by
      by_cases hop : isOpenedLeaf e (y.1 m) (frontierTarget e (y.1 m) trIdx idx bit).1 trIdx
          (frontierTarget e (y.1 m) trIdx idx bit).2
      · have hop' := (hop_inv y d).mpr hop
        dsimp only [f]
        rw [if_pos hop',if_pos hop,htrOv_inv y d]
      · have hop' : ¬ isOpenedLeaf e ((setCoord y (c y) d).1 m) _ trIdx _ := mt (hop_inv y d).mp hop
        dsimp only [f]
        rw [if_neg hop',if_neg hop,htr_unop y d hop]
    have himp : ∀ y, Ev j m trIdx idx bit y → E y ∧ getCoord y (c y) = f y := fun y ⟨hE,hg⟩ => by
      refine ⟨hE,?_⟩
      dsimp only [f]
      by_cases hop : isOpenedLeaf e (y.1 m) (frontierTarget e (y.1 m) trIdx idx bit).1 trIdx
          (frontierTarget e (y.1 m) trIdx idx bit).2
      · rw [if_pos hop]
        have hle : (trOf y 0).askPay j ≤ m.val := hE.2.resolve_right (not_not.mpr hop)
        have hkeq := ((traceIdealOverride_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.1 j hE.1 hle).1
        rw [← hkeq]; exact hg
      · rw [if_neg hop]; exact hg
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess1_adapt E c f hE_inv hc_inv hf_inv]
    exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

/-- `B3` probability bound: `≤ 491 * (∑ i : Fin 8, (Trial.Four.cost)^i) * n * r / radix`. -/
theorem prob_B3 (hw8 : w8 = witness8Of e family w actOf) :
    chance μ (B3 U e family w8 t) ≤
      491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) * (r : ℝ) / (radix : ℝ) := by
  -- Split `marked2`'s witness `p₂` into root (`treeAt i 0 0`, 1 slot) vs transcript (`readAt i rIdx`, 245 slots)!
  let B3Root (j : Fin r) (m : Fin n) (i : Fin 8) (y : CoinsFor n r) : Prop :=
    let tr := trOf y 0
    attemptLive e (y.1 m) i ∧ tr.askKey j ≠ none ∧
    (tr.askPay j ≤ m.val ∨ ¬ wonAttempt e (y.1 m) i) ∧
    y.1 m (Online.slot (treeAt i 0 0)) = markedDigest ((tr.askKey j).getD [])
  let B3Read (j : Fin r) (m : Fin n) (i : Fin 8) (rIdx : Fin 245) (y : CoinsFor n r) : Prop :=
    let tr := trOf y 0
    attemptLive e (y.1 m) i ∧ tr.askKey j ≠ none ∧
    (tr.askPay j ≤ m.val ∨ ¬ wonAttempt e (y.1 m) i) ∧
    y.1 m (hashAt (i,rIdx)) = markedDigest ((tr.askKey j).getD [])
  have hsub : ∀ y : CoinsFor n r, B3 U e family w8 t y →
      (∃ p : Fin r × Fin n × Fin 8, B3Root p.1 p.2.1 p.2.2 y) ∨
      (∃ p : Fin r × Fin n × Fin 8 × Fin 245, B3Read p.1 p.2.1 p.2.2.1 p.2.2.2 y) := by
    rintro y ⟨j,b,m,i,k,hak,hal,hor,⟨_,o₂,p₂,hp₂,hext₂,hdig₂⟩⟩
    have hmd : markedDigest (( (trOf y 0).askKey j ).getD []) = y.1 m (Online.slot p₂) := by
      rw [hak,Option.getD_some,markedDigest_eq b o₂ hext₂,hdig₂]
    rcases hp₂ with rfl | ⟨rIdx,rfl⟩
    · left; exact ⟨(j,m,i),hal,by rw [hak]; exact nofun,hor,hmd.symm⟩
    · right; exact ⟨(j,m,i,rIdx),hal,by rw [hak]; exact nofun,hor,hmd.symm⟩
  refine (chance_mono_uniform hsub).trans ((chance_union_uniform _ _).trans ?_)
  -- Bound `B3Root`: each `(j, m, i)` has prob `≤ (Trial.Four.cost)^i / radix`
  have hroot_term : ∀ p : Fin r × Fin n × Fin 8,
      chance μ (B3Root p.1 p.2.1 p.2.2) ≤ (Trial.Four.cost : ℝ) ^ p.2.2.val / (radix : ℝ) := by
    intro ⟨j,m,i⟩
    let c : CoinsFor n r → Coord n r := fun _ => .inl (m,Online.slot (treeAt i 0 0))
    let E : CoinsFor n r → Prop := fun y => attemptLive e (y.1 m) i
    let f : CoinsFor n r → Digest := fun y =>
      if wonAttempt e (y.1 m) i then
        markedDigest (((trOv y 0 m.val .failedScan).askKey j).getD [])
      else
        markedDigest (((trOf y 0).askKey j).getD [])
    have hslot : Online.slot (treeAt i 0 0) = treeSlot ((i,0),.inr 0) := rfl
    have hE_inv : ∀ y d, E (setCoord y (c y) d) ↔ E y := fun y d => by
      dsimp only [E,c,setCoord]; rw [Function.update_self,hslot]
      simp only [attemptLive,update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
    have hwon_inv : ∀ y d, wonAttempt e ((setCoord y (c y) d).1 m) i ↔ wonAttempt e (y.1 m) i := fun y d => by
      dsimp only [c,setCoord]; rw [Function.update_self,hslot]
      simp only [wonAttempt,attemptLive,update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
    have htrOv_inv : ∀ y d, trOv (setCoord y (c y) d) 0 m.val .failedScan = trOv y 0 m.val .failedScan :=
      fun y d => traceIdealOverride_indep_target _ _ _ _ _ _ _ _ _ _ _ rfl
        (fun m' hne => by
          have hm' : m' ≠ m := fun h => hne (by rw [h]; simp)
          dsimp only [c,setCoord]; rw [Function.update_of_ne hm'])
    have htr_nw : ∀ y d, ¬ wonAttempt e (y.1 m) i → trOf (setCoord y (c y) d) 0 = trOf y 0 := fun y d hnw => by
      apply traceIdeal_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'
          dsimp only [c,setCoord]; rw [Function.update_self]
          have hw8i : w8 idx' = witness8Of e family w actOf idx' := congrFun hw8 idx'
          rw [hw8i]; dsimp only [witness8Of]
          exact report8_indep_nonwin_root e (statement (family idx')) (w idx').1 (toCoeffTrace (w idx').2.1) (actOf idx') (y.1 m') i d hnw
        · dsimp only [c,setCoord]; rw [Function.update_of_ne hm']
    have hf_inv : ∀ y d, f (setCoord y (c y) d) = f y := fun y d => by
      by_cases hw : wonAttempt e (y.1 m) i
      · have hw' := (hwon_inv y d).mpr hw
        dsimp only [f]; rw [if_pos hw',if_pos hw,htrOv_inv y d]
      · have hw' : ¬ wonAttempt e ((setCoord y (c y) d).1 m) i := mt (hwon_inv y d).mp hw
        dsimp only [f]; rw [if_neg hw',if_neg hw,htr_nw y d hw]
    have himp : ∀ y, B3Root j m i y → E y ∧ getCoord y (c y) = f y := fun y ⟨hal,hne,hor,hg⟩ => by
      refine ⟨hal,?_⟩
      dsimp only [f,c,getCoord]
      by_cases hw : wonAttempt e (y.1 m) i
      · rw [if_pos hw]
        have hle : (trOf y 0).askPay j ≤ m.val := hor.resolve_right (not_not.mpr hw)
        have hkeq := ((traceIdealOverride_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.1 j hne hle).1
        rw [← hkeq]; exact hg
      · rw [if_neg hw]; exact hg
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess1_adapt E c f hE_inv (fun _ _ => rfl) hf_inv]
    exact div_le_div_of_nonneg_right (attemptLive_prob e m i) (Nat.cast_nonneg _)
  -- Bound `B3Read`: each `(j, m, i, rIdx)` has prob `≤ 2 * (Trial.Four.cost)^i / radix`
  have hread_term : ∀ p : Fin r × Fin n × Fin 8 × Fin 245,
      chance μ (B3Read p.1 p.2.1 p.2.2.1 p.2.2.2) ≤ 2 * (Trial.Four.cost : ℝ) ^ p.2.2.1.val / (radix : ℝ) := by
    intro ⟨j,m,i,rIdx⟩
    let c : CoinsFor n r → Coord n r := fun _ => .inl (m,hashAt (i,rIdx))
    let E : CoinsFor n r → Prop := fun y => attemptLive e (y.1 m) i
    let f₁ : CoinsFor n r → Digest := fun y =>
      markedDigest (((trOv y 0 m.val .failedScan).askKey j).getD [])
    let f₂ : CoinsFor n r → Digest := fun y =>
      match (trOv y 0 m.val .failedScan).payReq m with
      | none => 0
      | some idx =>
        markedDigest (((trOv y 0 m.val
          (report8Skip e (statement (family idx)) (w idx).1 (toCoeffTrace (w idx).2.1) (actOf idx) i (y.1 m))).askKey j).getD [])
    have hE_inv : ∀ y d, E (setCoord y (c y) d) ↔ E y := fun y d => by
      dsimp only [E,c,setCoord]; rw [Function.update_self]
      exact update_hashAt_attemptLive e (y.1 m) i rIdx d
    have htrOv_inv : ∀ y d o, trOv (setCoord y (c y) d) 0 m.val o = trOv y 0 m.val o :=
      fun y d o => traceIdealOverride_indep_target _ _ _ _ _ _ _ _ _ _ o rfl
        (fun m' hne => by
          have hm' : m' ≠ m := fun h => hne (by rw [h]; simp)
          dsimp only [c,setCoord]; rw [Function.update_of_ne hm'])
    have hf₁_inv : ∀ y d, f₁ (setCoord y (c y) d) = f₁ y := fun y d => by
      dsimp only [f₁]; rw [htrOv_inv y d .failedScan]
    have hf₂_inv : ∀ y d, f₂ (setCoord y (c y) d) = f₂ y := fun y d => by
      dsimp only [f₂]
      rw [htrOv_inv y d .failedScan]
      cases (trOv y 0 m.val .failedScan).payReq m with
      | none => rfl
      | some idx =>
        dsimp only [c,setCoord]
        rw [Function.update_self,report8Skip_indep_hashAt]
        have := htrOv_inv y d (report8Skip e (statement (family idx)) (w idx).1 (toCoeffTrace (w idx).2.1) (actOf idx) i (y.1 m))
        dsimp only [c,setCoord] at this
        rw [this]
    have himp : ∀ y, B3Read j m i rIdx y →
        (E y ∧ getCoord y (c y) = f₁ y) ∨ (E y ∧ getCoord y (c y) = f₂ y) := by
      rintro y ⟨hal,hne,hor,hg⟩
      by_cases hle : (trOf y 0).askPay j ≤ m.val
      · left
        refine ⟨hal,?_⟩
        have hkeq := ((traceIdealOverride_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.1 j hne hle).1
        dsimp only [c,getCoord,f₁]; rw [← hkeq]; exact hg
      · have hnw : ¬ wonAttempt e (y.1 m) i := hor.resolve_left hle
        -- Since `m.val < askPay j` and `askKey j ≠ none`, payment `m` was executed!
        have hreq_ne : (trOf y 0).payReq m ≠ none := by
          -- If `payReq m = none`, then `askPay j ≤ m.val` (client never ran `m + 1` payments)!
          have hge_pay : ∀ {n' r' : ℕ} (t' : Client I V n' r') (h0 : Store) (y' : CoinsFor n' r') (pD : ℕ)
              (m' : Fin n') (j' : Fin r'),
              (traceIdeal U e (statement ∘ family) w8 t' h0 y' pD).askKey j' ≠ none →
              pD + m'.val < (traceIdeal U e (statement ∘ family) w8 t' h0 y' pD).askPay j' →
              (traceIdeal U e (statement ∘ family) w8 t' h0 y' pD).payReq m' ≠ none := by
            intro n' r' t'
            induction t' with
            | done v => intro _ _ _ _ j'; exact Fin.elim0 j'
            | ask b k ih =>
              intro h0 y' pD m' j'
              refine Fin.cases ?_ ?_ j'
              · intro _ hlt; simp only [traceIdeal,Fin.cons_zero] at hlt; omega
              · intro j'' hj'' hlt'; exact ih _ _ _ _ m' j'' hj'' hlt'
            | pay idx' k ih =>
              intro h0 y' pD m' j'
              refine Fin.cases ?_ ?_ m'
              · intro _ _; simp [traceIdeal]
              · intro m'' hj' hlt'
                dsimp only [traceIdeal] at hj' hlt'
                simp only [Fin.val_succ] at hlt'
                exact ih _ _ _ (pD + 1) m'' j' hj' (by omega)
          exact hge_pay t start y 0 m j hne (by simp; omega)
        obtain ⟨idx,hidx⟩ := Option.ne_none_iff_exists'.mp hreq_ne
        have hidx_ov : (trOv y 0 m.val .failedScan).payReq m = some idx := by
          rw [← (traceIdealOverride_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.2 m (by simp),hidx]
        have hw8i : w8 idx = witness8Of e family w actOf idx := congrFun hw8 idx
        have htwo := report8_two_outcomes e (statement (family idx)) (w idx).1 (toCoeffTrace (w idx).2.1) (actOf idx) (y.1 m) i hal hnw
        have hrep_eq : report8 e (renderPayment e (statement (family idx))) (w8 idx).1 (w8 idx).2.1 (w8 idx).2.2 (y.1 m) =
            report8 e (renderPayment e (statement (family idx))) (w idx).1 (toCoeffTrace (w idx).2.1)
              (realFamily e (statement (family idx)) (w idx).1 (actOf idx)) (y.1 m) :=
          (report8_eq_of_w8_eq (congrFun hw8 idx).symm (y.1 m)).symm
        rcases htwo with hfs | hsk
        · left
          refine ⟨hal,?_⟩
          have hov : trOv y 0 m.val .failedScan = trOf y 0 := by
            apply traceIdealOverride_eq_of_eq
            intro m' idx' hm' hreq'
            have hm_eq : m' = m := Fin.ext (by simp at hm'; exact hm')
            subst hm_eq
            obtain rfl := Option.some.inj (hidx.symm.trans hreq')
            exact hrep_eq.trans hfs
          dsimp only [c,getCoord,f₁]; rw [hov]; exact hg
        · right
          refine ⟨hal,?_⟩
          let oSk := report8Skip e (statement (family idx)) (w idx).1 (toCoeffTrace (w idx).2.1) (actOf idx) i (y.1 m)
          have hov : trOv y 0 m.val oSk = trOf y 0 := by
            apply traceIdealOverride_eq_of_eq
            intro m' idx' hm' hreq'
            have hm_eq : m' = m := Fin.ext (by simp at hm'; exact hm')
            subst hm_eq
            obtain rfl := Option.some.inj (hidx.symm.trans hreq')
            exact hrep_eq.trans hsk
          dsimp only [c,getCoord,f₂]; rw [hidx_ov]; dsimp only; rw [hov]; exact hg
    refine (chance_mono_uniform himp).trans ((chance_union_uniform _ _).trans ?_)
    rw [chance_guess1_adapt E c f₁ hE_inv (fun _ _ => rfl) hf₁_inv,
        chance_guess1_adapt E c f₂ hE_inv (fun _ _ => rfl) hf₂_inv]
    have hprob := attemptLive_prob (n := n) (r := r) e m i
    have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
    have h1 := div_le_div_of_nonneg_right hprob hrad
    dsimp only [E] at *
    rw [mul_div_assoc]
    linarith
  have hsum1 : chance μ (fun y => ∃ p : Fin r × Fin n × Fin 8, B3Root p.1 p.2.1 p.2.2 y) ≤
      (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) * (r : ℝ) / (radix : ℝ) := by
    refine (chance_exists_fintype _).trans ((Finset.sum_le_sum fun p _ => hroot_term p).trans ?_)
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div]
    ring_nf; exact le_rfl
  have hsum2 : chance μ (fun y => ∃ p : Fin r × Fin n × Fin 8 × Fin 245, B3Read p.1 p.2.1 p.2.2.1 p.2.2.2 y) ≤
      490 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) * (r : ℝ) / (radix : ℝ) := by
    refine (chance_exists_fintype _).trans ((Finset.sum_le_sum fun p _ => hread_term p).trans ?_)
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      div_eq_mul_inv,mul_assoc,← Finset.mul_sum,← Finset.sum_mul]
    ring_nf; exact le_rfl
  calc chance μ (fun y => ∃ p : Fin r × Fin n × Fin 8, B3Root p.1 p.2.1 p.2.2 y) +
        chance μ (fun y => ∃ p : Fin r × Fin n × Fin 8 × Fin 245, B3Read p.1 p.2.1 p.2.2.1 p.2.2.2 y)
      ≤ (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
        490 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) * (r : ℝ) / (radix : ℝ) :=
        add_le_add hsum1 hsum2
    _ = 491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) * (r : ℝ) / (radix : ℝ) := by ring

/-- Helper: height-1 parents `qp : Parent` with `N / 2 - 1 ≤ qp.val` have cardinality `N / 2`. -/
def height1Parents : Finset Parent :=
  Finset.univ.filter (fun qp : Parent => N / 2 - 1 ≤ qp.val)

theorem card_height1Parents : height1Parents.card = N / 2 := by
  have hbij : height1Parents.card = Fintype.card (Fin (N / 2)) := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine
        { toFun := fun ⟨qp,hq⟩ =>
            ⟨qp.val - (N / 2 - 1),by
              have h1 := (Finset.mem_filter.mp hq).2
              have h2 := qp.isLt
              unfold N at h1 h2 ⊢
              omega⟩
          invFun := fun k =>
            ⟨⟨N / 2 - 1 + k.val,by have hk := k.isLt; unfold N at hk ⊢; omega⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only; omega⟩⟩
          left_inv := fun ⟨qp,hq⟩ => by
            apply Subtype.ext; apply Fin.ext
            have h1 := (Finset.mem_filter.mp hq).2
            dsimp only; omega
          right_inv := fun k => by apply Fin.ext; dsimp only; omega }
  rw [hbij,Fintype.card_fin]

/-- Left and right leaf indices of a height-1 parent `qp` (`N / 2 - 1 ≤ qp.val`). -/
theorem height1_children_leaves (qp : Parent) (hq : N / 2 - 1 ≤ qp.val) :
    ∃ uL uR : Leaf, uL ≠ uR ∧
      Forest.left qp = vertex (.inl uL) ∧ Forest.right qp = vertex (.inl uR) := by
  obtain ⟨uL,hL⟩ := (left_is_leaf_iff qp).mpr hq
  obtain ⟨uR,hR⟩ := (right_is_leaf_iff qp).mpr hq
  refine ⟨uL,uR,fun heq => ?_,hL,hR⟩
  subst heq
  have := hL.trans hR.symm
  have hv := congrArg Fin.val this
  change 2 * qp.val + 1 = 2 * qp.val + 2 at hv
  omega

/-- `B4a` probability bound: `≤ n * 24 * (N / 2) * r^2 / radix^2`. -/
theorem prob_B4a (hw8 : w8 = witness8Of e family w actOf) :
    chance μ (B4a U e family w8 t) ≤
      (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ)^2 / ((radix : ℝ)^2) := by
  let S := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 8)) ×ˢ
    (Finset.univ : Finset (Fin 3)) ×ˢ height1Parents ×ˢ
    (Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin r))
  let Ev (p : Fin n × Fin 8 × Fin 3 × Parent × Fin r × Fin r) (y : CoinsFor n r) : Prop :=
    let ⟨m,i,trIdx,qp,jL,jR⟩ := p
    let tr := trOf y 0
    N / 2 - 1 ≤ qp.val ∧ isDeepLeaf e (y.1 m) (treeAt i trIdx (Forest.left qp)) ∧
    (∃ bL, tr.askKey jL = some bL ∧ origin2 (y.1 m) bL (treeAt i trIdx (Forest.left qp))) ∧
    (∃ bR, tr.askKey jR = some bR ∧ origin2 (y.1 m) bR (treeAt i trIdx (Forest.right qp)))
  have hsub : ∀ y, B4a U e family w8 t y → ∃ p ∈ S, Ev p y := by
    rintro y ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩
    exact ⟨(m,i,trIdx,qp,jL,jR),by simp [S,height1Parents]; omega,hq,hdeepL,⟨bL,haL,hoL⟩,⟨bR,haR,hoR⟩⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_finset S Ev).trans ?_)
  have hterm : ∀ p ∈ S, chance μ (Ev p) ≤ 1 / ((radix : ℝ)^2) := by
    rintro ⟨m,i,trIdx,qp,jL,jR⟩ hp
    simp only [S,Finset.mem_product,Finset.mem_univ,true_and,height1Parents,Finset.mem_filter] at hp
    have hq : N / 2 - 1 ≤ qp.val := by omega
    obtain ⟨uL,uR,hne_u,hL,hR⟩ := height1_children_leaves qp hq
    let c₁ : CoinsFor n r → Coord n r := fun _ => .inl (m,treeSlot ((i,trIdx),.inl uL))
    let c₂ : CoinsFor n r → Coord n r := fun _ => .inl (m,treeSlot ((i,trIdx),.inl uR))
    let E : CoinsFor n r → Prop := fun y =>
      isDeepLeaf e (y.1 m) (treeAt i trIdx (vertex (.inl uL)))
    let f₁ : CoinsFor n r → Digest := fun y => leafDigest (((trOf y 0).askKey jL).getD [])
    let f₂ : CoinsFor n r → Digest := fun y => leafDigest (((trOf y 0).askKey jR).getD [])
    have hne_c : ∀ y, E y → c₁ y ≠ c₂ y := fun _ _ h =>
      hne_u (Sum.inl.inj (Prod.mk.inj (treeSlot_injective (Prod.mk.inj (Sum.inl.inj h)).2)).2)
    have hnot_open : ∀ y, E y → ¬ isOpenedLeaf e (y.1 m) i trIdx uL ∧ ¬ isOpenedLeaf e (y.1 m) i trIdx uR := by
      intro y hdlL
      have hdlR : isDeepLeaf e (y.1 m) (treeAt i trIdx (vertex (.inl uR))) := by
        rw [← hR]; exact (left_right_deep_iff e (y.1 m) i trIdx qp).mp (by rw [hL]; exact hdlL)
      have hnfL : ¬ isFrontierLeaf e (y.1 m) i trIdx uL := by
        obtain ⟨i',t',u',heq,hnf⟩ := hdlL
        have h1 := Prod.mk.inj (Sum.inl.inj heq)
        rcases Prod.mk.inj h1.1 with ⟨rfl,rfl⟩
        obtain rfl := Sum.inl.inj (vertex.injective h1.2)
        exact hnf
      have hnfR : ¬ isFrontierLeaf e (y.1 m) i trIdx uR := by
        obtain ⟨i',t',u',heq,hnf⟩ := hdlR
        have h1 := Prod.mk.inj (Sum.inl.inj heq)
        rcases Prod.mk.inj h1.1 with ⟨rfl,rfl⟩
        obtain rfl := Sum.inl.inj (vertex.injective h1.2)
        exact hnf
      exact ⟨fun ⟨hw,q,hq',ln,hln,hloc⟩ => hnfL ⟨hw,q,hq',ln,hln,by rw [hloc]⟩,
             fun ⟨hw,q,hq',ln,hln,hloc⟩ => hnfR ⟨hw,q,hq',ln,hln,by rw [hloc]⟩⟩
    have hE₁ : ∀ y d, E (setCoord y (c₁ y) d) ↔ E y := fun y d => by
      dsimp only [E,c₁,setCoord]; rw [Function.update_self]
      simp only [isDeepLeaf,isFrontierLeaf,wonAttempt,attemptLive,
        update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
    have hE₂ : ∀ y d, E (setCoord y (c₂ y) d) ↔ E y := fun y d => by
      dsimp only [E,c₂,setCoord]; rw [Function.update_self]
      simp only [isDeepLeaf,isFrontierLeaf,wonAttempt,attemptLive,
        update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
    -- Use `f₁', f₂'` gated by `E y` (returning `0` when `¬ E y`) so invariance holds unconditionally!
    let f₁' : CoinsFor n r → Digest := fun y => if E y then f₁ y else 0
    let f₂' : CoinsFor n r → Digest := fun y => if E y then f₂ y else 0
    have htr_inv₁ : ∀ y d, E y → trOf (setCoord y (c₁ y) d) 0 = trOf y 0 := fun y d hEy => by
      apply traceIdeal_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'
          dsimp only [c₁,setCoord]; rw [Function.update_self]
          have hw8i : w8 idx' = witness8Of e family w actOf idx' := congrFun hw8 idx'
          rw [hw8i]; dsimp only [witness8Of]
          exact report8_indep_unopened_salt e (statement (family idx')) (w idx').1 (toCoeffTrace (w idx').2.1) (actOf idx')
            (y.1 m') i trIdx uL d (hnot_open y hEy).1
        · dsimp only [c₁,setCoord]; rw [Function.update_of_ne hm']
    have htr_inv₂ : ∀ y d, E y → trOf (setCoord y (c₂ y) d) 0 = trOf y 0 := fun y d hEy => by
      apply traceIdeal_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'
          dsimp only [c₂,setCoord]; rw [Function.update_self]
          have hw8i : w8 idx' = witness8Of e family w actOf idx' := congrFun hw8 idx'
          rw [hw8i]; dsimp only [witness8Of]
          exact report8_indep_unopened_salt e (statement (family idx')) (w idx').1 (toCoeffTrace (w idx').2.1) (actOf idx')
            (y.1 m') i trIdx uR d (hnot_open y hEy).2
        · dsimp only [c₂,setCoord]; rw [Function.update_of_ne hm']
    have hf₁₁ : ∀ y d, f₁' (setCoord y (c₁ y) d) = f₁' y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₁',f₁]; rw [if_pos ((hE₁ y d).mpr hEy),if_pos hEy,htr_inv₁ y d hEy]
      · dsimp only [f₁']; rw [if_neg (mt (hE₁ y d).mp hEy),if_neg hEy]
    have hf₁₂ : ∀ y d, f₁' (setCoord y (c₂ y) d) = f₁' y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₁',f₁]; rw [if_pos ((hE₂ y d).mpr hEy),if_pos hEy,htr_inv₂ y d hEy]
      · dsimp only [f₁']; rw [if_neg (mt (hE₂ y d).mp hEy),if_neg hEy]
    have hf₂₁ : ∀ y d, f₂' (setCoord y (c₁ y) d) = f₂' y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₂',f₂]; rw [if_pos ((hE₁ y d).mpr hEy),if_pos hEy,htr_inv₁ y d hEy]
      · dsimp only [f₂']; rw [if_neg (mt (hE₁ y d).mp hEy),if_neg hEy]
    have hf₂₂ : ∀ y d, f₂' (setCoord y (c₂ y) d) = f₂' y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₂',f₂]; rw [if_pos ((hE₂ y d).mpr hEy),if_pos hEy,htr_inv₂ y d hEy]
      · dsimp only [f₂']; rw [if_neg (mt (hE₂ y d).mp hEy),if_neg hEy]
    have himp : ∀ y, Ev (m,i,trIdx,qp,jL,jR) y → E y ∧ getCoord y (c₁ y) = f₁' y ∧ getCoord y (c₂ y) = f₂' y := by
      rintro y ⟨_,hdeepL,⟨bL,haL,hoL⟩,⟨bR,haR,hoR⟩⟩
      have hEy : E y := by dsimp only [E]; rw [← hL]; exact hdeepL
      rw [hL] at hoL; rw [hR] at hoR
      simp only [origin2,treeAt,Equiv.symm_apply_apply] at hoL hoR
      refine ⟨hEy,?_,?_⟩
      · dsimp only [c₁,getCoord,f₁',f₁]; rw [if_pos hEy,haL,Option.getD_some]; exact hoL.2.symm
      · dsimp only [c₂,getCoord,f₂',f₂]; rw [if_pos hEy,haR,Option.getD_some]; exact hoR.2.symm
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess2_adapt E c₁ c₂ f₁' f₂' hne_c hE₁ hE₂
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf₁₁ hf₁₂ hf₂₁ hf₂₂]
    exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  simp only [S,Finset.card_product,Finset.card_univ,Fintype.card_fin,card_height1Parents]
  push_cast
  ring_nf; exact le_rfl

/-- `B4b` probability bound: `≤ 2 * n * 24 * (N / 2) * r^2 / radix^2`. -/
theorem prob_B4b (hw8 : w8 = witness8Of e family w actOf) :
    chance μ (B4b U e family w8 t) ≤
      2 * (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ)^2 / ((radix : ℝ)^2) := by
  let S := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ
    (Finset.univ : Finset (Fin 8)) ×ˢ (Finset.univ : Finset (Fin 3)) ×ˢ height1Parents ×ˢ
    (Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin r))
  let Ev (p : Bool × Fin n × Fin 8 × Fin 3 × Parent × Fin r × Fin r) (y : CoinsFor n r) : Prop :=
    let ⟨side,m,i,trIdx,qp,j₁,j₂⟩ := p
    let tr := trOf y 0
    N / 2 - 1 ≤ qp.val ∧ isDeepLeaf e (y.1 m) (treeAt i trIdx (Forest.left qp)) ∧
    ∃ b₁ b₂, tr.askKey j₁ = some b₁ ∧ tr.askKey j₂ = some b₂ ∧
      b₂.length = 66 ∧ b₂.head? = some 0x52 ∧
      if side then
        origin2 (y.1 m) b₁ (treeAt i trIdx (Forest.right qp)) ∧
        digest b₂ 2 = y.1 m (Online.slot (treeAt i trIdx (Forest.left qp)))
      else
        origin2 (y.1 m) b₁ (treeAt i trIdx (Forest.left qp)) ∧
        digest b₂ 34 = y.1 m (Online.slot (treeAt i trIdx (Forest.right qp)))
  have hsub : ∀ y, B4b U e family w8 t y → ∃ p ∈ S, Ev p y := by
    rintro y ⟨m,i,trIdx,qp,j₁,j₂,b₁,b₂,hq,hdeepL,ha1,ha2,hlen,hhd,hor⟩
    rcases hor with ⟨hoL,hdR⟩ | ⟨hoR,hdL⟩
    · exact ⟨(false,m,i,trIdx,qp,j₁,j₂),by simp [S,height1Parents]; omega,hq,hdeepL,b₁,b₂,ha1,ha2,hlen,hhd,hoL,hdR⟩
    · exact ⟨(true,m,i,trIdx,qp,j₁,j₂),by simp [S,height1Parents]; omega,hq,hdeepL,b₁,b₂,ha1,ha2,hlen,hhd,hoR,hdL⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_finset S Ev).trans ?_)
  have hterm : ∀ p ∈ S, chance μ (Ev p) ≤ 1 / ((radix : ℝ)^2) := by
    rintro ⟨side,m,i,trIdx,qp,j₁,j₂⟩ hp
    simp only [S,Finset.mem_product,Finset.mem_univ,true_and,height1Parents,Finset.mem_filter] at hp
    have hq : N / 2 - 1 ≤ qp.val := by omega
    obtain ⟨uL,uR,_,hL,hR⟩ := height1_children_leaves qp hq
    let uSalt : Leaf := if side then uR else uL
    let uOut : Leaf := if side then uL else uR
    let c₁ : CoinsFor n r → Coord n r := fun _ => .inl (m,treeSlot ((i,trIdx),.inl uSalt))
    let c₂ : CoinsFor n r → Coord n r := fun _ => .inl (m,Online.slot (treeAt i trIdx (vertex (.inl uOut))))
    let E : CoinsFor n r → Prop := fun y =>
      isDeepLeaf e (y.1 m) (treeAt i trIdx (vertex (.inl uL)))
    let f₁ : CoinsFor n r → Digest := fun y =>
      if E y then leafDigest (((trOf y 0).askKey j₁).getD []) else 0
    let f₂ : CoinsFor n r → Digest := fun y =>
      if E y then (if side then leftDigest else rightDigest) (((trOf y 0).askKey j₂).getD []) else 0
    have hne_c : ∀ y, E y → c₁ y ≠ c₂ y := fun _ _ h =>
      slot_ne_salt (i,trIdx) (i,trIdx) (vertex (.inl uOut)) uSalt (Prod.mk.inj (Sum.inl.inj h)).2.symm
    have hE₁ : ∀ y d, E (setCoord y (c₁ y) d) ↔ E y := fun y d => by
      dsimp only [E,c₁,setCoord]; rw [Function.update_self]
      simp only [isDeepLeaf,isFrontierLeaf,wonAttempt,attemptLive,
        update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
    have hE₂ : ∀ y d, E (setCoord y (c₂ y) d) ↔ E y := fun y d => by
      dsimp only [E,c₂,setCoord]; rw [Function.update_self]
      have hs : Online.slot (treeAt i trIdx (vertex (.inl uOut))) = treeSlot ((i,trIdx),.inr (vertex (.inl uOut))) := rfl
      rw [hs]
      simp only [isDeepLeaf,isFrontierLeaf,wonAttempt,attemptLive,
        update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
    have hdl_both : ∀ y, E y →
        isDeepLeaf e (y.1 m) (treeAt i trIdx (vertex (.inl uSalt))) ∧
        isDeepLeaf e (y.1 m) (treeAt i trIdx (vertex (.inl uOut))) := fun y hEy => by
      have hdlR : isDeepLeaf e (y.1 m) (treeAt i trIdx (vertex (.inl uR))) := by
        rw [← hR]; exact (left_right_deep_iff e (y.1 m) i trIdx qp).mp (by rw [hL]; exact hEy)
      cases side <;> simp only [uSalt,uOut,Bool.false_eq_true,if_false,if_true]
      · exact ⟨hEy,hdlR⟩
      · exact ⟨hdlR,hEy⟩
    have htr_inv₁ : ∀ y d, E y → trOf (setCoord y (c₁ y) d) 0 = trOf y 0 := fun y d hEy => by
      have hdlS := (hdl_both y hEy).1
      have hnop : ¬ isOpenedLeaf e (y.1 m) i trIdx uSalt := by
        obtain ⟨i',t',u',heq,hnf⟩ := hdlS
        have h1 := Prod.mk.inj (Sum.inl.inj heq)
        rcases Prod.mk.inj h1.1 with ⟨rfl,rfl⟩
        obtain rfl := Sum.inl.inj (vertex.injective h1.2)
        exact fun ⟨hw,q,hq',ln,hln,hloc⟩ => hnf ⟨hw,q,hq',ln,hln,by rw [hloc]⟩
      apply traceIdeal_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'
          dsimp only [c₁,setCoord]; rw [Function.update_self]
          have hw8i : w8 idx' = witness8Of e family w actOf idx' := congrFun hw8 idx'
          rw [hw8i]; dsimp only [witness8Of]
          exact report8_indep_unopened_salt e (statement (family idx')) (w idx').1 (toCoeffTrace (w idx').2.1) (actOf idx')
            (y.1 m') i trIdx uSalt d hnop
        · dsimp only [c₁,setCoord]; rw [Function.update_of_ne hm']
    have htr_inv₂ : ∀ y d, E y → trOf (setCoord y (c₂ y) d) 0 = trOf y 0 := fun y d hEy => by
      have hdlO := (hdl_both y hEy).2
      apply traceIdeal_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'
          dsimp only [c₂,setCoord]; rw [Function.update_self]
          have hw8i : w8 idx' = witness8Of e family w actOf idx' := congrFun hw8 idx'
          rw [hw8i]; dsimp only [witness8Of]
          symm
          apply report8_deepAgree
          intro s hs
          exact (Function.update_of_ne (fun heq => hs _ hdlO heq.symm) d (y.1 m')).symm
        · dsimp only [c₂,setCoord]; rw [Function.update_of_ne hm']
    have hf₁₁ : ∀ y d, f₁ (setCoord y (c₁ y) d) = f₁ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₁]; rw [if_pos ((hE₁ y d).mpr hEy),if_pos hEy,htr_inv₁ y d hEy]
      · dsimp only [f₁]; rw [if_neg (mt (hE₁ y d).mp hEy),if_neg hEy]
    have hf₁₂ : ∀ y d, f₁ (setCoord y (c₂ y) d) = f₁ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₁]; rw [if_pos ((hE₂ y d).mpr hEy),if_pos hEy,htr_inv₂ y d hEy]
      · dsimp only [f₁]; rw [if_neg (mt (hE₂ y d).mp hEy),if_neg hEy]
    have hf₂₁ : ∀ y d, f₂ (setCoord y (c₁ y) d) = f₂ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₂]; rw [if_pos ((hE₁ y d).mpr hEy),if_pos hEy,htr_inv₁ y d hEy]
      · dsimp only [f₂]; rw [if_neg (mt (hE₁ y d).mp hEy),if_neg hEy]
    have hf₂₂ : ∀ y d, f₂ (setCoord y (c₂ y) d) = f₂ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₂]; rw [if_pos ((hE₂ y d).mpr hEy),if_pos hEy,htr_inv₂ y d hEy]
      · dsimp only [f₂]; rw [if_neg (mt (hE₂ y d).mp hEy),if_neg hEy]
    have himp : ∀ y, Ev (side,m,i,trIdx,qp,j₁,j₂) y → E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y := by
      rintro y ⟨_,hdeepL,b₁,b₂,ha1,ha2,_,_,hcond⟩
      have hEy : E y := by dsimp only [E]; rw [← hL]; exact hdeepL
      refine ⟨hEy,?_,?_⟩
      · cases side <;> simp only [Bool.false_eq_true,if_false,if_true] at hcond
        · rw [hL] at hcond
          simp only [origin2,treeAt,Equiv.symm_apply_apply] at hcond
          dsimp only [c₁,getCoord,f₁,uSalt]; rw [if_pos hEy,ha1,Option.getD_some]; exact hcond.1.2.symm
        · rw [hR] at hcond
          simp only [origin2,treeAt,Equiv.symm_apply_apply] at hcond
          dsimp only [c₁,getCoord,f₁,uSalt]; rw [if_pos hEy,ha1,Option.getD_some]; exact hcond.1.2.symm
      · cases side <;> simp only [Bool.false_eq_true,if_false,if_true] at hcond
        · rw [hR] at hcond
          dsimp only [c₂,getCoord,f₂,uOut,rightDigest]; rw [if_pos hEy,ha2,Option.getD_some]; exact hcond.2.symm
        · rw [hL] at hcond
          dsimp only [c₂,getCoord,f₂,uOut,leftDigest]; rw [if_pos hEy,ha2,Option.getD_some]; exact hcond.2.symm
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess2_adapt E c₁ c₂ f₁ f₂ hne_c hE₁ hE₂
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf₁₁ hf₁₂ hf₂₁ hf₂₂]
    exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  simp only [S,Finset.card_product,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,card_height1Parents]
  push_cast
  ring_nf; exact le_rfl

/-- `B4c` probability bound: `≤ n * 24 * (N - 1) * r / radix^2`. -/
theorem prob_B4c (hw8 : w8 = witness8Of e family w actOf) :
    chance μ (B4c U e family w8 t) ≤
      (n : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * (r : ℝ) / ((radix : ℝ)^2) := by
  let Ev (p : Fin r × Fin n × Fin 8 × Fin 3 × Parent) (y : CoinsFor n r) : Prop :=
    let ⟨j,m,i,trIdx,qp⟩ := p
    let tr := trOf y 0
    ∃ b, tr.askKey j = some b ∧
      (tr.askPay j ≤ m.val ∨ ¬ isDisclosedParent e (y.1 m) i trIdx qp) ∧
      origin2 (y.1 m) b (treeAt i trIdx (vertex (.inr qp)))
  have hsub : ∀ y, B4c U e family w8 t y → ∃ p : Fin r × Fin n × Fin 8 × Fin 3 × Parent, Ev p y := by
    rintro y ⟨j,b,m,i,trIdx,qp,ha,hor,ho⟩
    exact ⟨(j,m,i,trIdx,qp),b,ha,hor,ho⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_fintype _).trans ?_)
  have hterm : ∀ p : Fin r × Fin n × Fin 8 × Fin 3 × Parent, chance μ (Ev p) ≤ 1 / ((radix : ℝ)^2) := by
    rintro ⟨j,m,i,trIdx,qp⟩
    let c₁ : CoinsFor n r → Coord n r := fun _ => .inl (m,Online.slot (treeAt i trIdx (Forest.left qp)))
    let c₂ : CoinsFor n r → Coord n r := fun _ => .inl (m,Online.slot (treeAt i trIdx (Forest.right qp)))
    let E : CoinsFor n r → Prop := fun _ => True
    let f₁ : CoinsFor n r → Digest := fun y =>
      if isDisclosedParent e (y.1 m) i trIdx qp then
        leftDigest (((trOv y 0 m.val .failedScan).askKey j).getD [])
      else
        leftDigest (((trOf y 0).askKey j).getD [])
    let f₂ : CoinsFor n r → Digest := fun y =>
      if isDisclosedParent e (y.1 m) i trIdx qp then
        rightDigest (((trOv y 0 m.val .failedScan).askKey j).getD [])
      else
        rightDigest (((trOf y 0).askKey j).getD [])
    have hne_c : ∀ y, E y → c₁ y ≠ c₂ y := fun _ _ h => by
      have heq := Prod.mk.inj (Sum.inl.inj (Online.distinct (Prod.mk.inj (Sum.inl.inj h)).2))
      have hv := congrArg Fin.val heq.2
      change 2 * qp.val + 1 = 2 * qp.val + 2 at hv; omega
    have hdp_inv₁ : ∀ y d, isDisclosedParent e ((setCoord y (c₁ y) d).1 m) i trIdx qp ↔
        isDisclosedParent e (y.1 m) i trIdx qp := fun y d => by
      dsimp only [c₁,setCoord]; rw [Function.update_self]
      have hs : Online.slot (treeAt i trIdx (Forest.left qp)) = treeSlot ((i,trIdx),.inr (Forest.left qp)) := rfl
      rw [hs]; simp only [isDisclosedParent,wonAttempt,attemptLive,update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
    have hdp_inv₂ : ∀ y d, isDisclosedParent e ((setCoord y (c₂ y) d).1 m) i trIdx qp ↔
        isDisclosedParent e (y.1 m) i trIdx qp := fun y d => by
      dsimp only [c₂,setCoord]; rw [Function.update_self]
      have hs : Online.slot (treeAt i trIdx (Forest.right qp)) = treeSlot ((i,trIdx),.inr (Forest.right qp)) := rfl
      rw [hs]; simp only [isDisclosedParent,wonAttempt,attemptLive,update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
    have htrOv_inv₁ : ∀ y d, trOv (setCoord y (c₁ y) d) 0 m.val .failedScan = trOv y 0 m.val .failedScan :=
      fun y d => traceIdealOverride_indep_target _ _ _ _ _ _ _ _ _ _ _ rfl
        (fun m' hne => by dsimp only [c₁,setCoord]; rw [Function.update_of_ne (fun h => hne (by rw [h]; simp))])
    have htrOv_inv₂ : ∀ y d, trOv (setCoord y (c₂ y) d) 0 m.val .failedScan = trOv y 0 m.val .failedScan :=
      fun y d => traceIdealOverride_indep_target _ _ _ _ _ _ _ _ _ _ _ rfl
        (fun m' hne => by dsimp only [c₂,setCoord]; rw [Function.update_of_ne (fun h => hne (by rw [h]; simp))])
    have htr_ndp₁ : ∀ y d, ¬ isDisclosedParent e (y.1 m) i trIdx qp →
        trOf (setCoord y (c₁ y) d) 0 = trOf y 0 := fun y d hndp => by
      apply traceIdeal_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'; dsimp only [c₁,setCoord]; rw [Function.update_self]
          have hw8i : w8 idx' = witness8Of e family w actOf idx' := congrFun hw8 idx'
          rw [hw8i]; dsimp only [witness8Of]
          exact report8_indep_undisclosed_child e (statement (family idx')) (w idx').1 (toCoeffTrace (w idx').2.1) (actOf idx')
            (y.1 m') i trIdx qp false d hndp
        · dsimp only [c₁,setCoord]; rw [Function.update_of_ne hm']
    have htr_ndp₂ : ∀ y d, ¬ isDisclosedParent e (y.1 m) i trIdx qp →
        trOf (setCoord y (c₂ y) d) 0 = trOf y 0 := fun y d hndp => by
      apply traceIdeal_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'; dsimp only [c₂,setCoord]; rw [Function.update_self]
          have hw8i : w8 idx' = witness8Of e family w actOf idx' := congrFun hw8 idx'
          rw [hw8i]; dsimp only [witness8Of]
          exact report8_indep_undisclosed_child e (statement (family idx')) (w idx').1 (toCoeffTrace (w idx').2.1) (actOf idx')
            (y.1 m') i trIdx qp true d hndp
        · dsimp only [c₂,setCoord]; rw [Function.update_of_ne hm']
    have hf₁₁ : ∀ y d, f₁ (setCoord y (c₁ y) d) = f₁ y := fun y d => by
      by_cases hdp : isDisclosedParent e (y.1 m) i trIdx qp
      · dsimp only [f₁]; rw [if_pos ((hdp_inv₁ y d).mpr hdp),if_pos hdp,htrOv_inv₁ y d]
      · dsimp only [f₁]; rw [if_neg (mt (hdp_inv₁ y d).mp hdp),if_neg hdp,htr_ndp₁ y d hdp]
    have hf₁₂ : ∀ y d, f₁ (setCoord y (c₂ y) d) = f₁ y := fun y d => by
      by_cases hdp : isDisclosedParent e (y.1 m) i trIdx qp
      · dsimp only [f₁]; rw [if_pos ((hdp_inv₂ y d).mpr hdp),if_pos hdp,htrOv_inv₂ y d]
      · dsimp only [f₁]; rw [if_neg (mt (hdp_inv₂ y d).mp hdp),if_neg hdp,htr_ndp₂ y d hdp]
    have hf₂₁ : ∀ y d, f₂ (setCoord y (c₁ y) d) = f₂ y := fun y d => by
      by_cases hdp : isDisclosedParent e (y.1 m) i trIdx qp
      · dsimp only [f₂]; rw [if_pos ((hdp_inv₁ y d).mpr hdp),if_pos hdp,htrOv_inv₁ y d]
      · dsimp only [f₂]; rw [if_neg (mt (hdp_inv₁ y d).mp hdp),if_neg hdp,htr_ndp₁ y d hdp]
    have hf₂₂ : ∀ y d, f₂ (setCoord y (c₂ y) d) = f₂ y := fun y d => by
      by_cases hdp : isDisclosedParent e (y.1 m) i trIdx qp
      · dsimp only [f₂]; rw [if_pos ((hdp_inv₂ y d).mpr hdp),if_pos hdp,htrOv_inv₂ y d]
      · dsimp only [f₂]; rw [if_neg (mt (hdp_inv₂ y d).mp hdp),if_neg hdp,htr_ndp₂ y d hdp]
    have himp : ∀ y, Ev (j,m,i,trIdx,qp) y → E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y := by
      rintro y ⟨b,ha,hor,ho⟩
      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho
      refine ⟨trivial,?_,?_⟩
      · dsimp only [c₁,getCoord,f₁,leftDigest]
        by_cases hdp : isDisclosedParent e (y.1 m) i trIdx qp
        · rw [if_pos hdp]
          have hle := hor.resolve_right (not_not.mpr hdp)
          have hkeq := ((traceIdealOverride_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.1 j (by rw [ha]; exact nofun) hle).1
          rw [← hkeq,ha,Option.getD_some]; exact ho.2.2.1.symm
        · rw [if_neg hdp,ha,Option.getD_some]; exact ho.2.2.1.symm
      · dsimp only [c₂,getCoord,f₂,rightDigest]
        by_cases hdp : isDisclosedParent e (y.1 m) i trIdx qp
        · rw [if_pos hdp]
          have hle := hor.resolve_right (not_not.mpr hdp)
          have hkeq := ((traceIdealOverride_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.1 j (by rw [ha]; exact nofun) hle).1
          rw [← hkeq,ha,Option.getD_some]; exact ho.2.2.2.symm
        · rw [if_neg hdp,ha,Option.getD_some]; exact ho.2.2.2.symm
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess2_adapt E c₁ c₂ f₁ f₂ hne_c (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf₁₁ hf₁₂ hf₂₁ hf₂₂]
    exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (sq_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  have cardProd5 (a b c d k : ℕ) :
      Fintype.card (Fin a × Fin b × Fin c × Fin d × Fin k) = a * (b * (c * (d * k))) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  rw [Finset.sum_const,Finset.card_univ,cardProd5 r n 8 3 (N - 1),nsmul_eq_mul]
  push_cast
  ring_nf; exact le_rfl

/-- `B4d` probability bound: `≤ n * 24 * N * r * (n * internal) / radix^2`. -/
theorem prob_B4d (hw8 : w8 = witness8Of e family w actOf) :
    chance μ (B4d U e family w8 t) ≤
      (n : ℝ) * 24 * (N : ℝ) * (r : ℝ) * ((n * internal : ℕ) : ℝ) / ((radix : ℝ)^2) := by
  let Ev (p : Fin r × Fin n × Fin 8 × Fin 3 × Leaf × Fin n × Fin internal) (y : CoinsFor n r) : Prop :=
    let ⟨j,m,i,trIdx,u,m',s'⟩ := p
    let tr := trOf y 0
    ∃ b, tr.askKey j = some b ∧ tr.askStore j b = none ∧
      isDeepLeaf e (y.1 m) (treeAt i trIdx (vertex (.inl u))) ∧
      origin2 (y.1 m) b (treeAt i trIdx (vertex (.inl u))) ∧
      y.2 j = y.1 m' s'
  have hsub : ∀ y, B4d U e family w8 t y →
      ∃ p : Fin r × Fin n × Fin 8 × Fin 3 × Leaf × Fin n × Fin internal, Ev p y := by
    rintro y ⟨j,b,m,i,trIdx,u,m',s',ha,hs,hdl,ho,heq⟩
    exact ⟨(j,m,i,trIdx,u,m',s'),b,ha,hs,hdl,ho,heq⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_fintype _).trans ?_)
  have hterm : ∀ p : Fin r × Fin n × Fin 8 × Fin 3 × Leaf × Fin n × Fin internal,
      chance μ (Ev p) ≤ 1 / ((radix : ℝ)^2) := by
    rintro ⟨j,m,i,trIdx,u,m',s'⟩
    let c₁ : CoinsFor n r → Coord n r := fun _ => .inl (m,treeSlot ((i,trIdx),.inl u))
    let c₂ : CoinsFor n r → Coord n r := fun _ => .inr j
    let E : CoinsFor n r → Prop := fun y => isDeepLeaf e (y.1 m) (treeAt i trIdx (vertex (.inl u)))
    let f₁ : CoinsFor n r → Digest := fun y =>
      if E y then leafDigest (((trOf y 0).askKey j).getD []) else 0
    let f₂ : CoinsFor n r → Digest := fun y =>
      if (m',s') = (m,treeSlot ((i,trIdx),.inl u)) then f₁ y else y.1 m' s'
    have hne_c : ∀ y, E y → c₁ y ≠ c₂ y := fun _ _ h => by cases h
    have hE₁ : ∀ y d, E (setCoord y (c₁ y) d) ↔ E y := fun y d => by
      dsimp only [E,c₁,setCoord]; rw [Function.update_self]
      simp only [isDeepLeaf,isFrontierLeaf,wonAttempt,attemptLive,
        update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
    have hE₂ : ∀ y d, E (setCoord y (c₂ y) d) ↔ E y := fun _ _ => Iff.rfl
    have htr_inv₁ : ∀ y d, E y → trOf (setCoord y (c₁ y) d) 0 = trOf y 0 := fun y d hEy => by
      have hnop : ¬ isOpenedLeaf e (y.1 m) i trIdx u := by
        obtain ⟨i',t',u',heq,hnf⟩ := hEy
        have h1 := Prod.mk.inj (Sum.inl.inj heq)
        rcases Prod.mk.inj h1.1 with ⟨rfl,rfl⟩
        obtain rfl := Sum.inl.inj (vertex.injective h1.2)
        exact fun ⟨hw,q,hq',ln,hln,hloc⟩ => hnf ⟨hw,q,hq',ln,hln,by rw [hloc]⟩
      apply traceIdeal_eq_of_payOut_eq
      · rfl
      · intro m₀ idx'
        by_cases hm₀ : m₀ = m
        · subst hm₀; dsimp only [c₁,setCoord]; rw [Function.update_self]
          have hw8i : w8 idx' = witness8Of e family w actOf idx' := congrFun hw8 idx'
          rw [hw8i]; dsimp only [witness8Of]
          exact report8_indep_unopened_salt e (statement (family idx')) (w idx').1 (toCoeffTrace (w idx').2.1) (actOf idx')
            (y.1 m₀) i trIdx u d hnop
        · dsimp only [c₁,setCoord]; rw [Function.update_of_ne hm₀]
    have hak_inv₂ : ∀ y d, (trOf (setCoord y (c₂ y) d) 0).askKey j = (trOf y 0).askKey j := fun y d =>
      (traceIdeal_ask_indep_ge U e (statement ∘ family) w8 t start (setCoord y (c₂ y) d) y 0 j rfl
        (fun j' hj' => by dsimp only [setCoord,c₂]; exact Function.update_of_ne (Fin.ne_of_lt hj') d y.2)).1
    have hf₁₁ : ∀ y d, f₁ (setCoord y (c₁ y) d) = f₁ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₁]; rw [if_pos ((hE₁ y d).mpr hEy),if_pos hEy,htr_inv₁ y d hEy]
      · dsimp only [f₁]; rw [if_neg (mt (hE₁ y d).mp hEy),if_neg hEy]
    have hf₁₂ : ∀ y d, f₁ (setCoord y (c₂ y) d) = f₁ y := fun y d => by
      dsimp only [f₁]; rw [hak_inv₂ y d]; simp only [hE₂ y d]
    have hf₂₁ : ∀ y d, f₂ (setCoord y (c₁ y) d) = f₂ y := fun y d => by
      dsimp only [f₂]
      split_ifs with hsame
      · exact hf₁₁ y d
      · exact getCoord_setCoord_ne y (c₁ := .inl (m,treeSlot ((i,trIdx),.inl u))) (c₂ := .inl (m',s'))
          (fun h => hsame (Sum.inl.inj h).symm) d
    have hf₂₂ : ∀ y d, f₂ (setCoord y (c₂ y) d) = f₂ y := fun y d => by
      dsimp only [f₂]
      split_ifs with hsame
      · exact hf₁₂ y d
      · rfl
    have himp : ∀ y, Ev (j,m,i,trIdx,u,m',s') y → E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y := by
      rintro y ⟨b,ha,_,hdl,ho,heq⟩
      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho
      have h1 : getCoord y (c₁ y) = f₁ y := by
        dsimp only [c₁,getCoord,f₁]; rw [if_pos hdl,ha,Option.getD_some]; exact ho.2.symm
      refine ⟨hdl,h1,?_⟩
      dsimp only [c₂,getCoord,f₂]
      split_ifs with hsame
      · rcases Prod.mk.inj hsame with ⟨rfl,rfl⟩
        exact heq.trans h1
      · exact heq
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess2_adapt E c₁ c₂ f₁ f₂ hne_c hE₁ hE₂
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf₁₁ hf₁₂ hf₂₁ hf₂₂]
    exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (sq_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const,Finset.card_univ]
  simp only [Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring_nf; exact le_rfl

/-- `B4e` probability bound: `≤ r^2 * n * 24 * N / radix^2`. -/
theorem prob_B4e (hw8 : w8 = witness8Of e family w actOf) :
    chance μ (B4e U e family w8 t) ≤
      (r : ℝ)^2 * (n : ℝ) * 24 * (N : ℝ) / ((radix : ℝ)^2) := by
  let Ev (p : Fin r × Fin r × Fin n × Fin 8 × Fin 3 × Leaf) (y : CoinsFor n r) : Prop :=
    let ⟨j₁,j₂,m₁,i₁,trIdx₁,u₁⟩ := p
    let tr := trOf y 0
    j₁ < j₂ ∧ ∃ b₁, tr.askKey j₁ = some b₁ ∧ tr.askStore j₁ b₁ = none ∧
      isDeepLeaf e (y.1 m₁) (treeAt i₁ trIdx₁ (vertex (.inl u₁))) ∧
      origin2 (y.1 m₁) b₁ (treeAt i₁ trIdx₁ (vertex (.inl u₁))) ∧
      y.2 j₂ = y.2 j₁
  have hsub : ∀ y, B4e U e family w8 t y →
      ∃ p : Fin r × Fin r × Fin n × Fin 8 × Fin 3 × Leaf, Ev p y := by
    rintro y ⟨j₁,j₂,hlt,⟨b₁,m₁,i₁,trIdx₁,u₁,ha,hs,hdl,ho⟩,heq⟩
    exact ⟨(j₁,j₂,m₁,i₁,trIdx₁,u₁),hlt,b₁,ha,hs,hdl,ho,heq⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_fintype _).trans ?_)
  have hterm : ∀ p : Fin r × Fin r × Fin n × Fin 8 × Fin 3 × Leaf,
      chance μ (Ev p) ≤ 1 / ((radix : ℝ)^2) := by
    rintro ⟨j₁,j₂,m₁,i₁,trIdx₁,u₁⟩
    by_cases hlt : j₁ < j₂
    · let c₁ : CoinsFor n r → Coord n r := fun _ => .inl (m₁,treeSlot ((i₁,trIdx₁),.inl u₁))
      let c₂ : CoinsFor n r → Coord n r := fun _ => .inr j₂
      let E : CoinsFor n r → Prop := fun y => isDeepLeaf e (y.1 m₁) (treeAt i₁ trIdx₁ (vertex (.inl u₁)))
      let f₁ : CoinsFor n r → Digest := fun y =>
        if E y then leafDigest (((trOf y 0).askKey j₁).getD []) else 0
      let f₂ : CoinsFor n r → Digest := fun y => y.2 j₁
      have hne_c : ∀ y, E y → c₁ y ≠ c₂ y := fun _ _ h => by cases h
      have hE₁ : ∀ y d, E (setCoord y (c₁ y) d) ↔ E y := fun y d => by
        dsimp only [E,c₁,setCoord]; rw [Function.update_self]
        simp only [isDeepLeaf,isFrontierLeaf,wonAttempt,attemptLive,
          update_treeSlot_byQuery_fst,update_treeSlot_coinsAt_ok]
      have hE₂ : ∀ y d, E (setCoord y (c₂ y) d) ↔ E y := fun _ _ => Iff.rfl
      have htr_inv₁ : ∀ y d, E y → trOf (setCoord y (c₁ y) d) 0 = trOf y 0 := fun y d hEy => by
        have hnop : ¬ isOpenedLeaf e (y.1 m₁) i₁ trIdx₁ u₁ := by
          obtain ⟨i',t',u',heq,hnf⟩ := hEy
          have h1 := Prod.mk.inj (Sum.inl.inj heq)
          rcases Prod.mk.inj h1.1 with ⟨rfl,rfl⟩
          obtain rfl := Sum.inl.inj (vertex.injective h1.2)
          exact fun ⟨hw,q,hq',ln,hln,hloc⟩ => hnf ⟨hw,q,hq',ln,hln,by rw [hloc]⟩
        apply traceIdeal_eq_of_payOut_eq
        · rfl
        · intro m₀ idx'
          by_cases hm₀ : m₀ = m₁
          · subst hm₀; dsimp only [c₁,setCoord]; rw [Function.update_self]
            have hw8i : w8 idx' = witness8Of e family w actOf idx' := congrFun hw8 idx'
            rw [hw8i]; dsimp only [witness8Of]
            exact report8_indep_unopened_salt e (statement (family idx')) (w idx').1 (toCoeffTrace (w idx').2.1) (actOf idx')
              (y.1 m₀) i₁ trIdx₁ u₁ d hnop
          · dsimp only [c₁,setCoord]; rw [Function.update_of_ne hm₀]
      have hak_inv₂ : ∀ y d, (trOf (setCoord y (c₂ y) d) 0).askKey j₁ = (trOf y 0).askKey j₁ := fun y d =>
        (traceIdeal_ask_indep_ge U e (statement ∘ family) w8 t start (setCoord y (c₂ y) d) y 0 j₁ rfl
          (fun j' hj' => by dsimp only [setCoord,c₂]; exact Function.update_of_ne (Fin.ne_of_lt (lt_trans hj' hlt)) d y.2)).1
      have hf₁₁ : ∀ y d, f₁ (setCoord y (c₁ y) d) = f₁ y := fun y d => by
        by_cases hEy : E y
        · dsimp only [f₁]; rw [if_pos ((hE₁ y d).mpr hEy),if_pos hEy,htr_inv₁ y d hEy]
        · dsimp only [f₁]; rw [if_neg (mt (hE₁ y d).mp hEy),if_neg hEy]
      have hf₁₂ : ∀ y d, f₁ (setCoord y (c₂ y) d) = f₁ y := fun y d => by
        dsimp only [f₁]; rw [hak_inv₂ y d]; simp only [hE₂ y d]
      have hf₂₁ : ∀ y d, f₂ (setCoord y (c₁ y) d) = f₂ y := fun _ _ => rfl
      have hf₂₂ : ∀ y d, f₂ (setCoord y (c₂ y) d) = f₂ y := fun y d => by
        dsimp only [f₂,setCoord,c₂]; exact Function.update_of_ne (Fin.ne_of_lt hlt) d y.2
      have himp : ∀ y, Ev (j₁,j₂,m₁,i₁,trIdx₁,u₁) y → E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y := by
        rintro y ⟨_,b₁,ha,_,hdl,ho,heq⟩
        simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho
        refine ⟨hdl,?_,heq⟩
        dsimp only [c₁,getCoord,f₁]; rw [if_pos hdl,ha,Option.getD_some]; exact ho.2.symm
      refine (chance_mono_uniform himp).trans ?_
      rw [chance_guess2_adapt E c₁ c₂ f₁ f₂ hne_c hE₁ hE₂
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf₁₁ hf₁₂ hf₂₁ hf₂₂]
      exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (sq_nonneg _)
    · have h0 : chance μ (Ev (j₁,j₂,m₁,i₁,trIdx₁,u₁)) = 0 := by
        rw [chance_uniform_eq]
        have : Finset.univ.filter (Ev (j₁,j₂,m₁,i₁,trIdx₁,u₁)) = ∅ := by
          ext y; simp [Ev,hlt]
        rw [this,Finset.card_empty,Nat.cast_zero,zero_div]
      rw [h0]; exact div_nonneg zero_le_one (sq_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const,Finset.card_univ]
  simp only [Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring_nf; exact le_rfl

/-! ### Combined bad-event bound and main observable campaign privacy theorem -/

def badBound (n r : ℕ) : ℝ :=
  ((n * internal : ℝ) ^ 2) / (radix : ℝ) +
  126 * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
  491 * (∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val) * (n : ℝ) * (r : ℝ) / (radix : ℝ) +
  (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ)^2 / ((radix : ℝ)^2) +
  2 * (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ)^2 / ((radix : ℝ)^2) +
  (n : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * (r : ℝ) / ((radix : ℝ)^2) +
  (n : ℝ) * 24 * (N : ℝ) * (r : ℝ) * ((n * internal : ℕ) : ℝ) / ((radix : ℝ)^2) +
  (r : ℝ)^2 * (n : ℝ) * 24 * (N : ℝ) / ((radix : ℝ)^2)

theorem badBound_mono_r {n r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    badBound n r₁ ≤ badBound n r₂ := by
  have hr : (r₁ : ℝ) ≤ (r₂ : ℝ) := Nat.cast_le.mpr hle
  have hr0 : (0 : ℝ) ≤ (r₁ : ℝ) := Nat.cast_nonneg _
  have hr2 : (r₁ : ℝ)^2 ≤ (r₂ : ℝ)^2 := pow_le_pow_left₀ hr0 hr 2
  have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
  have hrad2 : (0 : ℝ) ≤ (radix : ℝ)^2 := sq_nonneg _
  have hcost : (0 : ℝ) ≤ ∑ i : Fin 8, (Trial.Four.cost : ℝ) ^ i.val := by
    let e0 : Fin orderF ≃ F := (Fintype.equivFin F).symm
    apply Finset.sum_nonneg; intro i _
    exact pow_nonneg (by
      have h0 := chance_uniform_eq (α := Trial.Pool) (fun z => StrictRank.check e0 node z ≠ .inr (some z))
      have hle' := Trial.Four.failure e0 Packed.Eval.tests
      rw [h0] at hle'
      exact le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hle') _
  unfold badBound
  gcongr

theorem goodIdeal_compl_bound (hw8 : w8 = witness8Of e family w actOf) :
    chance μ (fun y => ¬ GoodIdeal U e family w8 t y) ≤ badBound n r := by
  have hsub : ∀ y, ¬ GoodIdeal U e family w8 t y →
      B1 y ∨ B2 U e family w8 t y ∨ B3 U e family w8 t y ∨ B4a U e family w8 t y ∨
      B4b U e family w8 t y ∨ B4c U e family w8 t y ∨ B4d U e family w8 t y ∨ B4e U e family w8 t y := by
    intro y hng
    by_contra hnone
    push Not at hnone
    exact hng hnone
  refine (chance_mono_uniform hsub).trans ?_
  have u1 := chance_union_uniform (B1 (n := n) (r := r))
    (fun y => B2 U e family w8 t y ∨ B3 U e family w8 t y ∨ B4a U e family w8 t y ∨
      B4b U e family w8 t y ∨ B4c U e family w8 t y ∨ B4d U e family w8 t y ∨ B4e U e family w8 t y)
  have u2 := chance_union_uniform (B2 U e family w8 t)
    (fun y => B3 U e family w8 t y ∨ B4a U e family w8 t y ∨
      B4b U e family w8 t y ∨ B4c U e family w8 t y ∨ B4d U e family w8 t y ∨ B4e U e family w8 t y)
  have u3 := chance_union_uniform (B3 U e family w8 t)
    (fun y => B4a U e family w8 t y ∨
      B4b U e family w8 t y ∨ B4c U e family w8 t y ∨ B4d U e family w8 t y ∨ B4e U e family w8 t y)
  have u4 := chance_union_uniform (B4a U e family w8 t)
    (fun y => B4b U e family w8 t y ∨ B4c U e family w8 t y ∨ B4d U e family w8 t y ∨ B4e U e family w8 t y)
  have u5 := chance_union_uniform (B4b U e family w8 t)
    (fun y => B4c U e family w8 t y ∨ B4d U e family w8 t y ∨ B4e U e family w8 t y)
  have u6 := chance_union_uniform (B4c U e family w8 t)
    (fun y => B4d U e family w8 t y ∨ B4e U e family w8 t y)
  have u7 := chance_union_uniform (B4d U e family w8 t) (B4e U e family w8 t)
  have b1 := prob_B1 (n := n) (r := r)
  have b2 := prob_B2 U e family w w8 actOf t hw8
  have b3 := prob_B3 U e family w w8 actOf t hw8
  have b4a := prob_B4a U e family w w8 actOf t hw8
  have b4b := prob_B4b U e family w w8 actOf t hw8
  have b4c := prob_B4c U e family w w8 actOf t hw8
  have b4d := prob_B4d U e family w w8 actOf t hw8
  have b4e := prob_B4e U e family w w8 actOf t hw8
  unfold badBound
  linarith

end BadBounds

/-- Total campaign privacy bound for `n` payments, `q` external oracle queries, `k` key-group
overhead, and `p` public proofs, with no unobserved-store penalty! -/
def campaignBound (n q k p : ℕ) : ℝ :=
  (n : ℝ) * (Secret.cost internal 200 (Strict.limit n q k p) radix + Strict.loss) +
  badBound n (q + 1369 * k + 2^28 * p)

/-- Main Pass 14 theorem: observable-only privacy of the real masked payment campaign (`Wire.real`)
against the ideal simulator (`Wire.interact`), for any adaptive distinguisher `t` with
`r ≤ q + 1369 * k + 2^28 * p`, assuming ONLY `RealWitnesses e family w actOf` (and NO
unsatisfiable `exposureCost ≤ residual` hypothesis!). -/
theorem campaignPrivacy {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2^28 * p)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (campaignBound n q k p) := by
  obtain ⟨U,_,_,hclose⟩ := observableFrontier e family w actOf t q k p queries hreal
  apply hclose.mono
  refine (min_le_right _ _).trans ?_
  have hbad := goodIdeal_compl_bound U e family w (witness8Of e family w actOf) actOf t rfl
  have hmono := badBound_mono_r (n := n) queries
  unfold campaignBound
  linarith

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire

