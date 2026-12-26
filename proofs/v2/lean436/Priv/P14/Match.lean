import Priv.P14.ReplayDeep

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open Deferred Attempted
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node" => Trial.Domain.node
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace Joint
open TrialHash Sound.RO.Exchange.Strict.Sequential Concrete Concrete.Fibre

/-! ### Small transparent bridge lemmas (before `local irreducible` on `Trial.model`) -/

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full
  Concrete.freeMap Concrete.displacement Trial.pointsOf Trial.slope Trial.fixedPart Trial.message

theorem needed_of_won (e : Fin orderF ≃ F) (w : Coins) (l : Log) (i : Fin 8)
    (hl : live e w l i) (hv : verdict e l i = .inr (some (challenges (replies l i)))) (t : ℕ) :
    needed e w l i t := by
  obtain ⟨⟨hcirc,hscan,_,_⟩,_,_,_⟩ := (StrictRank.publishes e node _ _).mp hv
  exact ⟨hl,fun j _ => found _ _ _ _ (allReady e (replies l i) hcirc j),
    fun _ => hcirc,fun _ => hscan,fun _ => hv⟩

theorem emit_realFamily_eq (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (actOf : ActiveFn)
    (u : Schedule.Rest) (idx : Fin 8) (z : Trial.Pool)
    (x1 : V M 8250) (y0 : V F 3072) :
    let P := publicData (Trial.model e node) z
    let Dp := Honest.data (Trial.model e node) (coeffRelation a.statement D)
      (coeffPayment a.statement e D (realFamily e a D actOf u idx)) vt z
    let zc := PrivateDraws.coins (trialProjection e node z) y0
    let p := points e z
    let raw := replies (nodes (tape u z)) idx
    let act := actOf x1 (copyCh e raw)
    let fix := realFixed e vt.1 x1 raw act
    let uc := Concrete.corrected p (PrivateDraws.take y0)
    (P.trace x1 + Dp.offset = Concrete.full p (freeMap x1) + Concrete.full p vt.1) ∧
    (P.O.openings P.B zc + Dp.batch x1 =
      (Concrete.blocks p).openings Concrete.balance uc + Concrete.displacement p fix.batch fix.active) ∧
    (Dp.linear x1 zc + Dp.constant x1 =
      Trial.message p a.statement fix (Honest.value e 21 z.2) uc) := by
  have hfam := realFamily_eq e a D actOf u idx vt x1 z
  have hmess := Trial.messageLaw (points e z) a.statement
    (realFamily e a D actOf u idx vt x1 (Trial.remaining z))
    (Honest.value e 21 z.2)
    (Concrete.corrected (points e z) (PrivateDraws.take y0))
  refine ⟨rfl,?_,?_⟩
  · change (Concrete.blocks (points e z)).openings Concrete.balance
        (Concrete.corrected (points e z) (PrivateDraws.take y0)) +
      Concrete.displacement (points e z)
        (realFamily e a D actOf u idx vt x1 (Trial.remaining z)).batch
        (realFamily e a D actOf u idx vt x1 (Trial.remaining z)).active = _
    rw [hfam]
  · have hlin :
      (Honest.data (Trial.model e node) (coeffRelation a.statement D)
          (coeffPayment a.statement e D (realFamily e a D actOf u idx)) vt z).linear x1
        (PrivateDraws.coins (trialProjection e node z) y0) +
      (Honest.data (Trial.model e node) (coeffRelation a.statement D)
          (coeffPayment a.statement e D (realFamily e a D actOf u idx)) vt z).constant x1 =
      (maskPart (Concrete.blocks (points e z)) Concrete.balance +
        Honest.value e 21 z.2 • Trial.slope (points e z) a.statement
          (realFamily e a D actOf u idx vt x1 (Trial.remaining z)))
        (Concrete.corrected (points e z) (PrivateDraws.take y0)) +
      Trial.fixedPart (points e z) a.statement
        (realFamily e a D actOf u idx vt x1 (Trial.remaining z))
        (Honest.value e 21 z.2) := rfl
    exact hlin.trans (hmess.symm.trans (congrArg
      (fun ff => Trial.message (points e z) a.statement ff (Honest.value e 21 z.2)
        (Concrete.corrected (points e z) (PrivateDraws.take y0))) hfam))

attribute [local irreducible] Trial.model Trial.helpers StrictRank.check Forest.tapes

/-! ### Exact outcome equality between real masked `runPayment` and ideal `report8` -/

theorem priorRead_t1 (i : Fin 8) (k : Fin 245) (v : Vertex) (hk : k.val < 13) :
    time (readAt i k) < time (treeAt i 1 v) := by
  rw [readTime,treeTime]
  simp only [hk,if_true,show (1 : Fin 3) ≠ 0 by decide,if_false]
  change 1 * 4194303 + k.val + 12583154 * i.val <
    1 * 4194303 + 13 + (4194302 - v.val) + 12583154 * i.val
  have := v.isLt
  omega

theorem alignedWhenLive_nonDeep (e : Fin orderF ≃ F) (x : AllWords) (w : Coins) (l : Log)
    (law : nonDeepLabels e w x l (8 * widthAttempt)) (i : Fin 8) (a : live e w l i) :
    aligned e (replies l i) (fun k => x (hashAt (i,k))) := by
  intro k lt g on
  refine law (readAt i k) (order _).isLt ⟨?_,fun _ => on⟩ (readAt_not_deepLeaf e x i k)
  exact ⟨a,g.1,g.2,fun z => False.elim (by change 221 ≤ k.val at z; omega),
    fun z => False.elim (by change 224 ≤ k.val at z; omega)⟩

theorem signal_verdict_eq (e : Fin orderF ≃ F) (x : AllWords) (l : Log)
    (law : nonDeepLabels e (coinsAt e x) x l (8 * widthAttempt)) :
    ∀ i : Fin 8,
      (live e (coinsAt e x) l i ↔ attemptLive e x i) ∧
      (live e (coinsAt e x) l i →
        signal (verdict e l i) = decidePool e ((byQuery x).1 i).2.2) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hlive : live e (coinsAt e x) l i ↔ attemptLive e x i := by
      unfold live attemptLive
      constructor
      · rintro ⟨hok,hprev⟩
        refine ⟨hok,fun j hj => ?_⟩
        have hlj : live e (coinsAt e x) l j := ⟨(hprev j hj).1,fun k hk => hprev k (hk.trans hj)⟩
        have hsig := (ih j hj).2 hlj
        refine ⟨(hprev j hj).1,?_⟩
        have hleft : (signal (verdict e l j)).isLeft = (verdict e l j).isLeft := by
          cases verdict e l j <;> rfl
        have hleft2 : (decidePool e ((byQuery x).1 j).2.2).isLeft =
            (StrictRank.check e node ((byQuery x).1 j).2.2).isLeft := by
          unfold decidePool; cases StrictRank.check e node ((byQuery x).1 j).2.2 <;> rfl
        rw [← hleft2,← hsig,hleft]
        exact (hprev j hj).2
      · rintro ⟨hok,hprev⟩
        refine ⟨hok,fun j hj => ?_⟩
        have haj : attemptLive e x j := ⟨(hprev j hj).1,fun k hk => hprev k (hk.trans hj)⟩
        have hlj : live e (coinsAt e x) l j := (ih j hj).1.mpr haj
        have hsig := (ih j hj).2 hlj
        refine ⟨(hprev j hj).1,?_⟩
        have hleft : (signal (verdict e l j)).isLeft = (verdict e l j).isLeft := by
          cases verdict e l j <;> rfl
        have hleft2 : (decidePool e ((byQuery x).1 j).2.2).isLeft =
            (StrictRank.check e node ((byQuery x).1 j).2.2).isLeft := by
          unfold decidePool; cases StrictRank.check e node ((byQuery x).1 j).2.2 <;> rfl
        rw [← hleft,hsig,hleft2]
        exact (hprev j hj).2
    refine ⟨hlive,fun hl => ?_⟩
    have hal := alignedWhenLive_nonDeep e x (coinsAt e x) l law i hl
    have hdec := stoppedDecision e (replies l i) (fun k => x (hashAt (i,k))) hal
    have hch : challenges (fun k => x (hashAt (i,k))) = ((byQuery x).1 i).2.2 := rfl
    rw [hch] at hdec
    exact hdec

theorem check_inr_some_eq (e : Fin orderF ≃ F) (z z' : Trial.Pool)
    (h : StrictRank.check e node z = .inr (some z')) : z' = z :=
  ((StrictRank.publishes e node z z').mp h).2.2.2.symm

theorem verdict_some_iff (e : Fin orderF ≃ F) (x : AllWords) (l : Log)
    (law : nonDeepLabels e (coinsAt e x) x l (8 * widthAttempt)) (i : Fin 8) :
    (live e (coinsAt e x) l i ∧ verdict e l i = .inr (some (challenges (replies l i)))) ↔
    wonAttempt e x i := by
  have hsv := signal_verdict_eq e x l law i
  constructor
  · rintro ⟨hl,hv⟩
    refine ⟨hsv.1.mp hl,?_⟩
    have hsig := hsv.2 hl
    rw [hv] at hsig
    unfold signal decidePool at hsig
    cases hc : StrictRank.check e node ((byQuery x).1 i).2.2 with
    | inl r => rw [hc] at hsig; cases hsig
    | inr opt =>
      rw [hc] at hsig
      cases opt with
      | none => cases hsig
      | some z' =>
        have rflz := check_inr_some_eq e _ _ hc
        subst rflz; rfl
  · rintro ⟨ha,hc⟩
    have hl := hsv.1.mpr ha
    refine ⟨hl,?_⟩
    have hsig := hsv.2 hl
    rw [decidePool,hc] at hsig
    cases hv : verdict e l i with
    | inl r => rw [hv] at hsig; cases hsig
    | inr opt =>
      rw [hv] at hsig
      cases opt with
      | none => cases hsig
      | some z' =>
        have rflz := check_inr_some_eq e _ _ hv
        subst rflz; rfl

theorem verdict_none_iff (e : Fin orderF ≃ F) (x : AllWords) (l : Log)
    (law : nonDeepLabels e (coinsAt e x) x l (8 * widthAttempt)) (i : Fin 8) :
    (live e (coinsAt e x) l i ∧ verdict e l i = .inr none) ↔
    (attemptLive e x i ∧ StrictRank.check e node ((byQuery x).1 i).2.2 = .inr none) := by
  have hsv := signal_verdict_eq e x l law i
  constructor
  · rintro ⟨hl,hv⟩
    refine ⟨hsv.1.mp hl,?_⟩
    have hsig := hsv.2 hl
    rw [hv] at hsig
    unfold signal decidePool at hsig
    cases hc : StrictRank.check e node ((byQuery x).1 i).2.2 with
    | inl r => rw [hc] at hsig; cases hsig
    | inr opt =>
      rw [hc] at hsig
      cases opt with
      | none => rfl
      | some z' => cases hsig
  · rintro ⟨ha,hc⟩
    have hl := hsv.1.mpr ha
    refine ⟨hl,?_⟩
    have hsig := hsv.2 hl
    rw [decidePool,hc] at hsig
    cases hv : verdict e l i with
    | inl r => rw [hv] at hsig; cases hsig
    | inr opt =>
      rw [hv] at hsig
      cases opt with
      | none => rfl
      | some z' => cases hsig

theorem wonAttempt_unique (e : Fin orderF ≃ F) (x : AllWords) {i j : Fin 8}
    (hi : wonAttempt e x i) (hj : wonAttempt e x j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hleft := (hj.1.2 i hlt).2
    rw [hi.2] at hleft; cases hleft
  · rfl
  · have hleft := (hi.1.2 j hgt).2
    rw [hj.2] at hleft; cases hleft

theorem earliest_eq_of_prefix {n : ℕ} (p q : Fin (n + 1) → Prop)
    (h : ∀ k, k ≤ earliest p → (p k ↔ q k)) : earliest p = earliest q := by
  unfold earliest
  by_cases hp : (Finset.univ.filter p).Nonempty
  · rw [dif_pos hp]
    set m := (Finset.univ.filter p).min' hp
    have hm_eq : earliest p = m := by unfold earliest; rw [dif_pos hp]
    have hpm : p m := (Finset.mem_filter.mp (Finset.min'_mem _ hp)).2
    have hqm : q m := (h m (hm_eq ▸ le_rfl)).mp hpm
    have hq : (Finset.univ.filter q).Nonempty := ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hqm⟩⟩
    rw [dif_pos hq]
    set m' := (Finset.univ.filter q).min' hq
    have hle1 : m' ≤ m := Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hqm⟩)
    have hqm' : q m' := (Finset.mem_filter.mp (Finset.min'_mem _ hq)).2
    have hpm' : p m' := (h m' (hm_eq ▸ hle1)).mpr hqm'
    have hle2 : m ≤ m' := Finset.min'_le _ m' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpm'⟩)
    exact le_antisymm hle2 hle1
  · rw [dif_neg hp]
    have hm_eq : earliest p = Fin.last n := by unfold earliest; rw [dif_neg hp]
    have hnq : ¬ (Finset.univ.filter q).Nonempty := by
      rintro ⟨k,hk⟩
      have hqk : q k := (Finset.mem_filter.mp hk).2
      have hpk : p k := (h k (hm_eq ▸ Fin.le_last k)).mpr hqk
      exact hp ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpk⟩⟩
    rw [dif_neg hnq]

theorem stops_eq_of_aligned (e : Fin orderF ≃ F) (x y : Prefix)
    (hal : aligned e x y) (hcirc : circles e (challenges x).1.1 ≠ none) :
    stops e x = stops e y := by
  have hen : ∀ m, enabled e x m := enabledAll e x hcirc
  have hout : (stops e x).outside = (stops e y).outside := by
    funext j
    apply earliest_eq_of_prefix
    intro k hk
    have hk' : k.val ≤ ((stops e x).outside j).val := hk
    have heq : x (Schedule.number (.inl (j,k))) = y (Schedule.number (.inl (j,k))) := by
      apply hal _ (by simp only [Schedule.number]; omega) (hen _)
      rw [openSlot,(squeezeSlots _ j k 0).1,if_pos hk']
      exact nofun
    rw [heq]
  have hscan : (stops e x).scan = (stops e y).scan := by
    apply earliest_eq_of_prefix
    intro k hk
    have hwords : ∀ i : Fin 64, i.val < 8 * k.val + 7 →
        (challenges x).1.2 i = (challenges y).1.2 i := by
      intro i hi
      apply wordEq x y i
      have hblk : block i ≤ (stops e x).scan := by
        change i.val / 8 ≤ (stops e x).scan.val
        have hkv : k.val ≤ (stops e x).scan.val := hk
        omega
      apply hal _ (by simp only [Schedule.number]; omega) (hen _)
      rw [openSlot,(squeezeSlots _ 0 0 (block i)).2,if_pos (Fin.le_def.mp hblk)]
      exact nofun
    have himg : (Finset.univ.filter (fun i : Fin 64 => i.val < 8 * k.val + 7)).image (challenges x).1.2 =
        (Finset.univ.filter (fun i : Fin 64 => i.val < 8 * k.val + 7)).image (challenges y).1.2 := by
      apply Finset.image_congr
      intro i hi
      exact hwords i (Finset.mem_filter.mp hi).2
    dsimp only
    rw [himg]
  cases hx : stops e x
  cases hy : stops e y
  rw [hx,hy] at hout hscan
  simp only at hout hscan
  rw [hout,hscan]

theorem disclose_leaf_eq (i : Fin 8) (q : Sound.Sample) (t : Fin 3) (u : Leaf)
    (hd : disclose i q (.inl ((i,t),vertex (.inl u)))) :
    ∃ l ∈ q.val, location t l = u.val := by
  obtain ⟨_,l,hl,d,heq⟩ := hd
  refine ⟨l,hl,?_⟩
  rw [vertex_inl_val] at heq
  have hloc : location t l < N := by
    unfold location
    split_ifs
    · exact l.1.isLt.trans (by decide : N / 4 < N)
    · exact (Exchange.line l).isLt
  have hd0 : d.val = 0 := by
    by_contra hne
    have h2 : 2 ≤ 2 ^ d.val := by
      have : 1 ≤ d.val := Nat.pos_of_ne_zero hne
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ d.val := Nat.pow_le_pow_right (by decide) this
    have hlt : (N + location t l) / 2 ^ d.val < N := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have : N + location t l < 2 * N := by omega
      nlinarith
    omega
  rw [hd0,pow_zero,Nat.div_one] at heq
  omega

theorem disclose_not_deepLeaf (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8)
    (hwon : wonAttempt e x i) (q : Sound.Sample)
    (hq : chooseSet ((byQuery x).1 i).2.2.1.2 = some q) (j : Event)
    (hd : disclose i q j) : ¬ isDeepLeaf e x j := by
  rintro ⟨i',t,u,rfl,hnf⟩
  have h1 : i' = i := hd.1
  subst i'
  obtain ⟨l,hl,hloc⟩ := disclose_leaf_eq i q t u hd
  exact hnf ⟨hwon,q,hq,l,hl,by rw [hloc]⟩

theorem disclose_parent_children_not_deep (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8)
    (hwon : wonAttempt e x i) (q : Sound.Sample)
    (hq : chooseSet ((byQuery x).1 i).2.2.1.2 = some q) (t : Fin 3) (qp : Parent)
    (hd : disclose i q (.inl ((i,t),vertex (.inr qp)))) :
    ¬ isDeepLeaf e x (treeAt i t (Forest.left qp)) ∧
    ¬ isDeepLeaf e x (treeAt i t (Forest.right qp)) := by
  suffices hL : ¬ isDeepLeaf e x (treeAt i t (Forest.left qp)) by
    exact ⟨hL,fun hR => hL ((left_right_deep_iff e x i t qp).mpr hR)⟩
  rintro ⟨i',t',uL,heq,hnf⟩
  have h1 := Sum.inl.inj heq
  rcases Prod.mk.inj (Prod.mk.inj h1).1 with ⟨rfl,rfl⟩
  have hLv : (Forest.left qp).val = (vertex (.inl uL)).val := congrArg Fin.val (Prod.mk.inj h1).2
  rw [vertex_inl_val] at hLv
  simp only [Forest.left] at hLv
  obtain ⟨_,l,hl,d,heq'⟩ := hd
  have hqv : (vertex (.inr qp)).val = qp.val := rfl
  rw [hqv] at heq'
  have hloc : location t l < N := by
    unfold location
    split_ifs
    · exact l.1.isLt.trans (by decide : N / 4 < N)
    · exact (Exchange.line l).isLt
  have hqp_lt : qp.val < N - 1 := qp.isLt
  have hqp_ge : N / 2 - 1 ≤ qp.val := by unfold N at *; omega
  have hd1 : d.val = 1 := by
    by_cases hd0 : d.val = 0
    · rw [hd0,pow_zero,Nat.div_one] at heq'; omega
    · by_contra hne1
      have h4 : 4 ≤ 2 ^ d.val := by
        have : 2 ≤ d.val := by omega
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ d.val := Nat.pow_le_pow_right (by decide) this
      have hlt : (N + location t l) / 2 ^ d.val < N / 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have : N + location t l < 2 * N := by omega
        have : 2 * N ≤ N / 2 * 4 := by unfold N; decide
        nlinarith
      omega
  rw [hd1,pow_one] at heq'
  have hdiv : location t l / 2 = uL.val / 2 := by unfold N at *; omega
  exact hnf ⟨hwon,q,hq,l,hl,hdiv⟩

/-! #### Characterizing `observe8` / `report8` by attempt outcome -/

theorem usable_iff_readVec (e : Fin orderF ≃ F) (d : Observer.Expansion) :
    usable e d ↔
      (∃ x0 : V M 21345, List.ofFn (PrivateDraws.baseWord ∘ (Forest.tapes d).1) = List.ofFn (some ∘ x0)) ∧
      (∃ x1 : V M 8250, List.ofFn (PrivateDraws.baseWord ∘ (Forest.tapes d).2.1) = List.ofFn (some ∘ x1)) ∧
      (∃ y : V F 3072, List.ofFn (PrivateDraws.pairRead e ∘ (Forest.tapes d).2.2) = List.ofFn (some ∘ y)) := by
  have aux : ∀ {X K : Type} {n : ℕ} (f : X → Option K) (t : Fin n → X),
      (∀ j, (f (t j)).isSome = true) ↔
        ∃ y : Fin n → K, List.ofFn (f ∘ t) = List.ofFn (some ∘ y) := by
    intro X K n f t
    constructor
    · intro hall
      refine ⟨fun j => (f (t j)).get (hall j),?_⟩
      apply congrArg List.ofFn
      funext j
      simp only [Function.comp_apply,Option.some_get]
    · rintro ⟨y,hy⟩ j
      have hj := congrFun (List.ofFn_injective hy) j
      simp only [Function.comp_apply] at hj
      rw [hj]; rfl
  unfold usable
  dsimp only
  rw [aux,aux,aux]

theorem readVec_eq_X (d : Observer.Expansion)
    (hx : ∃ x : V M 8250, List.ofFn (PrivateDraws.baseWord ∘ (Forest.tapes d).2.1) = List.ofFn (some ∘ x)) :
    hx.choose = X d := by
  funext j
  have hj := congrFun (List.ofFn_injective hx.choose_spec) j
  simp only [Function.comp_apply] at hj
  rw [X,hj,Option.getD_some]

theorem readVec_eq_Ydraw (e : Fin orderF ≃ F) (d : Observer.Expansion)
    (hy : ∃ y : V F 3072, List.ofFn (PrivateDraws.pairRead e ∘ (Forest.tapes d).2.2) = List.ofFn (some ∘ y)) :
    hy.choose = Ydraw e d := by
  funext j
  have hj := congrFun (List.ofFn_injective hy.choose_spec) j
  simp only [Function.comp_apply] at hj
  rw [Ydraw,hj,Option.getD_some]

theorem supply_ok_iff (e : Fin orderF ≃ F) (b : Observer.Bundle) (i : Fin 8) :
    (supply e b i).2 = true ↔
      (b i).1 1 ≠ 0 ∧ (b i).1 2 ≠ 0 ∧ (b i).1 3 ≠ 0 ∧ usable e (b i).2.1 := by
  simp only [supply,ite_eq_left_iff,Bool.false_eq_true,imp_false,not_not]

/-- Recursive characterization of `observe8` on a suffix of length `m` starting at index `8 - m`. -/
theorem observe8_cases (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (actOf : ActiveFn)
    (x : AllWords) :
    ∀ (m : ℕ) (hm : m ≤ 8) (rs : List Reason) (hrs : rs.length = 8 - m)
      (hprev : ∀ j : Fin 8, j.val < 8 - m →
        (coinsAt e x).ok j = true ∧ (StrictRank.check e node ((byQuery x).1 j).2.2).isLeft = true),
    let b := (byQuery x).1
    let u := (byQuery x).2
    let t : Fin m → Observer.Sample := fun k => b ⟨8 - m + k.val,by omega⟩
    let res := observe8 e (coeffRelation a.statement D)
      (fun k => coeffPayment a.statement e D (realFamily e a D actOf u k)) vt
      (renderPayment e a u) Online.failed (fun _ => .failedSeed) m t rs
    (∀ i : Fin 8, 8 - m ≤ i.val → wonAttempt e x i →
      let z := (b i).2.2
      let p := points e z
      let d := (b i).2.1
      let raw := replies (nodes (tape u z)) i
      let act := actOf (X d) (copyCh e raw)
      let fix := realFixed e vt.1 (X d) raw act
      let uc := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
      let bObs := Concrete.full p (freeMap (X d)) + Concrete.full p vt.1
      let y1 := (Concrete.blocks p).openings Concrete.balance uc + Concrete.displacement p fix.batch fix.active
      let y2 := Trial.message p a.statement fix (Honest.value e 21 z.2) uc
      ∃ rs' : List Reason, rs'.length = i.val ∧
        res = renderPayment e a u rs' z bObs (y1,y2)) ∧
    ((∃ i : Fin 8, 8 - m ≤ i.val ∧ attemptLive e x i ∧
        StrictRank.check e node (b i).2.2 = .inr none) → res = .failedScan) ∧
    ((∀ i : Fin 8, 8 - m ≤ i.val →
        (coinsAt e x).ok i = true ∧ (StrictRank.check e node (b i).2.2).isLeft = true) →
      res = .exhausted) ∧
    ((¬ ∃ i : Fin 8, 8 - m ≤ i.val ∧ wonAttempt e x i) →
     (¬ ∃ i : Fin 8, 8 - m ≤ i.val ∧ attemptLive e x i ∧
        StrictRank.check e node (b i).2.2 = .inr none) →
     (¬ ∀ i : Fin 8, (coinsAt e x).ok i = true) → res = .failedSeed) := by
  intro m
  induction m with
  | zero =>
    intro _ rs _ hprev
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi; omega
    · rintro ⟨i,hi,_⟩; omega
    · intro _; rfl
    · intro _ _ hnok
      exact False.elim (hnok fun i => (hprev i i.isLt).1)
  | succ m ih =>
    intro hm rs hrs hprev
    let idx : Fin 8 := ⟨8 - (m + 1),by omega⟩
    have hidx_val : idx.val = 8 - (m + 1) := rfl
    have hidx_eq : Fin.ofNat 8 rs.length = idx := Fin.ext (by rw [hrs,hidx_val]; exact Nat.mod_eq_of_lt (by omega))
    have h0 : (⟨8 - (m + 1) + (0 : Fin (m + 1)).val,by omega⟩ : Fin 8) = idx :=
      Fin.ext (by simp [idx])
    have htail : Fin.tail (fun k : Fin (m + 1) => (byQuery x).1 ⟨8 - (m + 1) + k.val,by omega⟩) =
        (fun k : Fin m => (byQuery x).1 ⟨8 - m + k.val,by omega⟩) := by
      funext k; apply congrArg (byQuery x).1; apply Fin.ext; simp only [Fin.val_succ]; omega
    by_cases hok : (coinsAt e x).ok idx = true
    · obtain ⟨h1,h2,h3,hus⟩ := (supply_ok_iff e (byQuery x).1 idx).mp hok
      obtain ⟨hx0,hx1,hy⟩ := (usable_iff_readVec e ((byQuery x).1 idx).2.1).mp hus
      cases hchk : StrictRank.check e node ((byQuery x).1 idx).2.2 with
      | inl r =>
        have hstep :
            observe8 e (coeffRelation a.statement D)
              (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k)) vt
              (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) (m + 1)
              (fun k => (byQuery x).1 ⟨8 - (m + 1) + k.val,by omega⟩) rs =
            observe8 e (coeffRelation a.statement D)
              (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k)) vt
              (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) m
              (fun k => (byQuery x).1 ⟨8 - m + k.val,by omega⟩) (rs ++ [r]) := by
          rw [observe8]
          simp only [h0,if_neg h1,if_neg h2,if_neg h3,
            Observer.readVec,dif_pos hx0,dif_pos hx1,dif_pos hy,hchk,htail]
        have hprev' : ∀ j : Fin 8, j.val < 8 - m →
            (coinsAt e x).ok j = true ∧ (StrictRank.check e node ((byQuery x).1 j).2.2).isLeft = true := by
          intro j hj
          by_cases heq : j = idx
          · subst j; exact ⟨hok,by rw [hchk]; rfl⟩
          · exact hprev j (by have : j.val ≠ idx.val := fun h => heq (Fin.ext h); omega)
        have hih := ih (by omega) (rs ++ [r]) (by simp [hrs]; omega) hprev'
        dsimp only at hih ⊢
        rw [hstep]
        refine ⟨?_,?_,?_,?_⟩
        · intro i hi hwon
          have hne : i ≠ idx := by rintro rfl; have := hwon.2; rw [hchk] at this; cases this
          exact hih.1 i (by have : i.val ≠ idx.val := fun h => hne (Fin.ext h); omega) hwon
        · rintro ⟨i,hi,hal,hnone⟩
          have hne : i ≠ idx := by rintro rfl; rw [hchk] at hnone; cases hnone
          exact hih.2.1 ⟨i,by have : i.val ≠ idx.val := fun h => hne (Fin.ext h); omega,hal,hnone⟩
        · intro hall
          exact hih.2.2.1 (fun i hi => hall i (by omega))
        · intro hnw hns hnok
          apply hih.2.2.2
          · rintro ⟨i,hi,hw⟩; exact hnw ⟨i,by omega,hw⟩
          · rintro ⟨i,hi,ha,hn⟩; exact hns ⟨i,by omega,ha,hn⟩
          · exact hnok
      | inr opt =>
        cases opt with
        | none =>
          have hstep :
              observe8 e (coeffRelation a.statement D)
                (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k)) vt
                (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) (m + 1)
                (fun k => (byQuery x).1 ⟨8 - (m + 1) + k.val,by omega⟩) rs = .failedScan := by
            rw [observe8]
            simp only [h0,if_neg h1,if_neg h2,if_neg h3,
              Observer.readVec,dif_pos hx0,dif_pos hx1,dif_pos hy,hchk,Online.failed,if_true]
          dsimp only
          rw [hstep]
          refine ⟨?_,?_,?_,?_⟩
          · intro i hi hwon
            by_cases heq : i = idx
            · subst i; have := hwon.2; rw [hchk] at this; cases this
            · have hlt : idx < i := by
                change idx.val < i.val
                have : i.val ≠ idx.val := fun h => heq (Fin.ext h); omega
              have := (hwon.1.2 idx hlt).2
              rw [hchk] at this; cases this
          · intro _; rfl
          · intro hall
            have := (hall idx (by omega)).2
            rw [hchk] at this; cases this
          · intro _ hns _
            exact False.elim (hns ⟨idx,by omega,⟨hok,fun j hj => hprev j hj⟩,hchk⟩)
        | some z =>
          have hz_eq : z = ((byQuery x).1 idx).2.2 := check_inr_some_eq e _ _ hchk
          subst z
          have hX : hx1.choose = X ((byQuery x).1 idx).2.1 := readVec_eq_X _ hx1
          have hY : hy.choose = Ydraw e ((byQuery x).1 idx).2.1 := readVec_eq_Ydraw e _ hy
          have hem := emit_realFamily_eq e a D vt actOf (byQuery x).2 idx ((byQuery x).1 idx).2.2
            (X ((byQuery x).1 idx).2.1) (Ydraw e ((byQuery x).1 idx).2.1)
          have hstep :
              observe8 e (coeffRelation a.statement D)
                (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k)) vt
                (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) (m + 1)
                (fun k => (byQuery x).1 ⟨8 - (m + 1) + k.val,by omega⟩) rs =
              let z := ((byQuery x).1 idx).2.2
              let p := points e z
              let d := ((byQuery x).1 idx).2.1
              let raw := replies (nodes (tape (byQuery x).2 z)) idx
              let act := actOf (X d) (copyCh e raw)
              let fix := realFixed e vt.1 (X d) raw act
              let uc := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
              let bObs := Concrete.full p (freeMap (X d)) + Concrete.full p vt.1
              let y1 := (Concrete.blocks p).openings Concrete.balance uc + Concrete.displacement p fix.batch fix.active
              let y2 := Trial.message p a.statement fix (Honest.value e 21 z.2) uc
              renderPayment e a (byQuery x).2 rs z bObs (y1,y2) := by
            rw [observe8]
            simp only [h0,if_neg h1,if_neg h2,if_neg h3,
              Observer.readVec,dif_pos hx0,dif_pos hx1,dif_pos hy,hchk,hidx_eq]
            rw [hX,hY]
            dsimp only at hem ⊢
            rw [hem.1,hem.2.1,hem.2.2]
          dsimp only
          rw [hstep]
          refine ⟨?_,?_,?_,?_⟩
          · intro i hi hwon
            have heq : i = idx := by
              by_contra hne
              have hlt : idx < i := by
                change idx.val < i.val
                have : i.val ≠ idx.val := fun h => hne (Fin.ext h); omega
              have := (hwon.1.2 idx hlt).2
              rw [hchk] at this; cases this
            subst i
            exact ⟨rs,hrs,rfl⟩
          · rintro ⟨i,hi,hal,hnone⟩
            by_cases heq : i = idx
            · subst i; rw [hchk] at hnone; cases hnone
            · have hlt : idx < i := by
                change idx.val < i.val
                have : i.val ≠ idx.val := fun h => heq (Fin.ext h); omega
              have := (hal.2 idx hlt).2
              rw [hchk] at this; cases this
          · intro hall
            have := (hall idx (by omega)).2
            rw [hchk] at this; cases this
          · intro hnw _ _
            exact False.elim (hnw ⟨idx,by omega,⟨⟨hok,fun j hj => hprev j hj⟩,hchk⟩⟩)
    · -- Seed gate fails at `idx`
      have hfail : observe8 e (coeffRelation a.statement D)
          (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k)) vt
          (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) (m + 1)
          (fun k => (byQuery x).1 ⟨8 - (m + 1) + k.val,by omega⟩) rs = .failedSeed := by
        rw [observe8]
        simp only [h0]
        have hnot : ¬(((byQuery x).1 idx).1 1 ≠ 0 ∧ ((byQuery x).1 idx).1 2 ≠ 0 ∧
            ((byQuery x).1 idx).1 3 ≠ 0 ∧ usable e ((byQuery x).1 idx).2.1) :=
          fun h => hok ((supply_ok_iff e (byQuery x).1 idx).mpr h)
        by_cases h1 : ((byQuery x).1 idx).1 1 = 0
        · rw [if_pos h1]
        · rw [if_neg h1]
          by_cases h2 : ((byQuery x).1 idx).1 2 = 0
          · rw [if_pos h2]
          · rw [if_neg h2]
            by_cases h3 : ((byQuery x).1 idx).1 3 = 0
            · rw [if_pos h3]
            · rw [if_neg h3]
              have hnu : ¬ usable e ((byQuery x).1 idx).2.1 := fun hu => hnot ⟨h1,h2,h3,hu⟩
              rw [usable_iff_readVec] at hnu
              simp only [Observer.readVec]
              by_cases hx0 : ∃ y : V M 21345, List.ofFn (PrivateDraws.baseWord ∘ (Forest.tapes ((byQuery x).1 idx).2.1).1) = List.ofFn (some ∘ y)
              · rw [dif_pos hx0]
                by_cases hx1 : ∃ y : V M 8250, List.ofFn (PrivateDraws.baseWord ∘ (Forest.tapes ((byQuery x).1 idx).2.1).2.1) = List.ofFn (some ∘ y)
                · rw [dif_pos hx1]
                  have hny : ¬ ∃ y : V F 3072, List.ofFn (PrivateDraws.pairRead e ∘ (Forest.tapes ((byQuery x).1 idx).2.1).2.2) = List.ofFn (some ∘ y) :=
                    fun hy => hnu ⟨hx0,hx1,hy⟩
                  rw [dif_neg hny]
                · rw [dif_neg hx1]
              · rw [dif_neg hx0]
      dsimp only
      rw [hfail]
      refine ⟨?_,?_,?_,?_⟩
      · intro i hi hwon
        by_cases heq : i = idx
        · subst i; exact False.elim (hok hwon.1.1)
        · have hlt : idx < i := by
            change idx.val < i.val
            have : i.val ≠ idx.val := fun h => heq (Fin.ext h); omega
          exact False.elim (hok (hwon.1.2 idx hlt).1)
      · rintro ⟨i,hi,hal,_⟩
        by_cases heq : i = idx
        · subst i; exact False.elim (hok hal.1)
        · have hlt : idx < i := by
            change idx.val < i.val
            have : i.val ≠ idx.val := fun h => heq (Fin.ext h); omega
          exact False.elim (hok (hal.2 idx hlt).1)
      · intro hall
        exact False.elim (hok (hall idx (by omega)).1)
      · intro _ _ _; rfl

theorem realArith_folded_causal_open (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) (d : Observer.Expansion) {r₁ r₂ : Prefix}
    (hlow : agreeTo r₁ r₂ 13)
    (hhi : ∀ k : Fin 245, 134 ≤ k.val → k.val < 200 → r₁ k = r₂ k) :
    (realArith e a t actOf).folded d r₁ = (realArith e a t actOf).folded d r₂ := by
  have hcopy : copyCh e r₁ = copyCh e r₂ := copyCh_eq e hlow
  have hmix : mixers e r₁ = mixers e r₂ := mixers_eq e (fun k h1 h2 => hhi k h1 (by omega))
  have hg : (points e (challenges r₁)).g = (points e (challenges r₂)).g :=
    points_g_eq e (fun k h1 h2 => hhi k (by omega) (by omega))
  have halpha : (points e (challenges r₁)).alpha = (points e (challenges r₂)).alpha :=
    points_alpha_eq e (hhi ⟨197,by decide⟩ (by decide) (by decide))
      (hhi ⟨198,by decide⟩ (by decide) (by decide))
  funext c k
  simp only [realArith,hcopy,hmix]
  apply congrArg (limb c.val)
  unfold reduced batchRest
  rw [halpha,hg]

theorem operation_agreeTo (e : Fin orderF ≃ F) (x y : Prefix) (m : ℕ) (h : agreeTo x y m) :
    operation (stops e x) m = operation (stops e y) m := by
  by_cases h83 : m < 83
  · unfold operation
    by_cases h0 : m = 0
    · rw [if_pos h0,if_pos h0]
    · rw [if_neg h0,if_neg h0]
      by_cases h82 : m < 82
      · rw [if_pos h82,if_pos h82]
      · have hm82 : m = 82 := by omega
        rw [if_neg h82,if_neg h82,if_pos hm82,if_pos hm82]
  by_cases h131 : m < 131
  · let j : Fin 3 := ⟨(m - 83) / 16,by omega⟩
    let k : Fin 16 := ⟨(m - 83) % 16,by omega⟩
    have eq : m = (Schedule.number (.inl (j,k))).val := by simp only [Schedule.number,j,k]; omega
    rw [eq,(squeezeSlots _ j k 0).1,(squeezeSlots _ j k 0).1]
    have hiff : k ≤ (stops e x).outside j ↔ k ≤ (stops e y).outside j := by
      constructor
      · intro hle
        refine past (trigger e y j) (trigger e x j) k ?_ hle
        intro u hu
        unfold trigger
        have lt : u.val < (m - 83) % 16 := hu
        rw [h _ (by simp only [Schedule.number,j]; omega)]
        exact id
      · intro hle
        refine past (trigger e x j) (trigger e y j) k ?_ hle
        intro u hu
        unfold trigger
        have lt : u.val < (m - 83) % 16 := hu
        rw [h _ (by simp only [Schedule.number,j]; omega)]
        exact id
    by_cases hk : k ≤ (stops e x).outside j
    · rw [if_pos (Fin.le_def.mp hk),if_pos (Fin.le_def.mp (hiff.mp hk))]
    · rw [if_neg (fun h' => hk (Fin.le_def.mpr h')),if_neg (fun h' => hk (hiff.mpr (Fin.le_def.mpr h')))]
  by_cases heq131 : m = 131
  · subst m
    have hout : (stops e x).outside = (stops e y).outside := by
      funext j
      change earliest (fun k => _) = earliest (fun k => _)
      apply congrArg earliest
      funext k
      have he : x (Schedule.number (.inl (j,k))) = y (Schedule.number (.inl (j,k))) :=
        h _ (by simp only [Schedule.number]; omega)
      rw [he]
    simp only [operation,show (131 : ℕ) ≠ 0 by decide,show ¬(131 < 82) by decide,
      show (131 : ℕ) ≠ 82 by decide,show ¬(131 < 131) by decide,if_false,if_true,hout]
  by_cases h205 : m < 205
  · have op (s : Stops) : operation s m =
      if m = 132 then .reseedAt
      else if m = 133 then .absorb 30
      else if m < 192 then .readAt [1,((m-134)/2+1).toUInt8,((m-134)%2).toUInt8]
      else if m = 192 then .readAt [2]
      else if m < 196 then tripleAt (m-193) 31
      else if m < 200 then foldAt (m-196) 32
      else if m < 204 then foldAt (m-200) 33
      else .absorb 34 := by
      unfold operation
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),dif_neg (by omega),if_neg (by omega)]
      by_cases h132 : m = 132
      · rw [if_pos h132,if_pos h132]
      · rw [if_neg h132,if_neg h132]
        by_cases h133 : m = 133
        · rw [if_pos h133,if_pos h133]
        · rw [if_neg h133,if_neg h133]
          by_cases h192 : m < 192
          · rw [if_pos h192,if_pos h192]
          · rw [if_neg h192,if_neg h192]
            by_cases heq192 : m = 192
            · rw [if_pos heq192,if_pos heq192]
            · rw [if_neg heq192,if_neg heq192]
              by_cases h196 : m < 196
              · rw [if_pos h196,if_pos h196]
              · rw [if_neg h196,if_neg h196]
                by_cases h200 : m < 200
                · rw [if_pos h200,if_pos h200]
                · rw [if_neg h200,if_neg h200]
                  by_cases h204 : m < 204
                  · rw [if_pos h204,if_pos h204]
                  · have hm204 : m = 204 := by omega
                    rw [if_neg h204,if_neg h204,if_pos hm204]
    rw [op,op]
  by_cases h221 : m < 221
  · let j : Fin 8 := ⟨(m - 205) / 2,by omega⟩
    have op (s : Stops) : operation s m =
        if j.val ≤ s.scan.val then .readAt [if m % 2 = 1 then 1 else 2] else .skip := by
      unfold operation
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),dif_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_pos h221]
    rw [op,op]
    have hiff : j ≤ (stops e x).scan ↔ j ≤ (stops e y).scan :=
      ⟨scanPast y x j (fun k hk => (h k (by simp only [j] at hk; omega)).symm),
       scanPast x y j (fun k hk => h k (by simp only [j] at hk; omega))⟩
    by_cases hj : j ≤ (stops e x).scan
    · rw [if_pos (Fin.le_def.mp hj),if_pos (Fin.le_def.mp (hiff.mp hj))]
    · rw [if_neg (fun h' => hj (Fin.le_def.mpr h')),if_neg (fun h' => hj (hiff.mpr (Fin.le_def.mpr h')))]
  · have op (s : Stops) : operation s m =
        if m < 224 then tripleAt (m - 221) 35 else tripleAt ((m - 224) % 3) (49 + (m - 224) / 3) := by
      unfold operation
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),dif_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg h221]
    rw [op,op]

theorem parentAt_agreeTo (e : Fin orderF ≃ F) (x y : Prefix) (m : ℕ) (h : agreeTo x y m) :
    parentAt (stops e x) m = parentAt (stops e y) m := by
  by_cases h221 : m = 221
  · subst m
    have hc : challenges x = challenges y := challengePast x y h
    have hs : (stops e x).scan = (stops e y).scan := by
      unfold stops; simp only [hc]
    simp only [parentAt,endAt,show ¬(221 < 221) by decide,if_false,if_true,hs]
  · unfold parentAt endAt
    simp only [if_neg h221]

/-! #### Modular disclosed-event agreement lemmas for the winning attempt -/

theorem pre_needed (e : Fin orderF ≃ F) (x : AllWords) (l : Log) (i : Fin 8)
    (hi_spec : live e (coinsAt e x) l i ∧ verdict e l i = .inr (some (challenges (replies l i))))
    (ev : Event) (t : ℕ)
    (hk : ∀ k : Fin 245, k.val < t → time (readAt i k) < time ev)
    (hi' : ∀ j < i, ∀ k : Fin 245, time (readAt j k) < time ev) :
    needed e (coinsAt e x) (fun j' => if time j' < time ev then l j' else none) i t := by
  let lpre : Log := fun j' => if time j' < time ev then l j' else none
  have hpre_ans : ∀ j', time j' < time ev → answer lpre j' = answer l j' := by
    intro j' hlt; unfold answer; simp only [lpre,if_pos hlt]
  have hneed := needed_of_won e (coinsAt e x) l i hi_spec.1 hi_spec.2
  have hagr : agreeTo (replies lpre i) (replies l i) t :=
    fun k hkt => hpre_ans (readAt i k) (hk k hkt)
  have hprev_l : live e (coinsAt e x) lpre i := by
    refine ⟨hi_spec.1.1,fun j hj => ?_⟩
    have hrepj : replies lpre j = replies l j :=
      funext fun k => hpre_ans (readAt j k) (hi' j hj k)
    rw [verdict,hrepj]
    exact hi_spec.1.2 j hj
  have hready := enabledPast e (replies lpre i) (replies l i) t t le_rfl hagr
    ⟨(hneed t).2.1,(hneed t).2.2.1⟩
  refine ⟨hprev_l,hready.1,hready.2,?_,?_⟩
  · intro h221
    rw [challengePast (replies lpre i) (replies l i) (fun k hk' => hagr k (hk'.trans_le h221))]
    exact (hneed t).2.2.2.1 h221
  · intro h224
    rw [verdict,challengePast (replies lpre i) (replies l i) (fun k hk' => hagr k (by omega))]
    exact (hneed t).2.2.2.2 h224

theorem disclosed_leaf_eq (e : Fin orderF ≃ F) (a : Online.Input) (tw : IOP.Witness M)
    (actOf : ActiveFn) (arith : Online.Arithmetic)
    (hreal : IsRealMasked e a tw actOf arith)
    (x : AllWords) (l : Log) (i : Fin 8) (q : Sound.Sample)
    (t : Fin 3) (ul : Leaf)
    (hdisc : disclose i q (.inl ((i,t),vertex (.inl ul))))
    (hcirc_l : circles e (challenges (replies l i)).1.1 ≠ none)
    (hq_z : chooseSet ((byQuery x).1 i).2.2.1.2 = some q)
    (hal : aligned e (replies l i) (replies (nodes (tape (byQuery x).2 ((byQuery x).1 i).2.2)) i)) :
    let u := (byQuery x).2
    let z := ((byQuery x).1 i).2.2
    let d := ((byQuery x).1 i).2.1
    let p := points e z
    let raw := replies (nodes (tape u z)) i
    let act := actOf (X d) (copyCh e raw)
    let fix := realFixed e tw (X d) raw act
    let uc := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let bObs := Concrete.full p (freeMap (X d)) + Concrete.full p tw
    let y1 := (Concrete.blocks p).openings Concrete.balance uc + Concrete.displacement p fix.batch fix.active
    let y2 := Trial.message p a.statement fix (Honest.value e 21 z.2) uc
    let lpre : Log := fun j' => if time j' < time (treeAt i t (vertex (.inl ul))) then l j' else none
    treeKey ⟨a.bytes,arith⟩ (coinsAt e x) lpre (i,t) (vertex (.inl ul)) =
      tree (tape u z) (decode e raw a z bObs (y1,y2)) (i,t) (vertex (.inl ul)) := by
  intro u z d p raw act fix uc bObs y1 y2 lpre
  have hpre_ans : ∀ j', time j' < time (treeAt i t (vertex (.inl ul))) → answer lpre j' = answer l j' := by
    intro j' hlt; unfold answer; simp only [lpre,if_pos hlt]
  obtain ⟨ln,hln,hloc⟩ := disclose_leaf_eq i q t ul hdisc
  simp only [treeKey,tree,Equiv.symm_apply_apply]
  have hsalt : (coinsAt e x).salt (i,t) ul = tape u z (treeSlot ((i,t),.inl ul)) :=
    (tape_treeSlot x z (i,t) (.inl ul)).symm
  have hexp : (coinsAt e x).expansion i = d := rfl
  rw [hsalt,hexp,hreal.2]
  congr 2
  apply congrArg List.ofFn
  funext k
  have hdiv1 : k.val / 128 = k.val / 4 / 32 := by omega
  have hdiv2 : k.val / 40 = k.val / 4 / 10 := by omega
  have hch_z : challenges raw = z := challenged u z i
  rcases t with ⟨_ | _ | _ | t', ht'⟩
  · have ht0 : (⟨0,ht'⟩ : Fin 3) = 0 := rfl
    have hul : ul = Exchange.line ln := Fin.ext hloc.symm
    subst ul
    simp only [leafBytes,ht0,if_true,hdiv1]
    exact congrArg (fun w => octet w k.val)
      (realArith_firstLeaf e a tw actOf d raw z q hq_z ln hln (k.val / 4))
  · have ht1 : (⟨1,ht'⟩ : Fin 3) = 1 := rfl
    have hul : ul = Exchange.line ln := Fin.ext hloc.symm
    subst ul
    simp only [leafBytes,ht1,show (1 : Fin 3) ≠ 0 by decide,if_false,if_true,hdiv2]
    have hagr13 : agreeTo (replies lpre i) raw 13 := by
      intro k' hk'
      change answer lpre (readAt i k') = raw k'
      rw [hpre_ans (readAt i k') (priorRead_t1 i k' (vertex (.inl (Exchange.line ln))) hk')]
      exact hal k' (by omega) (enabledAll e (replies l i) hcirc_l _)
        (alwaysOpen _ _ (by omega) (by omega))
    rw [realArith_second_causal e a tw actOf d hagr13]
    exact congrArg (fun w => octet w k.val)
      (realArith_secondLeaf e a tw actOf d raw z q hq_z ln hln (k.val / 4))
  · have ht2 : (⟨2,ht'⟩ : Fin 3) = 2 := rfl
    have hul : ul = asLeaf ln := Fin.ext hloc.symm
    subst ul
    simp only [leafBytes,ht2,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
      if_false,hdiv2]
    have hlow13 : agreeTo (replies lpre i) raw 13 := by
      intro k' hk'
      change answer lpre (readAt i k') = raw k'
      rw [hpre_ans (readAt i k') (priorRead i k' (treeAt i 2 (vertex (.inl (asLeaf ln))))
        (Or.inr ⟨rfl,by change k'.val < 200; omega⟩))]
      exact hal k' (by omega) (enabledAll e (replies l i) hcirc_l _)
        (alwaysOpen _ _ (by omega) (by omega))
    have hhi200 : ∀ k' : Fin 245, 134 ≤ k'.val → k'.val < 200 → replies lpre i k' = raw k' := by
      intro k' h1 h2
      change answer lpre (readAt i k') = raw k'
      rw [hpre_ans (readAt i k') (priorRead i k' (treeAt i 2 (vertex (.inl (asLeaf ln))))
        (Or.inr ⟨rfl,by change k'.val < 200; exact h2⟩))]
      exact hal k' (by omega) (enabledAll e (replies l i) hcirc_l _)
        (alwaysOpen _ _ (by omega) (by omega))
    have hk40 : k.val / 4 < 40 := by
      have hk160 : k.val < 160 := k.isLt
      omega
    rw [realArith_folded_causal_open e a tw actOf d hlow13 hhi200]
    exact congrArg (fun w => octet w k.val)
      (realArith_foldedLeaf e a tw hreal.1 actOf d raw z hch_z q hq_z ln hln (k.val / 4) hk40)
  · omega

theorem disclosed_parent_eq (e : Fin orderF ≃ F) (c : Request)
    (x : AllWords) (l : Log) (i : Fin 8) (q : Sound.Sample)
    (t : Fin 3) (qp : Parent)
    (law : nonDeepLabels e (coinsAt e x) x l (8 * widthAttempt))
    (hwon : wonAttempt e x i)
    (hneed : ∀ n, needed e (coinsAt e x) l i n)
    (hq_z : chooseSet ((byQuery x).1 i).2.2.1.2 = some q)
    (hdisc : disclose i q (.inl ((i,t),vertex (.inr qp))))
    (pubVal : Fields) :
    let u := (byQuery x).2
    let z := ((byQuery x).1 i).2.2
    let lpre : Log := fun j' => if time j' < time (treeAt i t (vertex (.inr qp))) then l j' else none
    treeKey c (coinsAt e x) lpre (i,t) (vertex (.inr qp)) =
      tree (tape u z) pubVal (i,t) (vertex (.inr qp)) := by
  intro u z lpre
  have hpre_ans : ∀ j', time j' < time (treeAt i t (vertex (.inr qp))) → answer lpre j' = answer l j' := by
    intro j' hlt; unfold answer; simp only [lpre,if_pos hlt]
  have hch := disclose_parent_children_not_deep e x i hwon q hq_z t qp hdisc
  have hv_eq : (vertex (.inr qp)).val = qp.val := rfl
  have hN : N = 2097152 := rfl
  have ltL : time (treeAt i t (Forest.left qp)) < time (treeAt i t (vertex (.inr qp))) := by
    rw [treeTime,treeTime,hv_eq]; have := qp.isLt; simp [Forest.left]; omega
  have ltR : time (treeAt i t (Forest.right qp)) < time (treeAt i t (vertex (.inr qp))) := by
    rw [treeTime,treeTime,hv_eq]; have := qp.isLt; simp [Forest.right]; omega
  have hL : answer lpre (treeAt i t (Forest.left qp)) = x (Online.slot (treeAt i t (Forest.left qp))) := by
    rw [hpre_ans _ ltL]
    exact law _ (order _).isLt ⟨hneed (whenTree t),fun b => False.elim (Bool.false_ne_true b)⟩ hch.1
  have hR : answer lpre (treeAt i t (Forest.right qp)) = x (Online.slot (treeAt i t (Forest.right qp))) := by
    rw [hpre_ans _ ltR]
    exact law _ (order _).isLt ⟨hneed (whenTree t),fun b => False.elim (Bool.false_ne_true b)⟩ hch.2
  simp only [treeKey,tree,Equiv.symm_apply_apply]
  change branch (answer lpre (treeAt i t (Forest.left qp))) (answer lpre (treeAt i t (Forest.right qp))) =
    branch (tape u z (treeSlot ((i,t),.inr (Forest.left qp)))) (tape u z (treeSlot ((i,t),.inr (Forest.right qp))))
  rw [hL,hR]
  exact congrArg₂ branch (tape_treeSlot x z (i,t) (.inr (Forest.left qp))).symm
    (tape_treeSlot x z (i,t) (.inr (Forest.right qp))).symm

theorem disclosed_transcript_eq (e : Fin orderF ≃ F) (a : Online.Input) (tw : IOP.Witness M)
    (actOf : ActiveFn) (arith : Online.Arithmetic)
    (hreal : IsRealMasked e a tw actOf arith)
    (hv : ValidPayment a tw actOf)
    (x : AllWords) (l : Log) (i : Fin 8) (m : Fin 245)
    (law : nonDeepLabels e (coinsAt e x) x l (8 * widthAttempt))
    (hneed : ∀ n, needed e (coinsAt e x) l i n)
    (hcirc_l : circles e (challenges (replies l i)).1.1 ≠ none)
    (hscan_raw : chooseSet (challenges (replies (nodes (tape (byQuery x).2 ((byQuery x).1 i).2.2)) i)).1.2 ≠ none)
    (hal : aligned e (replies l i) (replies (nodes (tape (byQuery x).2 ((byQuery x).1 i).2.2)) i)) :
    let u := (byQuery x).2
    let z := ((byQuery x).1 i).2.2
    let d := ((byQuery x).1 i).2.1
    let p := points e z
    let raw := replies (nodes (tape u z)) i
    let act := actOf (X d) (copyCh e raw)
    let fix := realFixed e tw (X d) raw act
    let uc := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let bObs := Concrete.full p (freeMap (X d)) + Concrete.full p tw
    let y1 := (Concrete.blocks p).openings Concrete.balance uc + Concrete.displacement p fix.batch fix.active
    let y2 := Trial.message p a.statement fix (Honest.value e 21 z.2) uc
    let lpre : Log := fun j' => if time j' < time (readAt i m) then l j' else none
    Online.transcript e ⟨a.bytes,arith⟩ (coinsAt e x) lpre i m =
      absorb (tape u z) (decode e raw a z bObs (y1,y2)) e a i m := by
  intro u z d p raw act fix uc bObs y1 y2 lpre
  have hpre_ans : ∀ j', time j' < time (readAt i m) → answer lpre j' = answer l j' := by
    intro j' hlt; unfold answer; simp only [lpre,if_pos hlt]
  have hcirc_raw : circles e (challenges raw).1.1 ≠ none := by
    rw [← sameCircle e (replies l i) raw hal]; exact hcirc_l
  have hstops : stops e (replies l i) = stops e raw :=
    stops_eq_of_aligned e (replies l i) raw hal hcirc_l
  have hch_z : challenges raw = z := challenged u z i
  have hpre_m : agreeTo (replies lpre i) (replies l i) m.val :=
    fun k hkm => hpre_ans (readAt i k) (priorRead i k (readAt i m) (Or.inr ⟨rfl,hkm⟩))
  have hraw_open : ∀ k : Fin 245, k.val < m.val → openSlot e (replies lpre i) k.val →
      replies lpre i k = raw k := by
    intro k hkm hon
    rw [hpre_m k hkm]
    have hon_l : openSlot e (replies l i) k.val := by
      unfold openSlot at hon ⊢
      rwa [← operation_agreeTo e (replies lpre i) (replies l i) k.val (fun j hj => hpre_m j (hj.trans hkm))]
    by_cases hk220 : k.val ≤ 220
    · exact hal k hk220 (enabledAll e (replies l i) hcirc_l _) hon_l
    · exact (law (readAt i k) (order _).isLt ⟨hneed k.val,fun _ => hon_l⟩
        (readAt_not_deepLeaf e x i k)).trans (tape_hashAt_same x i k).symm
  have hop_eq : operation (stops e (replies lpre i)) m.val = operation (stops e raw) m.val :=
    (operation_agreeTo e (replies lpre i) (replies l i) m.val hpre_m).trans (by rw [hstops])
  have hpar_eq : parentAt (stops e (replies lpre i)) m.val = parentAt (stops e raw) m.val :=
    (parentAt_agreeTo e (replies lpre i) (replies l i) m.val hpre_m).trans (by rw [hstops])
  unfold Online.transcript absorb
  dsimp only
  have hd_eq : operation (stops e (replies lpre i)) m.val ≠ .skip →
      (if h : m.val = 0 then root lpre i 0 else
        replies lpre i ⟨parentAt (stops e (replies lpre i)) m.val,
          (backwards _ _ h).trans m.isLt⟩) =
      (if h : m.val = 0 then root (nodes (tape u z)) i 0 else
        replies (nodes (tape u z)) i ⟨parentAt (stops e (replies (nodes (tape u z)) i)) m.val,
          (backwards _ _ h).trans m.isLt⟩) := by
    intro hon
    by_cases hm0 : m.val = 0
    · rw [dif_pos hm0,dif_pos hm0]
      have hm_eq : m = 0 := Fin.ext hm0
      have lt0 : time (treeAt i 0 0) < time (readAt i m) := by
        rw [hm_eq,treeTime,readTime]; simp
      change answer lpre (treeAt i 0 0) = answer (nodes (tape u z)) (treeAt i 0 0)
      rw [hpre_ans _ lt0,
        law (treeAt i 0 0) (order _).isLt
          ⟨hneed 0,fun b => False.elim (Bool.false_ne_true b)⟩ (root_not_deepLeaf e x i 0)]
      exact (tape_treeSlot x z (i,0) (.inr 0)).symm
    · rw [dif_neg hm0,dif_neg hm0]
      have hbp : parentAt (stops e (replies lpre i)) m.val < m.val := backwards _ _ hm0
      have hon_p : openSlot e (replies lpre i) (parentAt (stops e (replies lpre i)) m.val) :=
        parentUsed (stops e (replies lpre i)) m.val hon
      have hreq := hraw_open ⟨parentAt (stops e (replies lpre i)) m.val,hbp.trans m.isLt⟩ hbp hon_p
      rw [hreq]
      exact congrArg raw (Fin.ext hpar_eq)
  have hloc_m := valid (stops e (replies lpre i)) m
  cases hop_val : operation (stops e (replies lpre i)) m.val with
  | skip =>
    have hop2 : operation (stops e (replies (nodes (tape u z)) i)) m.val = .skip := hop_eq.symm.trans hop_val
    rw [hop2]
  | start =>
    have hop2 : operation (stops e (replies (nodes (tape u z)) i)) m.val = .start := hop_eq.symm.trans hop_val
    rw [hop2,hd_eq (by rw [hop_val]; exact nofun)]
  | reseedAt =>
    have hop2 : operation (stops e (replies (nodes (tape u z)) i)) m.val = .reseedAt := hop_eq.symm.trans hop_val
    rw [hop2,hd_eq (by rw [hop_val]; exact nofun)]
  | readAt tail =>
    have hop2 : operation (stops e (replies (nodes (tape u z)) i)) m.val = .readAt tail := hop_eq.symm.trans hop_val
    rw [hop2,hd_eq (by rw [hop_val]; exact nofun)]
  | absorb r =>
    have hop2 : operation (stops e (replies (nodes (tape u z)) i)) m.val = .absorb r := hop_eq.symm.trans hop_val
    rw [hop2,hd_eq (by rw [hop_val]; exact nofun)]
    dsimp only
    rw [hop_val] at hloc_m
    cases hsh : Exchange.shape r with
    | none => simp only [Option.map_none]
    | some tn =>
      simp only [Option.map_some,Option.some.injEq]
      apply congrArg (fun rest =>
        octets (if h : m.val = 0 then root (nodes (tape u z)) i 0 else
          replies (nodes (tape u z)) i ⟨parentAt (stops e (replies (nodes (tape u z)) i)) m.val,
            (backwards _ _ h).trans m.isLt⟩) ++ [0,(160 + r).toUInt8] ++ tn.1 ++ le32 tn.2 ++ rest)
      unfold Online.body contents
      by_cases hr4 : r = 4
      · rw [if_pos hr4,if_pos hr4]
        have hm_4 : m.val = 13 := by rw [hloc_m.1,hr4]; decide
        have lt1 : time (treeAt i 1 0) < time (readAt i m) := by
          rw [treeTime,readTime,hm_4]
          simp only [show (1 : Fin 3) ≠ 0 by decide,if_false,if_true,
            show ¬(13 < 13) by decide,show (13 : ℕ) < 200 by decide]
          change 1 * 4194303 + 13 + (4194302 - 0) + 12583154 * i.val <
            2 * 4194303 + 13 + 12583154 * i.val
          omega
        apply congrArg octets
        change answer lpre (treeAt i 1 0) = answer (nodes (tape u z)) (treeAt i 1 0)
        rw [hpre_ans _ lt1,
          law (treeAt i 1 0) (order _).isLt
            ⟨hneed 0,fun b => False.elim (Bool.false_ne_true b)⟩ (root_not_deepLeaf e x i 1)]
        exact (tape_treeSlot x z (i,1) (.inr 0)).symm
      · rw [if_neg hr4,if_neg hr4]
        by_cases hr31 : r = 31
        · rw [if_pos hr31,if_pos hr31]
        · rw [if_neg hr31,if_neg hr31]
          have hword_eq : ∀ (len : ℕ), len ≤ (if r = 33 then 60 else tn.2 / 4) →
              Online.words ⟨a.bytes,arith⟩ (coinsAt e x) lpre i r len =
                rowWords (decode e raw a z bObs (y1,y2)) r len := by
            intro len hlen
            unfold Online.words rowWords
            congr 1
            apply congrArg List.ofFn
            funext kw
            have hkw : kw.val < if r = 33 then 60 else tn.2 / 4 := lt_of_lt_of_le kw.isLt hlen
            have hc_eq : arith.body ((coinsAt e x).expansion i) (replies lpre i) r kw.val =
                (decode e raw a z bObs (y1,y2)).row r kw.val := by
              have hexp : (coinsAt e x).expansion i = d := rfl
              rw [hexp,hreal.2]
              have hcausal := realArith_body_causal e a tw actOf hv d hsh hloc_m ⟨hr4,hr31⟩
                hraw_open (fun _ => hcirc_raw) (fun _ => hscan_raw)
                kw.val hkw
              rw [hcausal]
              have hbound : r ≤ 30 → r ≠ 16 → ¬r < 27 → (kw.val / 5) / 30 < 87 := by
                intro hr30 _ hr27
                have hr_ne33 : r ≠ 33 := by omega
                rw [if_neg hr_ne33] at hkw
                have h2730 : r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 := by omega
                rcases h2730 with rfl | rfl | rfl | rfl
                · have ht2 : tn.2 = 2400 := by
                    have h := hsh; unfold Exchange.shape at h; simp at h; rw [← h]
                  omega
                · unfold Exchange.shape at hsh; simp at hsh
                · unfold Exchange.shape at hsh; simp at hsh
                · have ht2 : tn.2 = 1800 := by
                    have h := hsh; unfold Exchange.shape at h; simp at h; rw [← h]
                  omega
              exact realArith_body e a tw hreal.1 actOf d raw z hch_z r kw.val hbound
            rw [hc_eq]
          by_cases hr33 : r = 33
          · rw [if_pos hr33,if_pos hr33,hword_eq 60 (by rw [if_pos hr33])]
            apply congrArg (fun d => octets d ++ rowWords (decode e raw a z bObs (y1,y2)) r 60)
            have hm_33 : m.val = 200 := by rw [hloc_m.1,hr33]; decide
            have lt2 : time (treeAt i 2 0) < time (readAt i m) := by
              rw [treeTime,readTime,hm_33]
              simp only [show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
                if_false,show ¬(200 < 13) by decide,show ¬(200 < 200) by decide]
              change 2 * 4194303 + 200 + (4194302 - 0) + 12583154 * i.val <
                3 * 4194303 + 200 + 12583154 * i.val
              omega
            change answer lpre (treeAt i 2 0) = answer (nodes (tape u z)) (treeAt i 2 0)
            rw [hpre_ans _ lt2,
              law (treeAt i 2 0) (order _).isLt
                ⟨hneed 200,fun b => False.elim (Bool.false_ne_true b)⟩ (root_not_deepLeaf e x i 2)]
            exact (tape_treeSlot x z (i,2) (.inr 0)).symm
          · rw [if_neg hr33,if_neg hr33,hword_eq (tn.2 / 4) (by rw [if_neg hr33])]

/-- Exact outcome equality: under `IsRealMasked`, `ValidPayment`, `Function.Injective x`,
`complete R`, and `deepClear e x h0`, running `runPayment` yields the exact same
`Outcome` (all 65,372 bytes and every disclosed `(key, digest)` pair) as `report8`. -/
theorem realArith_matches_report8 (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : Online.Input) (D : Geometry M F G) (vt : ValidTrace (coeffRelation a.statement D))
    (actOf : ActiveFn) (arith : Online.Arithmetic)
    (hreal : IsRealMasked e a vt.1 actOf arith)
    (hv : ValidPayment a vt.1 actOf)
    (h0 : Store) (x : AllWords)
    (inj : Function.Injective x) (all : complete R) (dc : deepClear e x h0) :
    (runPayment R e ⟨a.bytes,arith⟩ h0 x).1 =
      report8 e (renderPayment e a) D vt (realFamily e a D actOf) x := by
  let c : Request := ⟨a.bytes,arith⟩
  have hrep := replayDeep R e c h0 x inj all dc
  have hobs := observe8_cases e a D vt actOf x 8 le_rfl [] rfl (fun j hj => by omega)
  have hfn : (byQuery x).1 = (fun k : Fin 8 => (byQuery x).1 ⟨8 - 8 + k.val,by omega⟩) := by
    funext k; exact congrArg (byQuery x).1 (Fin.ext (Nat.zero_add k.val).symm)
  have hrhs : report8 e (renderPayment e a) D vt (realFamily e a D actOf) x =
      observe8 e (coeffRelation a.statement D)
        (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k)) vt
        (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) 8
        (fun k : Fin 8 => (byQuery x).1 ⟨8 - 8 + k.val,by omega⟩) [] :=
    congrArg (fun f => observe8 e (coeffRelation a.statement D)
      (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k)) vt
      (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) 8 f []) hfn
  rw [hrhs]
  change finish e (coinsAt e x) (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 = _
  dsimp only at hrep
  generalize (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 = l at hrep ⊢
  have law : nonDeepLabels e (coinsAt e x) x l (8 * widthAttempt) := hrep.1
  have hrec : replayRecord e c (coinsAt e x) x h0 l (8 * widthAttempt) := hrep.2.2.2.2
  unfold finish
  by_cases hwin : ∃ i, live e (coinsAt e x) l i ∧ verdict e l i = .inr (some (challenges (replies l i)))
  · rw [dif_pos hwin]
    set i := hwin.choose
    have hi_spec : live e (coinsAt e x) l i ∧ verdict e l i = .inr (some (challenges (replies l i))) :=
      hwin.choose_spec
    have hwon : wonAttempt e x i := (verdict_some_iff e x l law i).mp hi_spec
    obtain ⟨rs',hrs',hres⟩ := hobs.1 i (Nat.zero_le _) hwon
    rw [hres]
    set u := (byQuery x).2
    set z := ((byQuery x).1 i).2.2
    set raw_tape := replies (nodes (tape u z)) i
    set d := ((byQuery x).1 i).2.1
    set p := points e z
    set act := actOf (X d) (copyCh e raw_tape)
    set fix := realFixed e vt.1 (X d) raw_tape act
    set uc := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    set bObs := Concrete.full p (freeMap (X d)) + Concrete.full p vt.1
    set y1 := (Concrete.blocks p).openings Concrete.balance uc + Concrete.displacement p fix.batch fix.active
    set y2 := Trial.message p a.statement fix (Honest.value e 21 z.2) uc
    set l_pub := publicLog (tape u z) (decode e raw_tape a z bObs (y1,y2)) e a
    have hi_rs : Fin.ofNat 8 rs'.length = i := Fin.ext (by rw [hrs']; exact Nat.mod_eq_of_lt i.isLt)
    have hrender : renderPayment e a u rs' z bObs (y1,y2) = conclude l_pub i := by
      simp only [renderPayment,assemble,hi_rs]; rfl
    rw [hrender]
    have hal : aligned e (replies l i) raw_tape := by
      have hraw_eq : raw_tape = fun k => x (hashAt (i,k)) := funext (tape_hashAt_same x i)
      rw [hraw_eq]
      exact alignedWhenLive_nonDeep e x (coinsAt e x) l law i hi_spec.1
    have hneed : ∀ n, needed e (coinsAt e x) l i n := needed_of_won e (coinsAt e x) l i hi_spec.1 hi_spec.2
    have hcirc_l : circles e (challenges (replies l i)).1.1 ≠ none := (hneed 131).2.2.1 (by decide)
    have hscan_raw : chooseSet (challenges raw_tape).1.2 = chooseSet (challenges (replies l i)).1.2 :=
      (fields e (replies l i) raw_tape hal hcirc_l).2.symm
    have hscan_pub : chooseSet (challenges (replies l_pub i)).1.2 = chooseSet (challenges raw_tape).1.2 :=
      assembledScan e (tape u z) (decode e raw_tape a z bObs (y1,y2)) a i
    have hch_z : challenges raw_tape = z := challenged u z i
    unfold conclude
    rw [hscan_pub,hscan_raw]
    cases hq : chooseSet (challenges (replies l i)).1.2 with
    | none => rfl
    | some q =>
      have hq_z : chooseSet z.1.2 = some q := by rw [← hch_z,hscan_raw,hq]
      apply congrArg (Outcome.published i q)
      funext ev
      unfold release
      by_cases hdisc : disclose i q ev
      · rw [if_pos hdisc,if_pos hdisc]
        have hnd_ev : ¬ isDeepLeaf e x ev := disclose_not_deepLeaf e x i hwon q hq_z ev hdisc
        have hrec_ev := hrec.2 ev (order ev).isLt
        simp only [if_neg hnd_ev] at hrec_ev
        rw [hrec_ev]
        rcases ev with ⟨⟨i',t⟩,v⟩ | ⟨i',m⟩
        · have hi' : i' = i := hdisc.1
          subst i'
          have hneed_pre := pre_needed e x l i hi_spec (treeAt i t v) (whenTree t)
            (fun k hkt => priorRead i k (treeAt i t v) (Or.inr ⟨rfl,hkt⟩))
            (fun j hj k => priorRead j k (treeAt i t v) (Or.inl hj))
          have hnext : next e c (coinsAt e x) (fun j' => if time j' < time (treeAt i t v) then l j' else none) (treeAt i t v) =
              some (treeKey c (coinsAt e x) (fun j' => if time j' < time (treeAt i t v) then l j' else none) (i,t) v) :=
            if_pos hneed_pre
          change (next e c (coinsAt e x) (fun j' => if time j' < time (treeAt i t v) then l j' else none) (treeAt i t v)).map
              (fun k => (k,x (Online.slot (treeAt i t v)))) =
            some (tree (tape u z) (decode e raw_tape a z bObs (y1,y2)) (i,t) v,tape u z (Online.slot (.inl ((i,t),v))))
          rw [hnext,Option.map_some,Option.some.injEq,Prod.mk.injEq]
          refine ⟨?_,(tape_treeSlot x z (i,t) (.inr v)).symm⟩
          obtain ⟨a_v,rfl⟩ := vertex.surjective v
          rcases a_v with ul | qp
          · exact disclosed_leaf_eq e a vt.1 actOf arith hreal x l i q t ul hdisc hcirc_l hq_z hal
          · exact disclosed_parent_eq e c x l i q t qp law hwon hneed hq_z hdisc _
        · have hi' : i' = i := hdisc
          subst i'
          have hneed_pre := pre_needed e x l i hi_spec (readAt i m) m.val
            (fun k hkm => priorRead i k (readAt i m) (Or.inr ⟨rfl,hkm⟩))
            (fun j hj k => priorRead j k (readAt i m) (Or.inl hj))
          have hnext : next e c (coinsAt e x) (fun j' => if time j' < time (readAt i m) then l j' else none) (readAt i m) =
              Online.transcript e c (coinsAt e x) (fun j' => if time j' < time (readAt i m) then l j' else none) i m :=
            if_pos hneed_pre
          change (next e c (coinsAt e x) (fun j' => if time j' < time (readAt i m) then l j' else none) (readAt i m)).map
              (fun k => (k,x (hashAt (i,m)))) =
            (absorb (tape u z) (decode e raw_tape a z bObs (y1,y2)) e a i m).map
              (fun k => (k,tape u z (hashAt (i,m))))
          rw [hnext,tape_hashAt_same x i m]
          exact congrArg (Option.map (fun k => (k,x (hashAt (i,m)))))
            (disclosed_transcript_eq e a vt.1 actOf arith hreal hv x l i m law hneed hcirc_l
              (by rw [hscan_raw,hq]; exact nofun) hal)
      · rw [if_neg hdisc,if_neg hdisc]
  · rw [dif_neg hwin]
    have hnw : ¬ ∃ i : Fin 8, 8 - 8 ≤ i.val ∧ wonAttempt e x i := by
      rintro ⟨i,_,hw⟩
      exact hwin ⟨i,(verdict_some_iff e x l law i).mpr hw⟩
    by_cases hscan : ∃ i, live e (coinsAt e x) l i ∧ verdict e l i = .inr none
    · rw [if_pos hscan]
      obtain ⟨i,hl,hn⟩ := hscan
      exact (hobs.2.1 ⟨i,Nat.zero_le _,(verdict_none_iff e x l law i).mp ⟨hl,hn⟩⟩).symm
    · rw [if_neg hscan]
      have hns : ¬ ∃ i : Fin 8, 8 - 8 ≤ i.val ∧ attemptLive e x i ∧
          StrictRank.check e node ((byQuery x).1 i).2.2 = .inr none := by
        rintro ⟨i,_,ha,hn⟩
        exact hscan ⟨i,(verdict_none_iff e x l law i).mpr ⟨ha,hn⟩⟩
      by_cases hall_ok : ∀ i, (coinsAt e x).ok i = true
      · rw [if_pos hall_ok]
        have hall_left : ∀ i : Fin 8, 8 - 8 ≤ i.val →
            (coinsAt e x).ok i = true ∧ (StrictRank.check e node ((byQuery x).1 i).2.2).isLeft = true := by
          intro i _
          induction i using WellFoundedLT.induction with
          | ind i ih =>
            refine ⟨hall_ok i,?_⟩
            have hal_i : attemptLive e x i := ⟨hall_ok i,fun j hj => ih j hj (Nat.zero_le _)⟩
            cases hc : StrictRank.check e node ((byQuery x).1 i).2.2 with
            | inl _ => rfl
            | inr opt =>
              cases opt with
              | none => exact False.elim (hns ⟨i,Nat.zero_le _,hal_i,hc⟩)
              | some z =>
                have rflz := check_inr_some_eq e _ _ hc
                subst rflz
                exact False.elim (hnw ⟨i,Nat.zero_le _,⟨hal_i,hc⟩⟩)
        exact (hobs.2.2.1 hall_left).symm
      · rw [if_neg hall_ok]
        exact (hobs.2.2.2 hnw hns hall_ok).symm

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
