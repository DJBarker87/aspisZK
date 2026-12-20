import Priv.P14.Frontier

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
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace Joint
open TrialHash Sound.RO.Exchange.Strict.Sequential Concrete Concrete.Fibre

/-! ### Helper lemmas: `askPay` monotonicity, `report8` invariance under `deepAgree`,
and cross-payment key disjointness -/

theorem traceIdeal_askPay_mono {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsFor n r) (pDone : ℕ) :
    ∀ j₁ j₂ : Fin r, j₁ ≤ j₂ →
      (traceIdeal R e a w8 t h0 y pDone).askKey j₂ ≠ none →
      (traceIdeal R e a w8 t h0 y pDone).askPay j₁ ≤
      (traceIdeal R e a w8 t h0 y pDone).askPay j₂ := by
  induction t generalizing h0 pDone with
  | done v => intro _ _ _ h; exact False.elim (h rfl)
  | ask b k ih =>
    intro j₁ j₂ hle hj₂
    refine Fin.cases ?_ ?_ j₁ hle
    · intro _
      refine Fin.cases ?_ ?_ j₂ hj₂
      · intro _; exact le_rfl
      · intro j₂' hj₂'
        exact (traceIdeal_mono R e a w8 (k (response R h0 b (y.2 0)))
          (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone).2.2 j₂' hj₂'
    · intro j₁' hle
      refine Fin.cases ?_ ?_ j₂ hle hj₂
      · intro hle _; exact False.elim (Nat.not_lt_zero j₁'.val hle)
      · intro j₂' hle' hj₂'
        exact ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
          j₁' j₂' (Fin.succ_le_succ_iff.mp hle') hj₂'
  | pay i k ih =>
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
    exact ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)

theorem askPay_lt_imp_lt {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsFor n r) (pDone : ℕ)
    {j₁ j₂ : Fin r} (hj₁ : (traceIdeal R e a w8 t h0 y pDone).askKey j₁ ≠ none)
    (hlt : (traceIdeal R e a w8 t h0 y pDone).askPay j₁ <
           (traceIdeal R e a w8 t h0 y pDone).askPay j₂) : j₁ < j₂ := by
  by_contra hge
  have hle : j₂ ≤ j₁ := not_lt.mp hge
  have hmono := traceIdeal_askPay_mono R e a w8 t h0 y pDone j₂ j₁ hle hj₁
  omega

/-- `report8` is invariant under changing deep-leaf output slots. -/
theorem report8_deepAgree (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : ValidTrace (coeffRelation a.statement D)) (actOf : ActiveFn)
    {x₁ x₂ : AllWords} (hagr : deepAgree e x₁ x₂) :
    report8 e (renderPayment e a) D vt (realFamily e a D actOf) x₁ =
    report8 e (renderPayment e a) D vt (realFamily e a D actOf) x₂ := by
  have hobs₁ := observe8_cases e a D vt actOf x₁ 8 le_rfl [] rfl (fun j hj => by omega)
  have hobs₂ := observe8_cases e a D vt actOf x₂ 8 le_rfl [] rfl (fun j hj => by omega)
  have hfn (x : AllWords) :
      report8 e (renderPayment e a) D vt (realFamily e a D actOf) x =
      observe8 e (coeffRelation a.statement D)
        (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k)) vt
        (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) 8
        (fun k : Fin 8 => (byQuery x).1 ⟨8 - 8 + k.val,by omega⟩) [] :=
    congrArg (fun f => observe8 e (coeffRelation a.statement D)
      (fun k => coeffPayment a.statement e D (realFamily e a D actOf (byQuery x).2 k)) vt
      (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) 8 f [])
      (funext fun k => congrArg (byQuery x).1 (Fin.ext (Nat.zero_add k.val).symm))
  rw [hfn x₁,hfn x₂]
  have hq : (byQuery x₁).1 = (byQuery x₂).1 := deepAgree_byQuery_fst hagr
  have hc : coinsAt e x₁ = coinsAt e x₂ := deepAgree_coinsAt hagr
  have hal : ∀ i, attemptLive e x₁ i ↔ attemptLive e x₂ i := deepAgree_attemptLive hagr
  have hwon : ∀ i, wonAttempt e x₁ i ↔ wonAttempt e x₂ i := deepAgree_wonAttempt hagr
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
      apply hagr
      intro ev ⟨i',t',u',heq,_⟩ hs; subst heq
      exact slot_ne_hashAt (i',t') (vertex (.inl u')) i k hs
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
        have hnd : ¬ isDeepLeaf e x₁ ev := disclose_not_deepLeaf e x₁ i hi q hqset₁ ev hdisc
        rcases ev with ⟨⟨i',t⟩,v⟩ | ⟨i',m⟩
        · have hi' : i' = i := hdisc.1
          subst i'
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
              have hsalt : x₁ (treeSlot ((i,t),.inl ul)) = x₂ (treeSlot ((i,t),.inl ul)) := by
                apply hagr; intro ev' ⟨i₀,t₀,u₀,heq,_⟩ hs; subst heq
                exact slot_ne_salt (i₀,t₀) (i,t) (vertex (.inl u₀)) ul hs
              rw [hsalt]
            · simp only [tree,Equiv.symm_apply_apply]
              have hchp := disclose_parent_children_not_deep e x₁ i hi q hqset₁ t qp hdisc
              change branch (tape (byQuery x₁).2 _ (treeSlot ((i,t),.inr (Forest.left qp))))
                  (tape (byQuery x₁).2 _ (treeSlot ((i,t),.inr (Forest.right qp)))) =
                branch (tape (byQuery x₂).2 _ (treeSlot ((i,t),.inr (Forest.left qp))))
                  (tape (byQuery x₂).2 _ (treeSlot ((i,t),.inr (Forest.right qp))))
              rw [tape_treeSlot,tape_treeSlot,tape_treeSlot,tape_treeSlot]
              have hL : x₁ (Online.slot (treeAt i t (Forest.left qp))) = x₂ (Online.slot (treeAt i t (Forest.left qp))) :=
                hagr _ (fun ev' hd' hs => hchp.1 (Online.distinct hs ▸ hd'))
              have hR : x₁ (Online.slot (treeAt i t (Forest.right qp))) = x₂ (Online.slot (treeAt i t (Forest.right qp))) :=
                hagr _ (fun ev' hd' hs => hchp.2 (Online.distinct hs ▸ hd'))
              exact congrArg₂ branch hL hR
          · change tape (byQuery x₁).2 _ (treeSlot ((i,t),.inr v)) = tape (byQuery x₂).2 _ (treeSlot ((i,t),.inr v))
            rw [tape_treeSlot,tape_treeSlot]
            exact hagr _ (fun ev' hd' hs => hnd (Online.distinct (a₂ := Sum.inl ((i,t),v)) hs ▸ hd'))
        · have hi' : i' = i := hdisc
          subst i'
          change (absorb (tape (byQuery x₁).2 _) _ e a i m).map (fun k => (k,tape (byQuery x₁).2 _ (hashAt (i,m)))) =
            (absorb (tape (byQuery x₂).2 _) _ e a i m).map (fun k => (k,tape (byQuery x₂).2 _ (hashAt (i,m))))
          rw [tape_hashAt_same x₁ i m,tape_hashAt_same x₂ i m,hq]
          have hm_eq : x₁ (hashAt (i,m)) = x₂ (hashAt (i,m)) :=
            hagr _ (fun ev' ⟨i₀,t₀,u₀,heq,_⟩ hs => by subst heq; exact slot_ne_hashAt (i₀,t₀) (vertex (.inl u₀)) i m hs)
          rw [hm_eq]
          apply congrArg (Option.map (fun k => (k,x₂ (hashAt (i,m)))))
          have hraw' : replies (nodes (tape (byQuery x₁).2 ((byQuery x₂).1 i).2.2)) i =
              replies (nodes (tape (byQuery x₂).2 ((byQuery x₂).1 i).2.2)) i := by
            have h := hraw; rw [hq] at h; exact h
          have hrt : ∀ t : Fin 3, root (nodes (tape (byQuery x₁).2 ((byQuery x₂).1 i).2.2)) i t =
              root (nodes (tape (byQuery x₂).2 ((byQuery x₂).1 i).2.2)) i t := by
            intro t
            change tape (byQuery x₁).2 _ (treeSlot ((i,t),.inr 0)) = tape (byQuery x₂).2 _ (treeSlot ((i,t),.inr 0))
            rw [tape_treeSlot,tape_treeSlot]
            exact hagr _ (fun ev' hd' hs => root_not_deepLeaf e x₁ i t (Online.distinct (a₂ := treeAt i t 0) hs ▸ hd'))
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
            have hli : attemptLive e x₁ i := ⟨hall i,fun j hj => ih j hj (Nat.zero_le _)⟩
            cases hchk : StrictRank.check e node ((byQuery x₁).1 i).2.2 with
            | inl _ => rfl
            | inr opt =>
              cases opt with
              | none => exact False.elim (hs ⟨i,hli,hchk⟩)
              | some z =>
                have hz := check_inr_some_eq e _ _ hchk; subst hz
                exact False.elim (hw ⟨i,hli,hchk⟩)
        rw [hobs₁.2.2.1 hleft,hobs₂.2.2.1 (fun i hi => by rw [← hc,← hq]; exact hleft i hi)]
      · rw [hobs₁.2.2.2 (fun ⟨i,_,h⟩ => hw ⟨i,h⟩) (fun ⟨i,_,h1,h2⟩ => hs ⟨i,h1,h2⟩) hall,
            hobs₂.2.2.2 (fun ⟨i,_,h⟩ => hw ⟨i,(hwon i).mpr h⟩)
              (fun ⟨i,_,h1,h2⟩ => hs ⟨i,(hal i).mpr h1,by rw [hq]; exact h2⟩)
              (fun h => hall (fun i => by rw [hc]; exact h i))]

/-! ### Cross-payment key disjointness lemmas -/

/-- Any key satisfying `origin2 x₁ k ev₁` and `origin2 x₂ k ev₂` forces a word collision between `x₁` and `x₂`. -/
theorem origin2_collision {x₁ x₂ : AllWords} {k : Bytes} {ev₁ ev₂ : Event}
    (h₁ : origin2 x₁ k ev₁) (h₂ : origin2 x₂ k ev₂) :
    ∃ s₁ s₂ : Fin internal, x₁ s₁ = x₂ s₂ := by
  have ho₁ := origin2_imp_origin x₁ k ev₁ h₁
  have ho₂ := origin2_imp_origin x₂ k ev₂ h₂
  rcases ev₁ with ⟨t₁,v₁⟩ | ⟨i₁,m₁⟩
  · obtain ⟨a₁,rfl⟩ := vertex.surjective v₁
    rcases a₁ with u₁ | q₁
    · simp only [origin,Equiv.symm_apply_apply] at ho₁
      rcases ev₂ with ⟨t₂,v₂⟩ | ⟨i₂,m₂⟩
      · obtain ⟨a₂,rfl⟩ := vertex.surjective v₂
        rcases a₂ with u₂ | q₂
        · simp only [origin,Equiv.symm_apply_apply] at ho₂
          exact ⟨treeSlot (t₁,.inl u₁),treeSlot (t₂,.inl u₂),ho₁.2.symm.trans ho₂.2⟩
        · simp only [origin,Equiv.symm_apply_apply] at ho₂; omega
      · obtain ⟨o₂,_,_,hext₂,_⟩ := ho₂
        have := markSize o₂ k.length hext₂; omega
    · simp only [origin,Equiv.symm_apply_apply] at ho₁
      rcases ev₂ with ⟨t₂,v₂⟩ | ⟨i₂,m₂⟩
      · obtain ⟨a₂,rfl⟩ := vertex.surjective v₂
        rcases a₂ with u₂ | q₂
        · simp only [origin,Equiv.symm_apply_apply] at ho₂; omega
        · simp only [origin,Equiv.symm_apply_apply] at ho₂
          exact ⟨Online.slot (.inl (t₁,Forest.left q₁)),Online.slot (.inl (t₂,Forest.left q₂)),
            ho₁.2.2.symm.trans ho₂.2.2⟩
      · obtain ⟨o₂,_,_,_,hne52,_⟩ := ho₂
        exact False.elim (hne52 ho₁.1 ho₁.2.1)
  · obtain ⟨o₁,p₁,_,hext₁,hne52₁,hdig₁,_⟩ := ho₁
    rcases ev₂ with ⟨t₂,v₂⟩ | ⟨i₂,m₂⟩
    · obtain ⟨a₂,rfl⟩ := vertex.surjective v₂
      rcases a₂ with u₂ | q₂
      · simp only [origin,Equiv.symm_apply_apply] at ho₂
        have := markSize o₁ k.length hext₁; omega
      · simp only [origin,Equiv.symm_apply_apply] at ho₂
        exact False.elim (hne52₁ ho₂.1 ho₂.2.1)
    · obtain ⟨o₂,p₂,_,hext₂,_,hdig₂,_⟩ := ho₂
      obtain ⟨_,hoff⟩ := classes o₁ o₂ k.length hext₁ hext₂
      exact ⟨Online.slot p₁,Online.slot p₂,hdig₁.symm.trans ((congrArg (digest k) hoff).trans hdig₂)⟩

/-- Any key with `deepBranchShape e x₁ h₁ ev₁ k` has length 66, head 0x52, and at least one
of its two 32-byte halves (`digest k 2` or `digest k 34`) equal to a word of `x₁`. -/
theorem deepBranch_collision_origin2 {e : Fin orderF ≃ F} {x₁ x₂ : AllWords} {h₁ : Store}
    {k : Bytes} {ev₁ ev₂ : Event}
    (hb : deepBranchShape e x₁ h₁ ev₁ k) (ho : origin2 x₂ k ev₂) :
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

/-- Every key released by a real `runPayment` (under `replayDeep`) satisfies `origin2` or `deepBranchShape`. -/
theorem released_origin2_or_branch {R : Finset Bytes} {e : Fin orderF ≃ F} {c : Request}
    {h0 : Store} {x : AllWords} (inj : Function.Injective x) (all : complete R) (dc : deepClear e x h0)
    {ev : Event} {k : Bytes} {d : Digest}
    (hrel : released (runPayment R e c h0 x).1 ev = some (k,d)) :
    origin2 x k ev ∧ ¬ isDeepLeaf e x ev ∧ d = x (Online.slot ev) := by
  have hrep := replayDeep R e c h0 x inj all dc
  change released (finish e (coinsAt e x) (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1) ev = some (k,d) at hrel
  dsimp only at hrep
  generalize (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 = l at hrep hrel
  unfold finish at hrel
  split_ifs at hrel with hwin
  · set i := hwin.choose
    have hi_spec := hwin.choose_spec
    have hwon : wonAttempt e x i := (verdict_some_iff e x l hrep.1 i).mp hi_spec
    unfold conclude at hrel
    cases hq : chooseSet (challenges (replies l i)).1.2 with
    | none => rw [hq] at hrel; cases hrel
    | some q =>
      rw [hq] at hrel
      change release l i q ev = some (k,d) at hrel
      unfold release at hrel
      by_cases hdisc : disclose i q ev
      · rw [if_pos hdisc] at hrel
        have hcirc : circles e (challenges (replies l i)).1.1 ≠ none :=
          ((StrictRank.publishes e node _ _).mp hi_spec.2).1.1
        have hal := alignedWhenLive_nonDeep e x (coinsAt e x) l hrep.1 i hi_spec.1
        have hscan_raw : chooseSet ((byQuery x).1 i).2.2.1.2 = some q := by
          have hch : challenges (fun k => x (hashAt (i,k))) = ((byQuery x).1 i).2.2 := rfl
          rw [← hch,(fields e (replies l i) (fun k => x (hashAt (i,k))) hal hcirc).2.symm,hq]
        have hnd := disclose_not_deepLeaf e x i hwon q hscan_raw ev hdisc
        rcases hrep.2.2.1 ev k d (order ev).isLt hrel with ⟨ho,hndv,_⟩ | ⟨hb,_⟩
        · exact ⟨ho,hnd,hndv hnd⟩
        · obtain ⟨i₀,t₀,q₀,rfl,_,hdeepL,_⟩ := hb
          have hi₀ : i₀ = i := hdisc.1; subst hi₀
          exact False.elim ((disclose_parent_children_not_deep e x i hwon q hscan_raw t₀ q₀ hdisc).1 hdeepL)
      · rw [if_neg hdisc] at hrel; cases hrel
  · cases hrel
  · cases hrel
  · cases hrel

/-! ### Main coupled store invariant and exact view equality on `GoodIdeal` -/

section Coupled
variable {I V : Type} {n0 r0 : ℕ} (U : Finset Bytes) (e : Fin orderF ≃ F)
  (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
  (w8 : ∀ i, Witness8 (statement (family i)))
  (actOf : ∀ _ : I, ActiveFn)
  (t0 : Client I V n0 r0)

local notation "tr0" => traceIdeal U e (statement ∘ family) w8 t0 start
local notation "φ0" => swapCoins U e family w w8 t0

/-- What an extra entry `hR k = some d` (with `hI k = none`) can look like after `pDone` payments. -/
def ExtraEntry (y0 : CoinsFor n0 r0) (pDone : ℕ) (k : Bytes) (d : Digest) : Prop :=
  ∃ (m : Fin n0) (idx : I) (ev : Event),
    m.val < pDone ∧ (tr0 y0 0).payReq m = some idx ∧
    ((isDeepLeaf e (y0.1 m) ev ∧
      leafKeyOf U e (request (w idx)) (y0.1 m) ev = some k ∧
      d = (φ0 y0).1 m (Online.slot ev)) ∨
     (¬ isDeepLeaf e (y0.1 m) ev ∧
      (∀ i_w q_w, wonAttempt e (y0.1 m) i_w →
        chooseSet ((byQuery (y0.1 m)).1 i_w).2.2.1.2 = some q_w → ¬ disclose i_w q_w ev) ∧
      attemptLive e (y0.1 m) (attemptOf ev) ∧
      d = (φ0 y0).1 m (Online.slot ev) ∧
      (origin2 ((φ0 y0).1 m) k ev ∨
       ∃ (i : Fin 8) (trIdx : Fin 3) (qp : Parent),
         ev = treeAt i trIdx (vertex (.inr qp)) ∧ N / 2 - 1 ≤ qp.val ∧
         isDeepLeaf e (y0.1 m) (treeAt i trIdx (Forest.left qp)) ∧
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
def RealStoreInv (y0 : CoinsFor n0 r0) (pDone : ℕ) (hR hI : Store) : Prop :=
  (∀ k d, hI k = some d → hR k = some d) ∧
  (∀ k d, hI k = none → hR k = some d → ExtraEntry U e family w w8 t0 y0 pDone k d) ∧
  (∀ (m : Fin n0) (idx : I) (ev : Event) (k : Bytes),
    m.val < pDone → (tr0 y0 0).payReq m = some idx →
    isDeepLeaf e (y0.1 m) ev →
    leafKeyOf U e (request (w idx)) (y0.1 m) ev = some k →
    (tr0 y0 0).payStore m k = none →
    hR k = some ((φ0 y0).1 m (Online.slot ev)))

/-- Any extra entry from an earlier payment `m < pDone` cannot collide with a non-deep key of
a later payment `m' ≥ pDone` (`m'.val ≥ pDone`). -/
theorem extra_no_origin2_later (all : complete U) {y0 : CoinsFor n0 r0}
    (hg : GoodIdeal U e family w8 t0 y0) {pDone : ℕ} {k : Bytes} {d : Digest}
    (hex : ExtraEntry U e family w w8 t0 y0 pDone k d)
    {m' : Fin n0} (hm' : pDone ≤ m'.val) {ev' : Event}
    (ho' : origin2 ((φ0 y0).1 m') k ev') : False := by
  have hinj := swapCoins_inj_all U e family w w8 t0 all hg
  have hB1 := hg.1
  obtain ⟨m,idx,ev,hlt,_,hcase⟩ := hex
  have hne : m ≠ m' := fun heq => by subst heq; omega
  rcases hcase with ⟨hdl,hlk,_⟩ | ⟨_,_,_,_,hshape⟩
  · obtain ⟨i,trIdx,u,rfl,_⟩ := hdl
    have hinjm : Function.Injective (y0.1 m) := fun s₁ s₂ heq => by
      by_contra hns; exact hB1 ⟨m,m,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
    have ho_m := (leafKeyOf_origin2 U e (request (w idx)) (y0.1 m) hinjm all i trIdx u hlk).1
    have ho_m' : origin2 ((φ0 y0).1 m) k (treeAt i trIdx (vertex (.inl u))) := by
      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho_m ⊢
      refine ⟨ho_m.1,ho_m.2.trans ?_⟩
      exact swapCoins_deepAgree U e family w w8 t0 (y := y0) m (treeSlot ((i,trIdx),.inl u))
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
theorem extra_no_branch_half_later (all : complete U) {y0 : CoinsFor n0 r0}
    (hg : GoodIdeal U e family w8 t0 y0) {pDone : ℕ} {dL dR : Digest} {d : Digest}
    (hex : ExtraEntry U e family w w8 t0 y0 pDone (branch dL dR) d)
    {m' : Fin n0} (hm' : pDone ≤ m'.val) {s' : Fin internal}
    (hhalf : dL = (φ0 y0).1 m' s' ∨ dR = (φ0 y0).1 m' s')
    (hother : ∀ m : Fin n0, m.val < pDone → ∀ j b i t u,
      (tr0 y0 0).askKey j = some b → (tr0 y0 0).askStore j b = none →
      isDeepLeaf e (y0.1 m) (treeAt i t (vertex (.inl u))) →
      origin2 (y0.1 m) b (treeAt i t (vertex (.inl u))) →
      y0.2 j ≠ (φ0 y0).1 m' s') : False := by
  have hinj := swapCoins_inj_all U e family w w8 t0 all hg
  have hB1 := hg.1
  obtain ⟨m,idx,ev,hlt,_,hcase⟩ := hex
  have hne : m ≠ m' := fun heq => by subst heq; omega
  have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
  have hhd : (branch dL dR).head? = some 0x52 := rfl
  rcases hcase with ⟨hdl,hlk,_⟩ | ⟨_,_,_,_,hshape⟩
  · obtain ⟨i,trIdx,u,rfl,_⟩ := hdl
    have hinjm : Function.Injective (y0.1 m) := fun s₁ s₂ heq => by
      by_contra hns; exact hB1 ⟨m,m,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
    have ho := (leafKeyOf_origin2 U e (request (w idx)) (y0.1 m) hinjm all i trIdx u hlk).1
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
      have hdeepR := (left_right_deep_iff e (y0.1 m) i trIdx qp).mp hdeepL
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

theorem report8_eq_of_w8_eq {a : Online.Input} {e : Fin orderF ≃ F}
    {D₁ : Geometry M F G} {vt₁ : ValidTrace (coeffRelation a.statement D₁)}
    {f₁ : Family8 a D₁}
    {w : Witness8 a} (h : (⟨D₁,vt₁,f₁⟩ : Witness8 a) = w) (x : AllWords) :
    report8 e (renderPayment e a) D₁ vt₁ f₁ x = report8 e (renderPayment e a) w.1 w.2.1 w.2.2 x := by
  cases h; rfl

/-- No earlier payment's released key can match an `origin2` key of a later payment `m'`. -/
theorem released_no_origin2_later (all : complete U)
    (hreal : RealWitnesses e family w actOf) (hw8 : w8 = witness8Of e family w actOf)
    {y0 : CoinsFor n0 r0} (hg : GoodIdeal U e family w8 t0 y0)
    {m m' : Fin n0} (hlt : m < m') {idx : I}
    (_ : (tr0 y0 0).payReq m = some idx)
    (hout : (tr0 y0 0).payOut m = report8 e (renderPayment e (statement (family idx)))
      (w8 idx).1 (w8 idx).2.1 (w8 idx).2.2 (y0.1 m))
    {k : Bytes} {d : Digest} {ev : Event}
    (hrel : released ((tr0 y0 0).payOut m) ev = some (k,d))
    {ev' : Event} (ho' : origin2 ((φ0 y0).1 m') k ev') : False := by
  have hB1 := hg.1
  have hinjm : Function.Injective (y0.1 m) := fun s₁ s₂ heq => by
    by_contra hns; exact hB1 ⟨m,m,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
  have hmatch : (runPayment U e (request (w idx)) start (y0.1 m)).1 = (tr0 y0 0).payOut m := by
    have hreq_eq : request (w idx) = ⟨(statement (family idx)).bytes,(w idx).2.2.2⟩ := rfl
    rw [hout,hreq_eq]
    exact (realArith_matches_report8 U e (statement (family idx)) (w idx).1 (toCoeffTrace (w idx).2.1)
      (actOf idx) (w idx).2.2.2 (hreal idx).1 (hreal idx).2 start (y0.1 m) hinjm all
      (deepClear_start e (y0.1 m))).trans (report8_eq_of_w8_eq (congrFun hw8 idx).symm (y0.1 m))
  rw [← hmatch] at hrel
  obtain ⟨ho_m,hnd_m,_⟩ := released_origin2_or_branch hinjm all (deepClear_start e (y0.1 m)) hrel
  -- Lift `origin2 (y0.1 m) k ev` to `origin2 ((φ0 y0).1 m) k ev`!
  have hphi_m : origin2 ((φ0 y0).1 m) k ev := by
    have hagr := swapCoins_deepAgree U e family w w8 t0 (y := y0) m
    rcases ev with ⟨⟨i,t⟩,v⟩ | ⟨i,rIdx⟩
    · obtain ⟨a,rfl⟩ := vertex.surjective v
      rcases a with u | qp
      · simp only [origin2,Equiv.symm_apply_apply] at ho_m ⊢
        exact ⟨ho_m.1,ho_m.2.trans (hagr _ (fun ev₀ ⟨i₀,t₀,u₀,heq,_⟩ hs => by subst heq; exact slot_ne_salt (i₀,t₀) (i,t) (vertex (.inl u₀)) u hs))⟩
      · simp only [origin2,Equiv.symm_apply_apply] at ho_m ⊢
        -- `ev` was released by `runPayment start`, so its children are NOT deep leaves!
        -- Wait: `released_origin2_or_branch` already ensures `ev` is disclosed, hence children non-deep!
        -- Actually even simpler: we directly check `ho_m` against `ho'`!
        -- Let's check if either child is deep: wait, in `released_origin2_or_branch`, if `ev` were a deep height-1 parent,
        -- `deep_parent` is NEVER disclosed! We prove that cleanly below.
        have hch_nd : ¬ isDeepLeaf e (y0.1 m) (treeAt i t (Forest.left qp)) ∧
            ¬ isDeepLeaf e (y0.1 m) (treeAt i t (Forest.right qp)) := by
          -- Directly from `hrel` (disclose i q ev)!
          have hrep := replayDeep U e (request (w idx)) start (y0.1 m) hinjm all (deepClear_start e (y0.1 m))
          change released (finish e (coinsAt e (y0.1 m)) (replaySlots U e (request (w idx)) (coinsAt e (y0.1 m)) (8 * widthAttempt) order.symm (fun _ => none) start (y0.1 m ∘ reserve)).1) _ = some (k,d) at hrel
          dsimp only at hrep
          generalize (replaySlots U e (request (w idx)) (coinsAt e (y0.1 m)) (8 * widthAttempt) order.symm (fun _ => none) start (y0.1 m ∘ reserve)).1 = l at hrep hrel
          unfold finish at hrel
          split_ifs at hrel with hwin
          · set iw := hwin.choose with hiw_def
            have hi_spec : live e (coinsAt e (y0.1 m)) l iw ∧
                verdict e l iw = Sum.inr (some (challenges (replies l iw))) := hwin.choose_spec
            have hwon := (verdict_some_iff e (y0.1 m) l hrep.1 iw).mp hi_spec
            unfold conclude at hrel
            cases hq : chooseSet (challenges (replies l iw)).1.2 with
            | none => rw [hq] at hrel; cases hrel
            | some q =>
              rw [hq] at hrel; change release l iw q _ = some (k,d) at hrel; unfold release at hrel
              by_cases hdisc : disclose iw q (Sum.inl ((i,t),vertex (.inr qp)))
              · have hiw : iw = i := hdisc.1.symm
                rw [hiw] at hi_spec hwon hq hdisc
                have hcirc : circles e (challenges (replies l i)).1.1 ≠ none :=
                  ((StrictRank.publishes e node _ _).mp hi_spec.2).1.1
                have hal := alignedWhenLive_nonDeep e (y0.1 m) (coinsAt e (y0.1 m)) l hrep.1 i hi_spec.1
                have hscan : chooseSet ((byQuery (y0.1 m)).1 i).2.2.1.2 = some q := by
                  have hch : challenges (fun k => y0.1 m (hashAt (i,k))) = ((byQuery (y0.1 m)).1 i).2.2 := rfl
                  rw [← hch,(fields e (replies l i) _ hal hcirc).2.symm,hq]
                exact disclose_parent_children_not_deep e (y0.1 m) i hwon q hscan t qp hdisc
              · rw [if_neg hdisc] at hrel; cases hrel
          · cases hrel
          · cases hrel
          · cases hrel
        refine ⟨ho_m.1,ho_m.2.1,
          ho_m.2.2.1.trans (hagr (Online.slot (treeAt i t (Forest.left qp))) (fun ev₀ hd₀ hs => hch_nd.1 (Online.distinct hs ▸ hd₀))),
          ho_m.2.2.2.trans (hagr (Online.slot (treeAt i t (Forest.right qp))) (fun ev₀ hd₀ hs => hch_nd.2 (Online.distinct hs ▸ hd₀)))⟩
    · refine ⟨?_,?_⟩
      · obtain ⟨o,p,hp,hext,h66,hdig,hrest⟩ := ho_m.1
        -- Wait: `p` in `marked2` is `treeAt i 0 0` or `readAt i j`, neither is deep!
        obtain ⟨o₂,p₂,hp₂,hext₂,hdig₂⟩ := ho_m.2
        have hnd₂ : ¬ isDeepLeaf e (y0.1 m) p₂ := by
          rcases hp₂ with rfl | ⟨j,rfl⟩
          · exact root_not_deepLeaf e (y0.1 m) i 0
          · exact readAt_not_deepLeaf e (y0.1 m) i j
        -- Since `marked` and `marked2` share the same `digest k (offset o)` via `classes`, `p = p₂`!
        obtain ⟨_,hoff⟩ := classes o o₂ k.length hext hext₂
        have hp_eq : p = p₂ := Online.distinct (hinjm (hdig.symm.trans ((congrArg (digest k) hoff).trans hdig₂)))
        subst hp_eq
        refine ⟨o,p,hp,hext,h66,hdig.trans (hagr _ (fun ev₀ hd₀ hs => hnd₂ (by rw [Online.distinct hs.symm]; exact hd₀))),hrest⟩
      · obtain ⟨o₂,p₂,hp₂,hext₂,hdig₂⟩ := ho_m.2
        have hnd₂ : ¬ isDeepLeaf e (y0.1 m) p₂ := by
          rcases hp₂ with rfl | ⟨j,rfl⟩
          · exact root_not_deepLeaf e (y0.1 m) i 0
          · exact readAt_not_deepLeaf e (y0.1 m) i j
        exact ⟨o₂,p₂,hp₂,hext₂,hdig₂.trans (hagr _ (fun ev₀ hd₀ hs => hnd₂ (by rw [Online.distinct hs.symm]; exact hd₀)))⟩
  obtain ⟨s₁,s₂,hcol⟩ := origin2_collision hphi_m ho'
  have hinj := swapCoins_inj_all U e family w w8 t0 all hg
  exact (ne_of_lt hlt) (Prod.mk.inj (hinj m m' s₁ s₂ hcol)).1

/-- Helper: `y0.2 j ≠ (φ0 y0).1 m' s'` whenever `j` hits a deep leaf with `askPay j ≤ m'.val`. -/
theorem pre_deep_ans_ne_phi (all : complete U) {y0 : CoinsFor n0 r0}
    (hg : GoodIdeal U e family w8 t0 y0)
    {j : Fin r0} {b : Bytes} {m : Fin n0} {i : Fin 8} {trIdx : Fin 3} {u : Leaf}
    (ha : (tr0 y0 0).askKey j = some b) (hs : (tr0 y0 0).askStore j b = none)
    (hdl : isDeepLeaf e (y0.1 m) (treeAt i trIdx (vertex (.inl u))))
    (ho : origin2 (y0.1 m) b (treeAt i trIdx (vertex (.inl u))))
    {m' : Fin n0} (hle : (tr0 y0 0).askPay j ≤ m'.val) (s' : Fin internal) :
    y0.2 j ≠ (φ0 y0).1 m' s' := by
  have hB1 := hg.1
  have hB4d := hg.2.2.2.2.2.2.1
  have hB4e := hg.2.2.2.2.2.2.2
  by_cases hsw : ∃ j_sw ev_sw, IsSwap U e family w w8 t0 y0 j_sw m' ev_sw ∧ Online.slot ev_sw = s'
  · obtain ⟨j_sw,ev_sw,hswap,rfl⟩ := hsw
    rw [swapCoins_word_of_swap U e family w w8 t0 all hB1 hswap]
    have hlt_pay : (tr0 y0 0).askPay j < (tr0 y0 0).askPay j_sw :=
      lt_of_le_of_lt hle hswap.choose_spec.choose_spec.2.2.1
    have hlt_j : j < j_sw :=
      askPay_lt_imp_lt U e (statement ∘ family) w8 t0 start y0 0 (by rw [ha]; exact nofun) hlt_pay
    intro heq
    exact hB4e ⟨j,j_sw,hlt_j,⟨b,m,i,trIdx,u,ha,hs,hdl,ho⟩,heq.symm⟩
  · rw [swapCoins_word_of_not_swap U e family w w8 t0 hsw]
    intro heq
    exact hB4d ⟨j,b,m,i,trIdx,u,m',s',ha,hs,hdl,ho,heq⟩

/-- On `GoodIdeal y0`, if `RealStoreInv pDone hR hI` holds right before payment `m = ⟨pDone, _⟩`
(where `hI = tr0.payStore m`), then `deepClear e (φ0.1 m) hR` holds! -/
theorem realStoreInv_deepClear (all : complete U)
    (hreal : RealWitnesses e family w actOf) (hw8 : w8 = witness8Of e family w actOf)
    {y0 : CoinsFor n0 r0} (hg : GoodIdeal U e family w8 t0 y0)
    {m : Fin n0} {hR : Store}
    (hinv : RealStoreInv U e family w w8 t0 y0 m.val hR ((tr0 y0 0).payStore m))
    (hreqm : (tr0 y0 0).payReq m ≠ none)
    (hout_all : ∀ m' : Fin n0, ∀ idx', (tr0 y0 0).payReq m' = some idx' →
      (tr0 y0 0).payOut m' = report8 e (renderPayment e (statement (family idx')))
        (w8 idx').1 (w8 idx').2.1 (w8 idx').2.2 (y0.1 m')) :
    deepClear e ((φ0 y0).1 m) hR := by
  have hB1 := hg.1
  have hB2 := hg.2.1
  have hB3 := hg.2.2.1
  have hB4a := hg.2.2.2.1
  have hB4b := hg.2.2.2.2.1
  have hB4c := hg.2.2.2.2.2.1
  have hB4d := hg.2.2.2.2.2.2.1
  have hagr := swapCoins_deepAgree U e family w w8 t0 (y := y0) m
  have hinj := swapCoins_inj_all U e family w w8 t0 all hg
  have hmem_tr := (traceIdeal_store_mem U e (statement ∘ family) w8 t0 start y0 0).2 m hreqm
  -- Helper: any deep leaf of `m` present in `hR` must come from an earlier external query `j'`!
  have hdeep_src : ∀ (ev : Event) (k : Bytes) (d : Digest),
      isDeepLeaf e ((φ0 y0).1 m) ev → origin2 ((φ0 y0).1 m) k ev → hR k = some d →
      ∃ j' : Fin r0, (tr0 y0 0).askPay j' ≤ m.val ∧ (tr0 y0 0).askKey j' = some k ∧
        (tr0 y0 0).askStore j' k = none ∧ y0.2 j' = d := by
    intro ev k d hdl ho hhR
    have hdl_y : isDeepLeaf e (y0.1 m) ev := (deepAgree_isDeepLeaf hagr ev).mpr hdl
    obtain ⟨i,trIdx,u,rfl,_⟩ := hdl_y
    have hcap : capKey k := by simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho; unfold capKey; omega
    cases hhI : (tr0 y0 0).payStore m k with
    | none =>
      exact False.elim (extra_no_origin2_later U e family w w8 t0 all hg (hinv.2.1 k d hhI hhR) le_rfl ho)
    | some d' =>
      have hd_eq : d' = d := Option.some.inj ((hinv.1 k d' hhI).symm.trans hhR)
      subst hd_eq
      rcases hmem_tr k (all k hcap) d' hhI with hstart | ⟨j',hle,ha,hs,hd'⟩ | ⟨m',hlt,hreq',ev',hrel⟩
      · cases hstart
      · exact ⟨j',by simpa using hle,ha,hs,hd'⟩
      · obtain ⟨idx',hidx'⟩ := Option.ne_none_iff_exists'.mp hreq'
        exact False.elim (released_no_origin2_later U e family w w8 actOf t0 all hreal hw8 hg hlt
          hidx' (hout_all m' idx' hidx') hrel ho)
  refine ⟨?_,?_,?_⟩
  · -- Clause 1: live non-deep event of `φ0.1 m` has `hR k = none`
    intro ev k hal hnd ho
    by_contra hne
    obtain ⟨d,hhR⟩ := Option.ne_none_iff_exists'.mp hne
    cases hhI : (tr0 y0 0).payStore m k with
    | none =>
      exact extra_no_origin2_later U e family w w8 t0 all hg (hinv.2.1 k d hhI hhR) le_rfl ho
    | some d' =>
      have hcap : capKey k := by
        have ho_orig := origin2_imp_origin _ _ _ ho
        exact (pinned ((φ0 y0).1 m) k ev ho_orig).1
      rcases hmem_tr k (all k hcap) d' hhI with hstart | ⟨j',hle,ha,_,_⟩ | ⟨m',hlt,hreq',ev',hrel⟩
      · cases hstart
      · have hle' : (tr0 y0 0).askPay j' ≤ m.val := by simpa using hle
        have hal_y : attemptLive e (y0.1 m) (attemptOf ev) := (deepAgree_attemptLive hagr _).mpr hal
        have hnd_y : ¬ isDeepLeaf e (y0.1 m) ev := (deepAgree_isDeepLeaf hagr ev).not.mpr hnd
        rcases ev with ⟨⟨i,trIdx⟩,v⟩ | ⟨i,kIdx⟩
        · obtain ⟨av,rfl⟩ := vertex.surjective v
          rcases av with u | qp
          · have hfr : isFrontierLeaf e (y0.1 m) i trIdx u := by
              by_contra hnf; exact hnd_y ⟨i,trIdx,u,rfl,hnf⟩
            have ho_y : origin2 (y0.1 m) k (treeAt i trIdx (vertex (.inl u))) := by
              simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho ⊢
              exact ⟨ho.1,ho.2.trans (hagr _ (fun ev₀ ⟨i₀,t₀,u₀,heq,_⟩ hs => by
                subst heq; exact slot_ne_salt (i₀,t₀) (i,trIdx) (vertex (.inl u₀)) u hs)).symm⟩
            exact hB2 ⟨j',k,m,i,trIdx,u,ha,hfr,Or.inl hle',ho_y⟩
          · simp only [origin2,Equiv.symm_apply_apply] at ho
            by_cases hdeepL : isDeepLeaf e (y0.1 m) (treeAt i trIdx (Forest.left qp))
            · have hq : N / 2 - 1 ≤ qp.val := by
                obtain ⟨_,_,u,heq,_⟩ := hdeepL
                exact (left_is_leaf_iff qp).mp ⟨u,(Prod.mk.inj (Sum.inl.inj heq)).2⟩
              have hdeepR := (left_right_deep_iff e (y0.1 m) i trIdx qp).mp hdeepL
              by_cases hswL : ∃ jL evL, IsSwap U e family w w8 t0 y0 jL m evL ∧
                  Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
              · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
                have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
                subst hevL
                obtain ⟨bL,haL,hoL,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswapL
                by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                    Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                  have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                  subst hevR
                  obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswapR
                  exact hB4a ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩
                · have hR_eq : (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.right qp))) =
                      y0.1 m (Online.slot (treeAt i trIdx (Forest.right qp))) :=
                    swapCoins_word_of_not_swap U e family w w8 t0 hswR
                  exact hB4b ⟨m,i,trIdx,qp,jL,j',bL,k,hq,hdeepL,haL,ha,ho.1,ho.2.1,
                    Or.inl ⟨hoL,ho.2.2.2.trans hR_eq⟩⟩
              · have hL_eq : (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.left qp))) =
                    y0.1 m (Online.slot (treeAt i trIdx (Forest.left qp))) :=
                  swapCoins_word_of_not_swap U e family w w8 t0 hswL
                by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                    Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                  have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                  subst hevR
                  obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswapR
                  exact hB4b ⟨m,i,trIdx,qp,jR,j',bR,k,hq,hdeepL,haR,ha,ho.1,ho.2.1,
                    Or.inr ⟨hoR,ho.2.2.1.trans hL_eq⟩⟩
                · have hR_eq : (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.right qp))) =
                      y0.1 m (Online.slot (treeAt i trIdx (Forest.right qp))) :=
                    swapCoins_word_of_not_swap U e family w w8 t0 hswR
                  exact hB4c ⟨j',k,m,i,trIdx,qp,ha,Or.inl hle',
                    by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                       exact ⟨ho.1,ho.2.1,ho.2.2.1.trans hL_eq,ho.2.2.2.trans hR_eq⟩⟩
            · have hdeepR : ¬ isDeepLeaf e (y0.1 m) (treeAt i trIdx (Forest.right qp)) :=
                fun hR => hdeepL ((left_right_deep_iff e (y0.1 m) i trIdx qp).mpr hR)
              have hL_eq := (hagr (Online.slot (treeAt i trIdx (Forest.left qp))) (fun ev₀ hd₀ hs => hdeepL (Online.distinct hs ▸ hd₀))).symm
              have hR_eq := (hagr (Online.slot (treeAt i trIdx (Forest.right qp))) (fun ev₀ hd₀ hs => hdeepR (Online.distinct hs ▸ hd₀))).symm
              exact hB4c ⟨j',k,m,i,trIdx,qp,ha,Or.inl hle',
                by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                   exact ⟨ho.1,ho.2.1,ho.2.2.1.trans hL_eq,ho.2.2.2.trans hR_eq⟩⟩
        · have ho_y : marked2 (y0.1 m) k i kIdx := by
            obtain ⟨⟨o,p,hp,hext,h66,hdig,hrest⟩,⟨o₂,p₂,hp₂,hext₂,hdig₂⟩⟩ := ho
            have hnd₂ : ¬ isDeepLeaf e (y0.1 m) p₂ := by
              rcases hp₂ with rfl | ⟨j,rfl⟩
              · exact root_not_deepLeaf e (y0.1 m) i 0
              · exact readAt_not_deepLeaf e (y0.1 m) i j
            have hinj_phi : Function.Injective ((φ0 y0).1 m) := fun s₁ s₂ heq => (Prod.mk.inj (hinj m m s₁ s₂ heq)).2
            obtain ⟨_,hoff⟩ := classes o o₂ k.length hext hext₂
            have hp_eq : p = p₂ := Online.distinct (hinj_phi (hdig.symm.trans ((congrArg (digest k) hoff).trans hdig₂)))
            subst hp_eq
            have hslot_eq := (hagr (Online.slot p) (fun ev₀ hd₀ hs => hnd₂ (Online.distinct hs ▸ hd₀))).symm
            exact ⟨⟨o,p,hp,hext,h66,hdig.trans hslot_eq,hrest⟩,⟨o₂,p,hp₂,hext₂,hdig₂.trans hslot_eq⟩⟩
          exact hB3 ⟨j',k,m,i,kIdx,ha,hal_y,Or.inl hle',ho_y⟩
      · obtain ⟨idx',hidx'⟩ := Option.ne_none_iff_exists'.mp hreq'
        exact released_no_origin2_later U e family w w8 actOf t0 all hreal hw8 hg hlt
          hidx' (hout_all m' idx' hidx') hrel ho
  · -- Clause 2: any pre-hit deep leaf digest in `hR` is distinct from all words of `φ0.1 m`
    intro ev k d hdl ho hhR a
    obtain ⟨j',hle,ha,hs,rfl⟩ := hdeep_src ev k d hdl ho hhR
    have hdl_y : isDeepLeaf e (y0.1 m) ev := (deepAgree_isDeepLeaf hagr ev).mpr hdl
    obtain ⟨i,trIdx,u,rfl,hnd⟩ := hdl_y
    have ho_y : origin2 (y0.1 m) k (treeAt i trIdx (vertex (.inl u))) := by
      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho ⊢
      exact ⟨ho.1,ho.2.trans (hagr _ (fun ev₀ ⟨i₀,t₀,u₀,heq,_⟩ hs => by
        subst heq; exact slot_ne_salt (i₀,t₀) (i,trIdx) (vertex (.inl u₀)) u hs)).symm⟩
    exact pre_deep_ans_ne_phi U e family w w8 t0 all hg ha hs ⟨i,trIdx,u,rfl,hnd⟩ ho_y hle a
  · -- Clause 3: deep height-1 parent `qp`
    intro i trIdx qp hq hdeepL
    have hdeepL_y : isDeepLeaf e (y0.1 m) (treeAt i trIdx (Forest.left qp)) :=
      (deepAgree_isDeepLeaf hagr _).mpr hdeepL
    have hdeepR : isDeepLeaf e ((φ0 y0).1 m) (treeAt i trIdx (Forest.right qp)) :=
      (left_right_deep_iff e _ i trIdx qp).mp hdeepL
    have hdeepR_y : isDeepLeaf e (y0.1 m) (treeAt i trIdx (Forest.right qp)) :=
      (deepAgree_isDeepLeaf hagr _).mpr hdeepR
    have ho_lift : ∀ (v : Vertex) (k : Bytes), isDeepLeaf e (y0.1 m) (treeAt i trIdx v) →
        origin2 ((φ0 y0).1 m) k (treeAt i trIdx v) → origin2 (y0.1 m) k (treeAt i trIdx v) := by
      intro v k ⟨i₀,t₀,u₀,heq,_⟩ ho
      have h1 := Prod.mk.inj (Sum.inl.inj heq)
      rcases Prod.mk.inj h1.1 with ⟨rfl,rfl⟩
      rw [h1.2] at ho ⊢
      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho ⊢
      exact ⟨ho.1,ho.2.trans (hagr _ (fun ev₀ ⟨i₁,t₁,u₁,heq1,_⟩ hs => by
        subst heq1; exact slot_ne_salt (i₁,t₁) (i,trIdx) (vertex (.inl u₁)) u₀ hs)).symm⟩
    refine ⟨?_,?_⟩
    · rintro ⟨⟨kL,hoL,hRL⟩,⟨kR,hoR,hRR⟩⟩
      obtain ⟨dL,hdL⟩ := Option.ne_none_iff_exists'.mp hRL
      obtain ⟨dR,hdR⟩ := Option.ne_none_iff_exists'.mp hRR
      obtain ⟨jL,_,haL,_,_⟩ := hdeep_src _ kL dL hdeepL hoL hdL
      obtain ⟨jR,_,haR,_,_⟩ := hdeep_src _ kR dR hdeepR hoR hdR
      exact hB4a ⟨m,i,trIdx,qp,hq,hdeepL_y,
        ⟨jL,kL,haL,ho_lift _ kL hdeepL_y hoL⟩,⟨jR,kR,haR,ho_lift _ kR hdeepR_y hoR⟩⟩
    · intro dL dR hbr
      by_contra hne
      obtain ⟨d,hhR⟩ := Option.ne_none_iff_exists'.mp hne
      have hother_ne : ∀ (s' : Fin internal),
          ∀ m' : Fin n0, m'.val < m.val → ∀ j b i' t' u',
          (tr0 y0 0).askKey j = some b → (tr0 y0 0).askStore j b = none →
          isDeepLeaf e (y0.1 m') (treeAt i' t' (vertex (.inl u'))) →
          origin2 (y0.1 m') b (treeAt i' t' (vertex (.inl u'))) →
          y0.2 j ≠ (φ0 y0).1 m s' := by
        intro s' m' hlt' j b i' t' u' ha hs hdl' ho'
        -- Either `tr0.askPay j ≤ m.val` (covered by `pre_deep_ans_ne_phi`), or `m.val < tr0.askPay j`!
        -- Wait: in `ExtraEntry`, `j` was a pre-payment hit for `m' < m`, so `askPay j ≤ m'.val < m.val`!
        -- Wait: we didn't record `askPay j ≤ m'.val` in `ExtraEntry` — let's check both `askPay j ≤ m.val` and `m.val < askPay j`!
        by_cases hle' : (tr0 y0 0).askPay j ≤ m.val
        · exact pre_deep_ans_ne_phi U e family w w8 t0 all hg ha hs hdl' ho' hle' s'
        · -- If `m.val < tr0.askPay j`, then for `y0.2 j = (φ0 y0).1 m s'`:
          by_cases hsw : ∃ j_sw ev_sw, IsSwap U e family w w8 t0 y0 j_sw m ev_sw ∧ Online.slot ev_sw = s'
          · obtain ⟨j_sw,ev_sw,hswap,rfl⟩ := hsw
            rw [swapCoins_word_of_swap U e family w w8 t0 all hB1 hswap]
            intro heq
            rcases lt_trichotomy j j_sw with hltj | rfl | hgtj
            · exact hg.2.2.2.2.2.2.2 ⟨j,j_sw,hltj,⟨b,m',i',t',u',ha,hs,hdl',ho'⟩,heq.symm⟩
            · -- `j = j_sw`: then `origin2 (y0.1 m') b` AND `origin2 (y0.1 m) b` -> contradicts `B1` since `m' < m`!
              obtain ⟨b',ha',ho_m,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswap
              obtain rfl := Option.some.inj (ha.symm.trans ha')
              obtain ⟨s₁,s₂,hcol⟩ := origin2_collision ho' ho_m
              exact hB1 ⟨m',m,s₁,s₂,fun h => (ne_of_lt hlt') (congrArg Fin.val (Prod.mk.inj h).1),hcol⟩
            · obtain ⟨b',ha',ho_m,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswap
              obtain ⟨i₂,t₂,u₂,heq2,hnd2⟩ := hswap.choose_spec.choose_spec.2.2.2.2.1
              subst heq2
              have hst' : (tr0 y0 0).askStore j_sw b' = none := by
                obtain ⟨b'',_,ha'',hs'',_⟩ := hswap
                obtain rfl := Option.some.inj (ha'.symm.trans ha''); exact hs''
              exact hg.2.2.2.2.2.2.2 ⟨j_sw,j,hgtj,⟨b',m,i₂,t₂,u₂,ha',hst',⟨i₂,t₂,u₂,rfl,hnd2⟩,ho_m⟩,heq⟩
          · rw [swapCoins_word_of_not_swap U e family w w8 t0 hsw]
            intro heq
            exact hB4d ⟨j,b,m',i',t',u',m,s',ha,hs,hdl',ho',heq⟩
      cases hhI : (tr0 y0 0).payStore m (branch dL dR) with
      | none =>
        have hex := hinv.2.1 (branch dL dR) d hhI hhR
        rcases hbr with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,rfl⟩
        · exact extra_no_branch_half_later U e family w w8 t0 all hg hex le_rfl (Or.inl rfl) (hother_ne _)
        · exact extra_no_branch_half_later U e family w w8 t0 all hg hex le_rfl (Or.inl rfl) (hother_ne _)
        · exact extra_no_branch_half_later U e family w w8 t0 all hg hex le_rfl (Or.inr rfl) (hother_ne _)
      | some d' =>
        have hcap : capKey (branch dL dR) := by unfold capKey; simp [branch,octets]
        rcases hmem_tr (branch dL dR) (all _ hcap) d' hhI with hstart | ⟨j',hle,ha,_,_⟩ | ⟨m',hlt,hreq',ev',hrel⟩
        · cases hstart
        · have hle' : (tr0 y0 0).askPay j' ≤ m.val := by simpa using hle
          have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
          have hhd : (branch dL dR).head? = some 0x52 := rfl
          rcases hbr with ⟨rfl,rfl⟩ | ⟨rfl,kR,hoR,hhR_R⟩ | ⟨⟨kL,hoL,hhR_L⟩,rfl⟩
          · -- `(φL, φR)`
            by_cases hswL : ∃ jL evL, IsSwap U e family w w8 t0 y0 jL m evL ∧
                Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
            · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
              have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
              subst hevL
              obtain ⟨bL,haL,hoL,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswapL
              by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                  Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
              · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                subst hevR
                obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswapR
                exact hB4a ⟨m,i,trIdx,qp,hq,hdeepL_y,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩
              · have hR_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswR
                exact hB4b ⟨m,i,trIdx,qp,jL,j',bL,branch _ _,hq,hdeepL_y,haL,ha,hlen,hhd,
                  Or.inl ⟨hoL,(Exchange.pieces _ _).2.trans hR_eq⟩⟩
            · have hL_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswL
              by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                  Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
              · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                subst hevR
                obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswapR
                exact hB4b ⟨m,i,trIdx,qp,jR,j',bR,branch _ _,hq,hdeepL_y,haR,ha,hlen,hhd,
                  Or.inr ⟨hoR,(Exchange.pieces _ _).1.trans hL_eq⟩⟩
              · have hR_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswR
                exact hB4c ⟨j',branch _ _,m,i,trIdx,qp,ha,Or.inl hle',
                  by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                     exact ⟨hlen,hhd,(Exchange.pieces _ _).1.trans hL_eq,(Exchange.pieces _ _).2.trans hR_eq⟩⟩
          · -- `(φL, preHit dR)`
            obtain ⟨jR,_,haR,_,_⟩ := hdeep_src _ kR dR hdeepR hoR hhR_R
            have hoR_y := ho_lift _ kR hdeepR_y hoR
            by_cases hswL : ∃ jL evL, IsSwap U e family w w8 t0 y0 jL m evL ∧
                Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
            · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
              have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
              subst hevL
              obtain ⟨bL,haL,hoL,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswapL
              exact hB4a ⟨m,i,trIdx,qp,hq,hdeepL_y,⟨jL,bL,haL,hoL⟩,⟨jR,kR,haR,hoR_y⟩⟩
            · have hL_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswL
              exact hB4b ⟨m,i,trIdx,qp,jR,j',kR,branch _ dR,hq,hdeepL_y,haR,ha,hlen,hhd,
                Or.inr ⟨hoR_y,(Exchange.pieces _ dR).1.trans hL_eq⟩⟩
          · -- `(preHit dL, φR)`
            obtain ⟨jL,_,haL,_,_⟩ := hdeep_src _ kL dL hdeepL hoL hhR_L
            have hoL_y := ho_lift _ kL hdeepL_y hoL
            by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
            · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
              have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
              subst hevR
              obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswapR
              exact hB4a ⟨m,i,trIdx,qp,hq,hdeepL_y,⟨jL,kL,haL,hoL_y⟩,⟨jR,bR,haR,hoR⟩⟩
            · have hR_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswR
              exact hB4b ⟨m,i,trIdx,qp,jL,j',kL,branch dL _,hq,hdeepL_y,haL,ha,hlen,hhd,
                Or.inl ⟨hoL_y,(Exchange.pieces dL _).2.trans hR_eq⟩⟩
        · -- Earlier payment `m' < m` disclosed `branch dL dR`: contradicts `swapCoins_inj_all`!
          obtain ⟨idx',hidx'⟩ := Option.ne_none_iff_exists'.mp hreq'
          have hinjm' : Function.Injective (y0.1 m') := fun s₁ s₂ heq => by
            by_contra hns; exact hB1 ⟨m',m',s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
          have hmatch' : (runPayment U e (request (w idx')) start (y0.1 m')).1 = (tr0 y0 0).payOut m' := by
            have hreq_eq : request (w idx') = ⟨(statement (family idx')).bytes,(w idx').2.2.2⟩ := rfl
            rw [hout_all m' idx' hidx',hreq_eq]
            exact (realArith_matches_report8 U e (statement (family idx')) (w idx').1 (toCoeffTrace (w idx').2.1)
              (actOf idx') (w idx').2.2.2 (hreal idx').1 (hreal idx').2 start (y0.1 m') hinjm' all
              (deepClear_start e (y0.1 m'))).trans (report8_eq_of_w8_eq (congrFun hw8 idx').symm (y0.1 m'))
          rw [← hmatch'] at hrel
          obtain ⟨ho_m',_,_⟩ := released_origin2_or_branch hinjm' all (deepClear_start e (y0.1 m')) hrel
          have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
          have hhd : (branch dL dR).head? = some 0x52 := rfl
          rcases ev' with ⟨t',v'⟩ | ⟨i',k'⟩
          · obtain ⟨a',rfl⟩ := vertex.surjective v'
            rcases a' with u' | q'
            · simp only [origin2,Equiv.symm_apply_apply] at ho_m'; omega
            · simp only [origin2,Equiv.symm_apply_apply] at ho_m'
              have hL_m' : dL = y0.1 m' (Online.slot (.inl (t',Forest.left q'))) :=
                (Exchange.pieces dL dR).1.symm.trans ho_m'.2.2.1
              have hR_m' : dR = y0.1 m' (Online.slot (.inl (t',Forest.right q'))) :=
                (Exchange.pieces dL dR).2.symm.trans ho_m'.2.2.2
              have hne_mm' : m ≠ m' := (ne_of_lt hlt).symm
              have hno_phi : ∀ (s₁ s₂ : Fin internal), (φ0 y0).1 m s₁ = y0.1 m' s₂ → False := by
                intro s₁ s₂ heq
                by_cases hsw : ∃ j_sw ev_sw, IsSwap U e family w w8 t0 y0 j_sw m ev_sw ∧ Online.slot ev_sw = s₁
                · obtain ⟨j_sw,ev_sw,hswap,rfl⟩ := hsw
                  rw [swapCoins_word_of_swap U e family w w8 t0 all hB1 hswap] at heq
                  obtain ⟨b_sw,ha_sw,ho_sw,_⟩ := isSwap_origin2 U e family w w8 t0 all hB1 hswap
                  obtain ⟨i₂,t₂,u₂,heq2,hnd2⟩ := hswap.choose_spec.choose_spec.2.2.2.2.1
                  subst heq2
                  have hst_sw : (tr0 y0 0).askStore j_sw b_sw = none := by
                    obtain ⟨b'',_,ha'',hs'',_⟩ := hswap
                    obtain rfl := Option.some.inj (ha_sw.symm.trans ha''); exact hs''
                  exact hB4d ⟨j_sw,b_sw,m,i₂,t₂,u₂,m',s₂,ha_sw,hst_sw,⟨i₂,t₂,u₂,rfl,hnd2⟩,ho_sw,heq⟩
                · rw [swapCoins_word_of_not_swap U e family w w8 t0 hsw] at heq
                  exact hB1 ⟨m,m',s₁,s₂,fun h => hne_mm' (Prod.mk.inj h).1,heq⟩
              rcases hbr with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,rfl⟩
              · exact hno_phi _ _ hL_m'
              · exact hno_phi _ _ hL_m'
              · exact hno_phi _ _ hR_m'
          · obtain ⟨_,_,_,_,hne52,_⟩ := ho_m'.1; exact hne52 hlen hhd

theorem traceIdeal_payStore_le_askStore {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsFor n r) (pDone : ℕ) :
    ∀ (m : Fin n) (j : Fin r) (k : Bytes) (d : Digest),
      (traceIdeal R e a w8 t h0 y pDone).payReq m ≠ none →
      (traceIdeal R e a w8 t h0 y pDone).askKey j ≠ none →
      pDone + m.val < (traceIdeal R e a w8 t h0 y pDone).askPay j →
      k ∈ R → (traceIdeal R e a w8 t h0 y pDone).payStore m k = some d →
      (traceIdeal R e a w8 t h0 y pDone).askStore j k = some d := by
  induction t generalizing h0 pDone with
  | done v => intro m _ _ _ hm; exact False.elim (hm rfl)
  | ask b k ih =>
    intro m j key d hm hj hlt hmem hps
    refine Fin.cases ?_ ?_ j hj hlt
    · intro _ hlt0
      have h0 : (traceIdeal R e a w8 (.ask b k) h0 y pDone).askPay 0 = pDone := rfl
      rw [h0] at hlt0; omega
    · intro j' hj' hlt'
      exact ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
        m j' key d hm hj' hlt' hmem hps
  | pay i k ih =>
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
    intro m j key d hm hj hlt hmem hps
    refine Fin.cases ?_ ?_ m hm hlt hps
    · intro _ _ hps0
      exact (traceIdeal_mono R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).1
        j hj key hmem d (publish_mono h0 o key d hps0)
    · intro m' hm' hlt' hps'
      have hlt'' : (pDone + 1) + m'.val <
          (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).askPay j := by
        have heq : (traceIdeal R e a w8 (.pay i k) h0 y pDone).askPay j =
            (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).askPay j := rfl
        rw [← heq]; simp only [Fin.val_succ] at hlt'; omega
      exact ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) m' j key d hm' hj hlt'' hmem hps'

theorem traceIdeal_payOut_eq {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsFor n r) (pDone : ℕ) :
    ∀ (m : Fin n) (idx : I), (traceIdeal R e a w8 t h0 y pDone).payReq m = some idx →
      (traceIdeal R e a w8 t h0 y pDone).payOut m =
      report8 e (renderPayment e (a idx)) (w8 idx).1 (w8 idx).2.1 (w8 idx).2.2 (y.1 m) := by
  induction t generalizing h0 pDone with
  | done v => intro _ _ h; simp only [traceIdeal] at h; cases h
  | ask b k ih =>
    exact ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
  | pay i k ih =>
    intro m idx hreq
    refine Fin.cases ?_ ?_ m hreq
    · intro h0
      simp only [traceIdeal,Fin.cons_zero] at h0 ⊢
      obtain rfl := Option.some.inj h0; rfl
    · intro m' hm'
      let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
      exact ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) m' idx hm'

/-- Compact execution summary recorded from either real or ideal execution; uniquely determines
`IdealTrace` from `t` and initial store `start`. -/
structure ExecSummary (I : Type) (n r : ℕ) where
  askKey : Fin r → Option Bytes
  askAns : Fin r → Digest
  payReq : Fin n → Option I
  payOut : Fin n → Outcome

def realSummary {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w : ∀ i, Online.Witness (a i)) :
    {n r : ℕ} → Client I V n r → Store → CoinsFor n r → ExecSummary I n r
  | _,_,.done _,_,_ => ⟨fun _ => none,fun _ => 0,fun _ => none,fun _ => .failedSeed⟩
  | _,_,.ask b k,h,x =>
    let ans := response R h b (x.2 0)
    let sub := realSummary R e a w (k ans) (save R h b (x.2 0)) (x.1,Fin.tail x.2)
    ⟨Fin.cons (some b) sub.askKey,Fin.cons ans sub.askAns,sub.payReq,sub.payOut⟩
  | _,_,.pay i k,h,x =>
    let z := runPayment R e (request (w i)) h (x.1 0)
    let sub := realSummary R e a w (k (serialise z.1)) z.2 (Fin.tail x.1,x.2)
    ⟨sub.askKey,sub.askAns,Fin.cons (some i) sub.payReq,Fin.cons z.1 sub.payOut⟩

def idealSummary {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i)) :
    {n r : ℕ} → Client I V n r → Store → CoinsFor n r → ExecSummary I n r
  | _,_,.done _,_,_ => ⟨fun _ => none,fun _ => 0,fun _ => none,fun _ => .failedSeed⟩
  | _,_,.ask b k,h,y =>
    let ans := response R h b (y.2 0)
    let sub := idealSummary R e a w8 (k ans) (save R h b (y.2 0)) (y.1,Fin.tail y.2)
    ⟨Fin.cons (some b) sub.askKey,Fin.cons ans sub.askAns,sub.payReq,sub.payOut⟩
  | _,_,.pay i k,h,y =>
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y.1 0)
    let sub := idealSummary R e a w8 (k (serialise o)) (publish h o) (Fin.tail y.1,y.2)
    ⟨sub.askKey,sub.askAns,Fin.cons (some i) sub.payReq,Fin.cons o sub.payOut⟩

theorem traceIdeal_eq_of_summary_eq {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8 (a i))
    (t : Client I V n r) (h0 : Store) (y₁ y₂ : CoinsFor n r) (pDone : ℕ)
    (hs : idealSummary R e a w8 t h0 y₁ = idealSummary R e a w8 t h0 y₂) :
    traceIdeal R e a w8 t h0 y₁ pDone = traceIdeal R e a w8 t h0 y₂ pDone := by
  induction t generalizing h0 pDone with
  | done v => rfl
  | ask b k ih =>
    have hans : response R h0 b (y₁.2 0) = response R h0 b (y₂.2 0) := by
      have h := congrArg (fun s => s.askAns 0) hs
      simpa only [idealSummary,Fin.cons_zero] using h
    have hsave : save R h0 b (y₁.2 0) = save R h0 b (y₂.2 0) := by
      simp only [save,hans]
    have hsub : idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₁.1,Fin.tail y₁.2) =
        idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₂.1,Fin.tail y₂.2) := by
      have hak : ∀ j, (idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₁.1,Fin.tail y₁.2)).askKey j =
          (idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₂.1,Fin.tail y₂.2)).askKey j := fun j => by
        have h := congrArg (fun s => s.askKey j.succ) hs
        simpa only [idealSummary,Fin.cons_succ,hans,hsave] using h
      have haa : ∀ j, (idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₁.1,Fin.tail y₁.2)).askAns j =
          (idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₂.1,Fin.tail y₂.2)).askAns j := fun j => by
        have h := congrArg (fun s => s.askAns j.succ) hs
        simpa only [idealSummary,Fin.cons_succ,hans,hsave] using h
      have hpr : ∀ m, (idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₁.1,Fin.tail y₁.2)).payReq m =
          (idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₂.1,Fin.tail y₂.2)).payReq m := fun m => by
        have h := congrArg (fun s => s.payReq m) hs
        simpa only [idealSummary,hans,hsave] using h
      have hpo : ∀ m, (idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₁.1,Fin.tail y₁.2)).payOut m =
          (idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₂.1,Fin.tail y₂.2)).payOut m := fun m => by
        have h := congrArg (fun s => s.payOut m) hs
        simpa only [idealSummary,hans,hsave] using h
      cases h1 : idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₁.1,Fin.tail y₁.2)
      cases h2 : idealSummary R e a w8 (k (response R h0 b (y₁.2 0))) (save R h0 b (y₁.2 0)) (y₂.1,Fin.tail y₂.2)
      rw [h1,h2] at hak haa hpr hpo
      congr 1 <;> funext x
      · exact hak x
      · exact haa x
      · exact hpr x
      · exact hpo x
    have htr := ih (response R h0 b (y₁.2 0)) (save R h0 b (y₁.2 0)) (y₁.1,Fin.tail y₁.2) (y₂.1,Fin.tail y₂.2) pDone hsub
    dsimp only [traceIdeal]
    rw [htr,hans,hsave]
  | pay i k ih =>
    have hout : report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y₁.1 0) =
        report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y₂.1 0) := by
      have h := congrArg (fun s => s.payOut 0) hs
      simpa only [idealSummary,Fin.cons_zero] using h
    let o := report8 e (renderPayment e (a i)) (w8 i).1 (w8 i).2.1 (w8 i).2.2 (y₁.1 0)
    have hsub : idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) =
        idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₂.1,y₂.2) := by
      have hak : ∀ j, (idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2)).askKey j =
          (idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₂.1,y₂.2)).askKey j := fun j => by
        have h := congrArg (fun s => s.askKey j) hs
        simpa only [idealSummary,o,hout] using h
      have haa : ∀ j, (idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2)).askAns j =
          (idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₂.1,y₂.2)).askAns j := fun j => by
        have h := congrArg (fun s => s.askAns j) hs
        simpa only [idealSummary,o,hout] using h
      have hpr : ∀ m, (idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2)).payReq m =
          (idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₂.1,y₂.2)).payReq m := fun m => by
        have h := congrArg (fun s => s.payReq m.succ) hs
        simpa only [idealSummary,Fin.cons_succ,o,hout] using h
      have hpo : ∀ m, (idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2)).payOut m =
          (idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₂.1,y₂.2)).payOut m := fun m => by
        have h := congrArg (fun s => s.payOut m.succ) hs
        simpa only [idealSummary,Fin.cons_succ,o,hout] using h
      cases h1 : idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2)
      cases h2 : idealSummary R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₂.1,y₂.2)
      rw [h1,h2] at hak haa hpr hpo
      congr 1 <;> funext x
      · exact hak x
      · exact haa x
      · exact hpr x
      · exact hpo x
    have htr := ih (serialise o) (publish h0 o) (Fin.tail y₁.1,y₁.2) (Fin.tail y₂.1,y₂.2) (pDone + 1) hsub
    dsimp only [traceIdeal]
    change IdealTrace.mk
      (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).askKey
      (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).askStore
      (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).askPay
      (Fin.cons (some i) (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).payReq)
      (Fin.cons h0 (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).payStore)
      (Fin.cons o (traceIdeal R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y₁.1,y₁.2) (pDone + 1)).payOut) = _
    rw [htr]
    simp only [o,hout]

/-- Single `.ask` step of the coupling: real and ideal oracle answers agree and `RealStoreInv` is preserved. -/
theorem coupled_ask_step (all : complete U)
    {y0 : CoinsFor n0 r0} (hg : GoodIdeal U e family w8 t0 y0)
    {pDone : ℕ} {hR hI : Store}
    (hinv : RealStoreInv U e family w w8 t0 y0 pDone hR hI)
    {j0 : Fin r0} {b : Bytes}
    (hj0_ak : (tr0 y0 0).askKey j0 = some b)
    (hj0_as : (tr0 y0 0).askStore j0 = hI)
    (hj0_ap : (tr0 y0 0).askPay j0 = pDone) :
    response U hR b ((φ0 y0).2 j0) = response U hI b (y0.2 j0) ∧
    RealStoreInv U e family w w8 t0 y0 pDone (save U hR b ((φ0 y0).2 j0)) (save U hI b (y0.2 j0)) := by
    have hresp_eq : response U hR b ((φ0 y0).2 j0) = response U hI b (y0.2 j0) := by
      unfold Deferred.response
      by_cases hbU : b ∈ U
      · rw [if_pos hbU,if_pos hbU]
        cases hhI : hI b with
        | some d =>
          rw [hinv.1 b d hhI,Option.getD_some,Option.getD_some]
        | none =>
          rw [Option.getD_none]
          cases hhR : hR b with
          | none =>
            rw [Option.getD_none]
            apply swapCoins_ask_of_not_swap
            rintro ⟨m,ev,hsw⟩
            obtain ⟨b',idx,ha',_,hlt_p,hreq_m,hdl_m,hlk_m⟩ := hsw
            obtain rfl := Option.some.inj (hj0_ak.symm.trans ha')
            rw [hj0_ap] at hlt_p
            have hps_none : (tr0 y0 0).payStore m b = none := by
              cases hps : (tr0 y0 0).payStore m b with
              | none => rfl
              | some d =>
                have has_d := traceIdeal_payStore_le_askStore U e (statement ∘ family) w8 t0 start y0 0
                  m j0 b d (by rw [hreq_m]; exact nofun) (by rw [hj0_ak]; exact nofun)
                  (by rw [hj0_ap]; omega) hbU hps
                rw [hj0_as,hhI] at has_d; cases has_d
            have hR_some := hinv.2.2 m idx ev b hlt_p hreq_m hdl_m hlk_m hps_none
            rw [hR_some] at hhR; cases hhR
          | some d =>
            rw [Option.getD_some]
            have hex := hinv.2.1 b d hhI hhR
            obtain ⟨m,idx,ev,hlt_p,hreq_m,hcase⟩ := hex
            rcases hcase with ⟨hdl_m,hlk_m,rfl⟩ | ⟨hnd_m,hndisc,hal_m,_,hshape⟩
            · have hsw : IsSwap U e family w w8 t0 y0 j0 m ev :=
                ⟨b,idx,hj0_ak,by rw [hj0_as]; exact hhI,by rw [hj0_ap]; exact hlt_p,hreq_m,hdl_m,hlk_m⟩
              exact swapCoins_word_of_swap U e family w w8 t0 all hg.1 hsw
            · -- Non-deep extra entry hit by external query `j0`: impossible by `GoodIdeal`!
              have hB2 := hg.2.1; have hB3 := hg.2.2.1; have hB4b := hg.2.2.2.2.1; have hB4c := hg.2.2.2.2.2.1
              have hagr_m := swapCoins_deepAgree U e family w w8 t0 (y := y0) m
              have hinj_m : Function.Injective ((φ0 y0).1 m) :=
                fun s₁ s₂ heq => (Prod.mk.inj (swapCoins_inj_all U e family w w8 t0 all hg m m s₁ s₂ heq)).2
              rcases hshape with ho_m | ⟨i,trIdx,qp,rfl,hq,hdeepL,dL,dR,rfl,hd⟩
              · rcases ev with ⟨⟨i,trIdx⟩,v⟩ | ⟨i,kIdx⟩
                · obtain ⟨av,rfl⟩ := vertex.surjective v
                  rcases av with u | qp
                  · have hfr : isFrontierLeaf e (y0.1 m) i trIdx u := by
                      by_contra hnf; exact hnd_m ⟨i,trIdx,u,rfl,hnf⟩
                    have hnop : ¬ isOpenedLeaf e (y0.1 m) i trIdx u := by
                      rintro ⟨hwon_i,q_w,hq_w,ln,hln,hloc⟩
                      exact hndisc i q_w hwon_i hq_w ⟨rfl,ln,hln,0,by simp only [vertex_inl_val,Fin.val_zero,pow_zero,Nat.div_one,hloc]; omega⟩
                    have ho_y : origin2 (y0.1 m) b (treeAt i trIdx (vertex (.inl u))) := by
                      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho_m ⊢
                      exact ⟨ho_m.1,ho_m.2.trans (hagr_m _ (fun ev₀ ⟨i₀,t₀,u₀,heq,_⟩ hs => by
                        subst heq; exact slot_ne_salt (i₀,t₀) (i,trIdx) (vertex (.inl u₀)) u hs)).symm⟩
                    exact False.elim (hB2 ⟨j0,b,m,i,trIdx,u,hj0_ak,hfr,Or.inr hnop,ho_y⟩)
                  · have hndp : ¬ isDisclosedParent e (y0.1 m) i trIdx qp := by
                      rintro ⟨hwon_i,q_w,hq_w,hd_p⟩
                      exact hndisc i q_w hwon_i hq_w hd_p
                    simp only [origin2,Equiv.symm_apply_apply] at ho_m
                    by_cases hdeepL : isDeepLeaf e (y0.1 m) (treeAt i trIdx (Forest.left qp))
                    · have hq : N / 2 - 1 ≤ qp.val := by
                        obtain ⟨_,_,u,heq,_⟩ := hdeepL
                        exact (left_is_leaf_iff qp).mp ⟨u,(Prod.mk.inj (Sum.inl.inj heq)).2⟩
                      by_cases hswL : ∃ jL evL, IsSwap U e family w w8 t0 y0 jL m evL ∧
                          Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
                      · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
                        have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
                        subst hevL
                        obtain ⟨bL,haL,hoL,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapL
                        by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                            Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                        · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                          have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                          subst hevR
                          obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapR
                          exact False.elim (hg.2.2.2.1 ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩)
                        · have hR_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswR
                          exact False.elim (hB4b ⟨m,i,trIdx,qp,jL,j0,bL,b,hq,hdeepL,haL,hj0_ak,ho_m.1,ho_m.2.1,
                            Or.inl ⟨hoL,ho_m.2.2.2.trans hR_eq⟩⟩)
                      · have hL_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswL
                        by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                            Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                        · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                          have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                          subst hevR
                          obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapR
                          exact False.elim (hB4b ⟨m,i,trIdx,qp,jR,j0,bR,b,hq,hdeepL,haR,hj0_ak,ho_m.1,ho_m.2.1,
                            Or.inr ⟨hoR,ho_m.2.2.1.trans hL_eq⟩⟩)
                        · have hR_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswR
                          exact False.elim (hB4c ⟨j0,b,m,i,trIdx,qp,hj0_ak,Or.inr hndp,
                            by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                               exact ⟨ho_m.1,ho_m.2.1,ho_m.2.2.1.trans hL_eq,ho_m.2.2.2.trans hR_eq⟩⟩)
                    · have hdeepR : ¬ isDeepLeaf e (y0.1 m) (treeAt i trIdx (Forest.right qp)) :=
                        fun hR => hdeepL ((left_right_deep_iff e (y0.1 m) i trIdx qp).mpr hR)
                      have hL_eq := (hagr_m (Online.slot (treeAt i trIdx (Forest.left qp))) (fun ev₀ hd₀ hs => hdeepL (Online.distinct hs ▸ hd₀))).symm
                      have hR_eq := (hagr_m (Online.slot (treeAt i trIdx (Forest.right qp))) (fun ev₀ hd₀ hs => hdeepR (Online.distinct hs ▸ hd₀))).symm
                      exact False.elim (hB4c ⟨j0,b,m,i,trIdx,qp,hj0_ak,Or.inr hndp,
                        by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                           exact ⟨ho_m.1,ho_m.2.1,ho_m.2.2.1.trans hL_eq,ho_m.2.2.2.trans hR_eq⟩⟩)
                · have hnw : ¬ wonAttempt e (y0.1 m) i := by
                    intro hwon_i
                    obtain ⟨⟨_,hscan,_,_⟩,_,_,_⟩ := (StrictRank.publishes e node _ _).mp hwon_i.2
                    obtain ⟨q_w,hq_w⟩ := Option.ne_none_iff_exists'.mp hscan
                    exact hndisc i q_w hwon_i hq_w rfl
                  have ho_y : marked2 (y0.1 m) b i kIdx := by
                    obtain ⟨⟨o,p,hp,hext,h66,hdig,hrest⟩,⟨o₂,p₂,hp₂,hext₂,hdig₂⟩⟩ := ho_m
                    have hnd₂ : ¬ isDeepLeaf e (y0.1 m) p₂ := by
                      rcases hp₂ with rfl | ⟨j,rfl⟩
                      · exact root_not_deepLeaf e (y0.1 m) i 0
                      · exact readAt_not_deepLeaf e (y0.1 m) i j
                    obtain ⟨_,hoff⟩ := classes o o₂ b.length hext hext₂
                    have hp_eq : p = p₂ := Online.distinct (hinj_m (hdig.symm.trans ((congrArg (digest b) hoff).trans hdig₂)))
                    subst hp_eq
                    have hslot_eq := (hagr_m (Online.slot p) (fun ev₀ hd₀ hs => hnd₂ (Online.distinct hs ▸ hd₀))).symm
                    exact ⟨⟨o,p,hp,hext,h66,hdig.trans hslot_eq,hrest⟩,⟨o₂,p,hp₂,hext₂,hdig₂.trans hslot_eq⟩⟩
                  exact False.elim (hB3 ⟨j0,b,m,i,kIdx,hj0_ak,hal_m,Or.inr hnw,ho_y⟩)
              · -- Deep branch shape hit by external query `j0`: impossible by `¬ B4a, ¬ B4b, ¬ B4c`!
                have hndp : ¬ isDisclosedParent e (y0.1 m) i trIdx qp := by
                  rintro ⟨hwon_i,q_w,hq_w,hd_p⟩
                  exact hndisc i q_w hwon_i hq_w hd_p
                have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
                have hhd : (branch dL dR).head? = some 0x52 := rfl
                rcases hd with ⟨rfl,rfl | ⟨jR,bR,haR,_,hoR,_⟩⟩ | ⟨rfl,rfl | ⟨jL,bL,haL,_,hoL,_⟩⟩
                · by_cases hswL : ∃ jL evL, IsSwap U e family w w8 t0 y0 jL m evL ∧
                      Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
                  · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
                    have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
                    subst hevL
                    obtain ⟨bL,haL,hoL,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapL
                    by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                        Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                    · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                      have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                      subst hevR
                      obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapR
                      exact False.elim (hg.2.2.2.1 ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩)
                    · have hR_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswR
                      exact False.elim (hB4b ⟨m,i,trIdx,qp,jL,j0,bL,branch _ _,hq,hdeepL,haL,hj0_ak,hlen,hhd,
                        Or.inl ⟨hoL,(Exchange.pieces _ _).2.trans hR_eq⟩⟩)
                  · have hL_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswL
                    by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                        Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                    · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                      have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                      subst hevR
                      obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapR
                      exact False.elim (hB4b ⟨m,i,trIdx,qp,jR,j0,bR,branch _ _,hq,hdeepL,haR,hj0_ak,hlen,hhd,
                        Or.inr ⟨hoR,(Exchange.pieces _ _).1.trans hL_eq⟩⟩)
                    · have hR_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswR
                      exact False.elim (hB4c ⟨j0,branch _ _,m,i,trIdx,qp,hj0_ak,Or.inr hndp,
                        by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                           exact ⟨hlen,hhd,(Exchange.pieces _ _).1.trans hL_eq,(Exchange.pieces _ _).2.trans hR_eq⟩⟩)
                · by_cases hswL : ∃ jL evL, IsSwap U e family w w8 t0 y0 jL m evL ∧
                      Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
                  · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
                    have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
                    subst hevL
                    obtain ⟨bL,haL,hoL,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapL
                    exact False.elim (hg.2.2.2.1 ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩)
                  · have hL_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswL
                    exact False.elim (hB4b ⟨m,i,trIdx,qp,jR,j0,bR,branch _ dR,hq,hdeepL,haR,hj0_ak,hlen,hhd,
                      Or.inr ⟨hoR,(Exchange.pieces _ dR).1.trans hL_eq⟩⟩)
                · by_cases hswL : ∃ jL evL, IsSwap U e family w w8 t0 y0 jL m evL ∧
                      Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
                  · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
                    have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
                    subst hevL
                    obtain ⟨bL,haL,hoL,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapL
                    by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                        Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                    · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                      have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                      subst hevR
                      obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapR
                      exact False.elim (hg.2.2.2.1 ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩)
                    · have hR_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswR
                      exact False.elim (hB4b ⟨m,i,trIdx,qp,jL,j0,bL,branch _ _,hq,hdeepL,haL,hj0_ak,hlen,hhd,
                        Or.inl ⟨hoL,(Exchange.pieces _ _).2.trans hR_eq⟩⟩)
                  · have hL_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswL
                    by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                        Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                    · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                      have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                      subst hevR
                      obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapR
                      exact False.elim (hB4b ⟨m,i,trIdx,qp,jR,j0,bR,branch _ _,hq,hdeepL,haR,hj0_ak,hlen,hhd,
                        Or.inr ⟨hoR,(Exchange.pieces _ _).1.trans hL_eq⟩⟩)
                    · have hR_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswR
                      exact False.elim (hB4c ⟨j0,branch _ _,m,i,trIdx,qp,hj0_ak,Or.inr hndp,
                        by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                           exact ⟨hlen,hhd,(Exchange.pieces _ _).1.trans hL_eq,(Exchange.pieces _ _).2.trans hR_eq⟩⟩)
                · by_cases hswR : ∃ jR evR, IsSwap U e family w w8 t0 y0 jR m evR ∧
                      Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                  · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                    have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                    subst hevR
                    obtain ⟨bR,haR,hoR,_⟩ := isSwap_origin2 U e family w w8 t0 all hg.1 hswapR
                    exact False.elim (hg.2.2.2.1 ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩)
                  · have hR_eq := swapCoins_word_of_not_swap U e family w w8 t0 hswR
                    exact False.elim (hB4b ⟨m,i,trIdx,qp,jL,j0,bL,branch dL _,hq,hdeepL,haL,hj0_ak,hlen,hhd,
                      Or.inl ⟨hoL,(Exchange.pieces dL _).2.trans hR_eq⟩⟩)
      · rw [if_neg hbU,if_neg hbU]
        cases hhI : hI b with
        | some d => rw [hinv.1 b d hhI]
        | none =>
          cases hhR : hR b with
          | none => rfl
          | some d =>
            have hex := hinv.2.1 b d hhI hhR
            obtain ⟨m,idx,ev,_,_,hcase⟩ := hex
            have hcap : capKey b := by
              rcases hcase with ⟨⟨i,trIdx,u,rfl,_⟩,hlk,_⟩ | ⟨_,_,_,_,hshape⟩
              · have hinjm : Function.Injective (y0.1 m) := fun s₁ s₂ heq => by
                  by_contra hns; exact hg.1 ⟨m,m,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
                exact (leafKeyOf_origin2 U e (request (w idx)) (y0.1 m) hinjm all i trIdx u hlk).2
              · rcases hshape with ho | ⟨_,_,_,_,_,_,dL,dR,rfl,_⟩
                · rcases ev with ⟨⟨i,t⟩,v⟩ | ⟨i,rIdx⟩
                  · obtain ⟨a,rfl⟩ := vertex.surjective v
                    rcases a with u | qp
                    · simp only [origin2,Equiv.symm_apply_apply] at ho; unfold capKey; omega
                    · simp only [origin2,Equiv.symm_apply_apply] at ho; unfold capKey; omega
                  · obtain ⟨o,_,_,hext,_⟩ := ho.1
                    exact (markSize o b.length hext).2.2.1
                · unfold capKey; simp [branch,octets]
            exact False.elim (hbU (all b hcap))
    -- Preserve `RealStoreInv` across `save`!
    have hinv' : RealStoreInv U e family w w8 t0 y0 pDone
        (save U hR b ((φ0 y0).2 j0)) (save U hI b (y0.2 j0)) := by
      refine ⟨?_,?_,?_⟩
      · intro key d hs
        by_cases hkb : key = b
        · subst key; simp only [save,Function.update_self] at hs ⊢; rw [hresp_eq]; exact hs
        · simp only [save,Function.update_of_ne hkb] at hs ⊢; exact hinv.1 key d hs
      · intro key d hn hs
        by_cases hkb : key = b
        · subst key; simp only [save,Function.update_self] at hn; cases hn
        · simp only [save,Function.update_of_ne hkb] at hn hs; exact hinv.2.1 key d hn hs
      · intro m idx ev key hlt hreq hdl hlk hps
        have hprev := hinv.2.2 m idx ev key hlt hreq hdl hlk hps
        by_cases hkb : key = b
        · subst key
          have hmem : b ∈ U := by
            obtain ⟨i,trIdx,u,rfl,_⟩ := hdl
            have hinjm : Function.Injective (y0.1 m) := fun s₁ s₂ heq => by
              by_contra hns; exact hg.1 ⟨m,m,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
            exact all b (leafKeyOf_origin2 U e (request (w idx)) (y0.1 m) hinjm all i trIdx u hlk).2
          exact save_mono U hR b ((φ0 y0).2 j0) b _ hmem hprev
        · rw [save,Function.update_of_ne hkb]; exact hprev
    exact ⟨hresp_eq,hinv'⟩

/-- Store-invariant preservation for a single `.pay` step, parametrized by an opaque `zRun : Log × Store`
so the kernel never unfolds `replaySlots`. -/
theorem coupled_pay_inv (all : complete U)
    (hreal : RealWitnesses e family w actOf) (hw8 : w8 = witness8Of e family w actOf)
    {y0 : CoinsFor n0 r0} (hg : GoodIdeal U e family w8 t0 y0)
    (hout_all : ∀ m' : Fin n0, ∀ idx', (tr0 y0 0).payReq m' = some idx' →
      (tr0 y0 0).payOut m' = report8 e (renderPayment e (statement (family idx')))
        (w8 idx').1 (w8 idx').2.1 (w8 idx').2.2 (y0.1 m'))
    {m0 : Fin n0} {idx : I} {hR hI : Store}
    (hinv : RealStoreInv U e family w w8 t0 y0 m0.val hR hI)
    (hm0_pr : (tr0 y0 0).payReq m0 = some idx)
    (hm0_ps : (tr0 y0 0).payStore m0 = hI)
    (hdc : deepClear e ((φ0 y0).1 m0) hR)
    (hinj_phi : Function.Injective ((φ0 y0).1 m0))
    (hinjy : Function.Injective (y0.1 m0))
    (hagr_m : deepAgree e (y0.1 m0) ((φ0 y0).1 m0))
    {oI : Outcome}
    (hout_eq : (runPayment U e (request (w idx)) hR ((φ0 y0).1 m0)).1 = oI)
    (zRun : Log × Store)
    (hrep : nonDeepLabels e (coinsAt e ((φ0 y0).1 m0)) ((φ0 y0).1 m0) zRun.1 (8 * widthAttempt) ∧
      activeLogged e (coinsAt e ((φ0 y0).1 m0)) zRun.1 (8 * widthAttempt) ∧
      deepKeyOK e ((φ0 y0).1 m0) hR zRun.1 (8 * widthAttempt) ∧
      storeMatch hR zRun.2 zRun.1 (8 * widthAttempt) ∧
      replayRecord e (request (w idx)) (coinsAt e ((φ0 y0).1 m0)) ((φ0 y0).1 m0) hR zRun.1 (8 * widthAttempt))
    (hlk_all : ∀ i trIdx u, leafKeyOf U e (request (w idx)) (y0.1 m0) (treeAt i trIdx (vertex (.inl u))) =
      (zRun.1 (treeAt i trIdx (vertex (.inl u)))).map Prod.fst)
    (hrun_eq : runPayment U e (request (w idx)) hR ((φ0 y0).1 m0) = (finish e (coinsAt e ((φ0 y0).1 m0)) zRun.1,zRun.2)) :
    RealStoreInv U e family w w8 t0 y0 (m0.val + 1) zRun.2 (publish hI oI) := by
      refine ⟨?_,?_,?_⟩
      · intro key d hp_eq
        rcases publish_mem hI oI key d hp_eq with hhI | ⟨hhI,ev,hrel⟩
        · exact hrep.2.2.2.1.1 key d (hinv.1 key d hhI)
        · rw [← hout_eq,hrun_eq] at hrel
          have hl_ev : zRun.1 ev = some (key,d) := by
            dsimp only at hrel; unfold finish at hrel
            split_ifs at hrel with hwin
            · unfold conclude at hrel
              cases hq : chooseSet (challenges (replies zRun.1 hwin.choose)).1.2 with
              | none => rw [hq] at hrel; cases hrel
              | some q =>
                rw [hq] at hrel; change release zRun.1 hwin.choose q ev = some (key,d) at hrel
                unfold release at hrel
                by_cases hd : disclose hwin.choose q ev
                · rw [if_pos hd] at hrel; exact hrel
                · rw [if_neg hd] at hrel; cases hrel
            · cases hrel
            · cases hrel
            · cases hrel
          cases hhR : hR key with
          | some d' =>
            have hrel_run : released (runPayment U e (request (w idx)) hR ((φ0 y0).1 m0)).1 ev = some (key,d) := by
              rw [hrun_eq]; exact hrel
            obtain ⟨ho_ev,hnd_ev,_⟩ := released_origin2_or_branch hinj_phi all hdc hrel_run
            have hact_ev : attemptLive e ((φ0 y0).1 m0) (attemptOf ev) := by
              have hrec_ev := hrep.2.2.2.2.2 ev (order ev).isLt
              rw [hl_ev] at hrec_ev; dsimp only at hrec_ev
              cases hu : next e (request (w idx)) (coinsAt e ((φ0 y0).1 m0))
                  (fun j' => if time j' < time ev then zRun.1 j' else none) ev with
              | none => rw [hu] at hrec_ev; cases hrec_ev
              | some b =>
                have hlive := next_some_live e (request (w idx)) (coinsAt e ((φ0 y0).1 m0)) _ ev hu
                have hold_pre : nonDeepLabels e (coinsAt e ((φ0 y0).1 m0)) ((φ0 y0).1 m0)
                    (fun j' => if time j' < time ev then zRun.1 j' else none) (time ev) := by
                  intro j' hlt' ha' hnd'
                  have ha_full : active e (coinsAt e ((φ0 y0).1 m0)) zRun.1 j' :=
                    stable e (coinsAt e ((φ0 y0).1 m0)) zRun.1 (fun j' => if time j' < time ev then zRun.1 j' else none)
                      j' (fun z hz => (if_pos (hz.trans hlt')).symm) ha'
                  have h1 := hrep.1 j' (hlt'.trans (order ev).isLt) ha_full hnd'
                  simpa [answer,if_pos hlt'] using h1
                exact live_imp_attemptLive e ((φ0 y0).1 m0) _ ev hold_pre (attemptOf ev) le_rfl hlive
            have hnone := hdc.1 ev key hact_ev hnd_ev ho_ev
            rw [hnone] at hhR; cases hhR
          | none =>
            exact (hrep.2.2.2.1.2 key hhR d).mpr ⟨ev,(order ev).isLt,hl_ev⟩
      · intro key d hpub_none hz2
        have hhI : hI key = none := by
          cases h : hI key with
          | none => rfl
          | some d' => rw [publish_mono hI oI key d' h] at hpub_none; cases hpub_none
        cases hhR : hR key with
        | some d' =>
          have hd_eq : d' = d := Option.some.inj ((hrep.2.2.2.1.1 key d' hhR).symm.trans hz2)
          subst hd_eq
          obtain ⟨m,idx',ev,hlt,hreq,hcase⟩ := hinv.2.1 key d' hhI hhR
          exact ⟨m,idx',ev,by omega,hreq,hcase⟩
        | none =>
          obtain ⟨ev,hlt_ev,hl_ev⟩ := (hrep.2.2.2.1.2 key hhR d).mp hz2
          have hndisc_o : released oI ev ≠ some (key,d) := by
            intro hrel
            have hpub : publish hI oI key ≠ none := by
              unfold publish
              rw [show (hI key).isSome = false by simp [hhI],if_neg Bool.false_ne_true,
                dif_pos ⟨d,ev,hrel⟩]
              exact nofun
            exact hpub hpub_none
          have hndisc : ∀ i_w q_w, wonAttempt e (y0.1 m0) i_w →
              chooseSet ((byQuery (y0.1 m0)).1 i_w).2.2.1.2 = some q_w → ¬ disclose i_w q_w ev := by
            intro i_w q_w hwon_w hq_w hdisc
            apply hndisc_o
            rw [← hout_eq,hrun_eq]
            dsimp only; unfold finish
            have hwon_phi := (deepAgree_wonAttempt hagr_m i_w).mp hwon_w
            have hi_spec := (verdict_some_iff e ((φ0 y0).1 m0) zRun.1 hrep.1 i_w).mpr hwon_phi
            have hex : ∃ i, live e (coinsAt e ((φ0 y0).1 m0)) zRun.1 i ∧
                verdict e zRun.1 i = Sum.inr (some (challenges (replies zRun.1 i))) := ⟨i_w,hi_spec⟩
            rw [dif_pos hex]
            have hch_eq : hex.choose = i_w := by
              have hwon_c := (verdict_some_iff e ((φ0 y0).1 m0) zRun.1 hrep.1 hex.choose).mp hex.choose_spec
              exact wonAttempt_unique e ((φ0 y0).1 m0) hwon_c hwon_phi
            rw [hch_eq]
            unfold conclude
            have hcirc : circles e (challenges (replies zRun.1 i_w)).1.1 ≠ none :=
              ((StrictRank.publishes e node _ _).mp hi_spec.2).1.1
            have hal := alignedWhenLive_nonDeep e ((φ0 y0).1 m0) (coinsAt e ((φ0 y0).1 m0)) zRun.1 hrep.1 i_w hi_spec.1
            have hscan : chooseSet (challenges (replies zRun.1 i_w)).1.2 = some q_w := by
              have hch : challenges (fun k => (φ0 y0).1 m0 (hashAt (i_w,k))) = ((byQuery ((φ0 y0).1 m0)).1 i_w).2.2 := rfl
              rw [(fields e (replies zRun.1 i_w) _ hal hcirc).2,hch,← deepAgree_byQuery_fst hagr_m,hq_w]
            rw [hscan]
            change release zRun.1 i_w q_w ev = some (key,d)
            rw [release,if_pos hdisc,hl_ev]
          have hal_ev : attemptLive e (y0.1 m0) (attemptOf ev) := by
            have hrec_ev := hrep.2.2.2.2.2 ev hlt_ev
            rw [hl_ev] at hrec_ev; dsimp only at hrec_ev
            cases hu : next e (request (w idx)) (coinsAt e ((φ0 y0).1 m0))
                (fun j' => if time j' < time ev then zRun.1 j' else none) ev with
            | none => rw [hu] at hrec_ev; cases hrec_ev
            | some b =>
              have hlive := next_some_live e (request (w idx)) (coinsAt e ((φ0 y0).1 m0)) _ ev hu
              have hold_pre : nonDeepLabels e (coinsAt e ((φ0 y0).1 m0)) ((φ0 y0).1 m0)
                  (fun j' => if time j' < time ev then zRun.1 j' else none) (time ev) := by
                intro j' hlt' ha' hnd'
                have ha_full : active e (coinsAt e ((φ0 y0).1 m0)) zRun.1 j' :=
                  stable e (coinsAt e ((φ0 y0).1 m0)) zRun.1 (fun j' => if time j' < time ev then zRun.1 j' else none)
                    j' (fun z hz => (if_pos (hz.trans hlt')).symm) ha'
                simpa [answer,if_pos hlt'] using hrep.1 j' (hlt'.trans hlt_ev) ha_full hnd'
              exact (deepAgree_attemptLive hagr_m _).mpr
                (live_imp_attemptLive e ((φ0 y0).1 m0) _ ev hold_pre (attemptOf ev) le_rfl hlive)
          refine ⟨m0,idx,ev,Nat.lt_succ_self m0.val,hm0_pr,?_⟩
          by_cases hdl_y : isDeepLeaf e (y0.1 m0) ev
          · left
            have hdl_phi := (deepAgree_isDeepLeaf hagr_m ev).mp hdl_y
            obtain ⟨i,trIdx,u,rfl,hnd⟩ := hdl_y
            have hlk : leafKeyOf U e (request (w idx)) (y0.1 m0) (treeAt i trIdx (vertex (.inl u))) = some key := by
              rw [hlk_all i trIdx u,hl_ev]; rfl
            rcases hrep.2.2.1 _ key d hlt_ev hl_ev with ⟨_,_,hdv⟩ | ⟨hb,_⟩
            · have hd_eq : d = (φ0 y0).1 m0 (Online.slot (treeAt i trIdx (vertex (.inl u)))) := by
                have := hdv hdl_phi; rw [hhR,Option.getD_none] at this; exact this
              exact ⟨⟨i,trIdx,u,rfl,hnd⟩,hlk,hd_eq⟩
            · obtain ⟨i',t',q',heq,_⟩ := hb
              cases (vertex.injective (Prod.mk.inj (Sum.inl.inj heq)).2)
          · right
            have hnd_phi := (deepAgree_isDeepLeaf hagr_m ev).not.mp hdl_y
            rcases hrep.2.2.1 ev key d hlt_ev hl_ev with ⟨ho,hndv,_⟩ | ⟨hb,hv⟩
            · exact ⟨hdl_y,hndisc,hal_ev,hndv hnd_phi,Or.inl ho⟩
            · obtain ⟨i,trIdx,qp,rfl,hq,hdeepL_phi,dL,dR,rfl,hd⟩ := hb
              have hdeepL_y := (deepAgree_isDeepLeaf hagr_m _).mpr hdeepL_phi
              have hdeepR_y := (left_right_deep_iff e (y0.1 m0) i trIdx qp).mp hdeepL_y
              have hdeepR_phi := (left_right_deep_iff e ((φ0 y0).1 m0) i trIdx qp).mp hdeepL_phi
              have hmem_m0 := (traceIdeal_store_mem U e (statement ∘ family) w8 t0 start y0 0).2 m0 (by rw [hm0_pr]; exact nofun)
              have hpre_src : ∀ (v : Vertex) (k' : Bytes) (d' : Digest),
                  isDeepLeaf e (y0.1 m0) (treeAt i trIdx v) →
                  origin2 ((φ0 y0).1 m0) k' (treeAt i trIdx v) → hR k' = some d' →
                  ∃ j' : Fin r0, (tr0 y0 0).askKey j' = some k' ∧ (tr0 y0 0).askStore j' k' = none ∧
                    origin2 (y0.1 m0) k' (treeAt i trIdx v) ∧ d' = y0.2 j' := by
                intro v k' d' ⟨i₀,t₀,u₀,heq,hnd0⟩ ho' hhR'
                have h1 := Prod.mk.inj (Sum.inl.inj heq)
                rcases Prod.mk.inj h1.1 with ⟨rfl,rfl⟩
                rw [h1.2] at ho' ⊢
                have hcap' : capKey k' := by simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho'; unfold capKey; omega
                have ho_y' : origin2 (y0.1 m0) k' (treeAt i trIdx (vertex (.inl u₀))) := by
                  simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho' ⊢
                  exact ⟨ho'.1,ho'.2.trans (hagr_m _ (fun ev₀ ⟨i₁,t₁,u₁,heq1,_⟩ hs => by
                    subst heq1; exact slot_ne_salt (i₁,t₁) (i,trIdx) (vertex (.inl u₁)) u₀ hs)).symm⟩
                cases hhI' : (tr0 y0 0).payStore m0 k' with
                | none =>
                  rw [hm0_ps] at hhI'
                  exact False.elim (extra_no_origin2_later U e family w w8 t0 all hg (hinv.2.1 k' d' hhI' hhR') le_rfl ho')
                | some d'' =>
                  have hd_eq : d'' = d' := Option.some.inj ((hinv.1 k' d'' (hm0_ps ▸ hhI')).symm.trans hhR')
                  subst hd_eq
                  rcases hmem_m0 k' (all k' hcap') d'' hhI' with hst | ⟨j',_,ha',hs',hd'⟩ | ⟨m',hlt',hreq',ev',hrel'⟩
                  · cases hst
                  · exact ⟨j',ha',hs',ho_y',hd'.symm⟩
                  · obtain ⟨idx',hidx'⟩ := Option.ne_none_iff_exists'.mp hreq'
                    exact False.elim (released_no_origin2_later U e family w w8 actOf t0 all hreal hw8 hg hlt'
                      hidx' (hout_all m' idx' hidx') hrel' ho')
              refine ⟨hdl_y,hndisc,hal_ev,hv,Or.inr ⟨i,trIdx,qp,rfl,hq,hdeepL_y,dL,dR,rfl,?_⟩⟩
              rcases hd with ⟨hL,hR | ⟨kR,hoR,hhR_R,_⟩⟩ | ⟨hR,hL | ⟨kL,hoL,hhR_L,_⟩⟩
              · exact Or.inl ⟨hL,Or.inl hR⟩
              · obtain ⟨jR,haR,hsR,hoR_y,hdR⟩ := hpre_src (Forest.right qp) kR dR hdeepR_y hoR hhR_R
                exact Or.inl ⟨hL,Or.inr ⟨jR,kR,haR,hsR,hoR_y,hdR⟩⟩
              · exact Or.inr ⟨hR,Or.inl hL⟩
              · obtain ⟨jL,haL,hsL,hoL_y,hdL⟩ := hpre_src (Forest.left qp) kL dL hdeepL_y hoL hhR_L
                exact Or.inr ⟨hR,Or.inr ⟨jL,kL,haL,hsL,hoL_y,hdL⟩⟩
      · intro m idx' ev key hlt hreq hdl hlk hps
        by_cases hlt_old : m.val < m0.val
        · exact hrep.2.2.2.1.1 key _ (hinv.2.2 m idx' ev key hlt_old hreq hdl hlk hps)
        · have hm_eq : m = m0 := Fin.ext (show m.val = m0.val by omega)
          subst hm_eq
          obtain rfl := Option.some.inj (hm0_pr.symm.trans hreq)
          obtain ⟨i,trIdx,u,rfl,hnd⟩ := hdl
          rw [hlk_all i trIdx u] at hlk
          cases hl_ev : zRun.1 (treeAt i trIdx (vertex (.inl u))) with
          | none => rw [hl_ev] at hlk; cases hlk
          | some kv =>
            rcases kv with ⟨k1,k2⟩
            rw [hl_ev,Option.map_some] at hlk
            obtain rfl := Option.some.inj hlk
            have hdl_phi := (deepAgree_isDeepLeaf hagr_m _).mp ⟨i,trIdx,u,rfl,hnd⟩
            have hhI_k : hI k1 = none := by rw [← hm0_ps]; exact hps
            have hhR_k : hR k1 = none := by
              cases h : hR k1 with
              | none => rfl
              | some d' =>
                have ho_k := (leafKeyOf_origin2 U e (request (w idx)) (y0.1 m) hinjy all i trIdx u (by
                  rw [hlk_all i trIdx u,hl_ev]; rfl)).1
                have ho_phi : origin2 ((φ0 y0).1 m) k1 (treeAt i trIdx (vertex (.inl u))) := by
                  simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho_k ⊢
                  exact ⟨ho_k.1,ho_k.2.trans (hagr_m _ (fun ev₀ ⟨i₀,t₀,u₀,heq0,_⟩ hs => by
                    subst heq0; exact slot_ne_salt (i₀,t₀) (i,trIdx) (vertex (.inl u₀)) u hs))⟩
                exact False.elim (extra_no_origin2_later U e family w w8 t0 all hg (hinv.2.1 k1 d' hhI_k h) le_rfl ho_phi)
            rcases hrep.2.2.1 _ k1 k2 (order _).isLt hl_ev with ⟨_,_,hdv⟩ | ⟨hb,_⟩
            · have hkv2 : k2 = (φ0 y0).1 m (Online.slot (treeAt i trIdx (vertex (.inl u)))) := by
                have := hdv hdl_phi; rw [hhR_k,Option.getD_none] at this; exact this
              rw [hkv2] at hl_ev
              exact (hrep.2.2.2.1.2 k1 hhR_k _).mpr ⟨_,(order _).isLt,hl_ev⟩
            · obtain ⟨i',t',q',heq,_⟩ := hb
              cases (vertex.injective (Prod.mk.inj (Sum.inl.inj heq)).2)

theorem wholeAt_eq (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (w : Coins)
    (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (y : Words m) :
    wholeAt R e c w m p l h y =
      (finish e w (replaySlots R e c w m p l h y).1, (replaySlots R e c w m p l h y).2) := rfl

theorem runPayment_eq_replay (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (h : Store) (x : AllWords) :
    runPayment R e c h x =
      (finish e (coinsAt e x)
        (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h (x ∘ reserve)).1,
       (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h (x ∘ reserve)).2) :=
  wholeAt_eq R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h (x ∘ reserve)

theorem coupled_pay_out (all : complete U)
    (hreal : RealWitnesses e family w actOf) (hw8 : w8 = witness8Of e family w actOf)
    {y0 : CoinsFor n0 r0} (hg : GoodIdeal U e family w8 t0 y0)
    {m0 : Fin n0} {idx : I} {hR : Store}
    (hdc : deepClear e ((φ0 y0).1 m0) hR) :
    (runPayment U e (request (w idx)) hR ((φ0 y0).1 m0)).1 =
      report8 e (renderPayment e (statement (family idx))) (w8 idx).1 (w8 idx).2.1 (w8 idx).2.2 (y0.1 m0) := by
  have hinj_phi : Function.Injective ((φ0 y0).1 m0) :=
    fun s₁ s₂ heq => (Prod.mk.inj (swapCoins_inj_all U e family w w8 t0 all hg m0 m0 s₁ s₂ heq)).2
  have hagr_m := swapCoins_deepAgree U e family w w8 t0 (y := y0) m0
  have hreq_eq : request (w idx) = ⟨(statement (family idx)).bytes,(w idx).2.2.2⟩ := rfl
  rw [hreq_eq]
  exact ((realArith_matches_report8 U e (statement (family idx)) (w idx).1 (toCoeffTrace (w idx).2.1)
    (actOf idx) (w idx).2.2.2 (hreal idx).1 (hreal idx).2 hR ((φ0 y0).1 m0) hinj_phi all hdc).trans
    (report8_deepAgree e (statement (family idx)) (w idx).1 (toCoeffTrace (w idx).2.1) (actOf idx) (deepAgree_symm hagr_m))).trans
    (report8_eq_of_w8_eq (congrFun hw8 idx).symm (y0.1 m0))

theorem leafKeyOf_eq_replay (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (x : AllWords) (ev : Event) :
    leafKeyOf R e c x ev =
      ((replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) start (x ∘ reserve)).1 ev).map Prod.fst :=
  rfl

theorem wholeAt_snd (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (w : Coins)
    (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (y : Words m) :
    (wholeAt R e c w m p l h y).2 = (replaySlots R e c w m p l h y).2 := rfl

theorem runPayment_snd_eq_replay (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (h : Store) (x : AllWords) :
    (runPayment R e c h x).2 =
      (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h (x ∘ reserve)).2 :=
  wholeAt_snd R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h (x ∘ reserve)

theorem replayDeep_unlet (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (h0 : Store) (x : AllWords)
    (inj : Function.Injective x) (all : complete R) (dc : deepClear e x h0) :
    nonDeepLabels e (coinsAt e x) x
      (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 (8 * widthAttempt) ∧
    activeLogged e (coinsAt e x)
      (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 (8 * widthAttempt) ∧
    deepKeyOK e x h0
      (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 (8 * widthAttempt) ∧
    storeMatch h0
      (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).2
      (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 (8 * widthAttempt) ∧
    replayRecord e c (coinsAt e x) x h0
      (replaySlots R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 (8 * widthAttempt) :=
  replayDeep R e c h0 x inj all dc

theorem leafKeyOf_eq_replay_store (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request)
    (h₂ : Store) (x₁ x₂ : AllWords) (hagr : deepAgree e x₁ x₂)
    (inj₁ : Function.Injective x₁) (inj₂ : Function.Injective x₂)
    (all : complete R) (dc₂ : deepClear e x₂ h₂) :
    ∀ i trIdx u, leafKeyOf R e c x₁ (treeAt i trIdx (vertex (.inl u))) =
      ((replaySlots R e c (coinsAt e x₂) (8 * widthAttempt) order.symm (fun _ => none) h₂ (x₂ ∘ reserve)).1
        (treeAt i trIdx (vertex (.inl u)))).map Prod.fst :=
  fun i trIdx u => (leafKeyOf_eq_replay R e c x₁ _).trans
    ((replay_leafKey_eq R e c start h₂ x₁ x₂ hagr inj₁ inj₂ all (deepClear_start e x₁) dc₂).2 i trIdx u)

/-- Single `.pay` step of the coupling: real and ideal outcomes match and `RealStoreInv` is preserved. -/
theorem coupled_pay_step (all : complete U)
    (hreal : RealWitnesses e family w actOf) (hw8 : w8 = witness8Of e family w actOf)
    {y0 : CoinsFor n0 r0} (hg : GoodIdeal U e family w8 t0 y0)
    (hout_all : ∀ m' : Fin n0, ∀ idx', (tr0 y0 0).payReq m' = some idx' →
      (tr0 y0 0).payOut m' = report8 e (renderPayment e (statement (family idx')))
        (w8 idx').1 (w8 idx').2.1 (w8 idx').2.2 (y0.1 m'))
    {m0 : Fin n0} {idx : I} {hR hI : Store}
    (hinv : RealStoreInv U e family w w8 t0 y0 m0.val hR hI)
    (hm0_pr : (tr0 y0 0).payReq m0 = some idx)
    (hm0_ps : (tr0 y0 0).payStore m0 = hI) :
    let oI := report8 e (renderPayment e (statement (family idx))) (w8 idx).1 (w8 idx).2.1 (w8 idx).2.2 (y0.1 m0)
    (runPayment U e (request (w idx)) hR ((φ0 y0).1 m0)).1 = oI ∧
    RealStoreInv U e family w w8 t0 y0 (m0.val + 1)
      (runPayment U e (request (w idx)) hR ((φ0 y0).1 m0)).2 (publish hI oI) := by
  intro oI
  have hinv_m : RealStoreInv U e family w w8 t0 y0 m0.val hR ((tr0 y0 0).payStore m0) := by
    rw [hm0_ps]; exact hinv
  have hdc : deepClear e ((φ0 y0).1 m0) hR :=
    realStoreInv_deepClear U e family w w8 actOf t0 all hreal hw8 hg hinv_m
      (by rw [hm0_pr]; exact nofun) hout_all
  have hinj_phi : Function.Injective ((φ0 y0).1 m0) :=
    fun s₁ s₂ heq => (Prod.mk.inj (swapCoins_inj_all U e family w w8 t0 all hg m0 m0 s₁ s₂ heq)).2
  have hagr_m := swapCoins_deepAgree U e family w w8 t0 (y := y0) m0
  have hout_eq : (runPayment U e (request (w idx)) hR ((φ0 y0).1 m0)).1 = oI :=
    coupled_pay_out U e family w w8 actOf t0 all hreal hw8 hg hdc
  refine ⟨hout_eq,?_⟩
  have hinjy : Function.Injective (y0.1 m0) := fun s₁ s₂ heq => by
    by_contra hns; exact hg.1 ⟨m0,m0,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
  rw [runPayment_snd_eq_replay U e (request (w idx)) hR ((φ0 y0).1 m0)]
  exact coupled_pay_inv U e family w w8 actOf t0 all hreal hw8 hg hout_all hinv hm0_pr hm0_ps
    hdc hinj_phi hinjy hagr_m hout_eq
    (replaySlots U e (request (w idx)) (coinsAt e ((φ0 y0).1 m0)) (8 * widthAttempt)
      order.symm (fun _ => none) hR ((φ0 y0).1 m0 ∘ reserve))
    (replayDeep_unlet U e (request (w idx)) hR ((φ0 y0).1 m0) hinj_phi all hdc)
    (leafKeyOf_eq_replay_store U e (request (w idx)) hR (y0.1 m0) ((φ0 y0).1 m0) hagr_m hinjy hinj_phi all hdc)
    (runPayment_eq_replay U e (request (w idx)) hR ((φ0 y0).1 m0))

attribute [local irreducible] report8 runPayment

/-- Main step-by-step coupling on any suffix `t'` of `t0`: proves exact real/ideal view equality
AND exact summary equality (`realSummary = idealSummary`)! -/
theorem coupled_exec (all : complete U)
    (hreal : RealWitnesses e family w actOf) (hw8 : w8 = witness8Of e family w actOf)
    {y0 : CoinsFor n0 r0} (hg : GoodIdeal U e family w8 t0 y0)
    (hout_all : ∀ m' : Fin n0, ∀ idx', (tr0 y0 0).payReq m' = some idx' →
      (tr0 y0 0).payOut m' = report8 e (renderPayment e (statement (family idx')))
        (w8 idx').1 (w8 idx').2.1 (w8 idx').2.2 (y0.1 m')) :
    ∀ {n' r' : ℕ} (t' : Client I V n' r') (pDone aDone : ℕ)
      (_ : pDone + n' = n0) (_ : aDone + r' = r0)
      (hR hI : Store),
      RealStoreInv U e family w w8 t0 y0 pDone hR hI →
      ∀ (y_sub phi_sub : CoinsFor n' r'),
      (∀ m' : Fin n', y_sub.1 m' = y0.1 ⟨pDone + m'.val,by omega⟩) →
      (∀ j' : Fin r', y_sub.2 j' = y0.2 ⟨aDone + j'.val,by omega⟩) →
      (∀ m' : Fin n', phi_sub.1 m' = (φ0 y0).1 ⟨pDone + m'.val,by omega⟩) →
      (∀ j' : Fin r', phi_sub.2 j' = (φ0 y0).2 ⟨aDone + j'.val,by omega⟩) →
      (∀ j' : Fin r', (traceIdeal U e (statement ∘ family) w8 t' hI y_sub pDone).askKey j' =
        (tr0 y0 0).askKey ⟨aDone + j'.val,by omega⟩) →
      (∀ j' : Fin r', (traceIdeal U e (statement ∘ family) w8 t' hI y_sub pDone).askStore j' =
        (tr0 y0 0).askStore ⟨aDone + j'.val,by omega⟩) →
      (∀ j' : Fin r', (traceIdeal U e (statement ∘ family) w8 t' hI y_sub pDone).askPay j' =
        (tr0 y0 0).askPay ⟨aDone + j'.val,by omega⟩) →
      (∀ m' : Fin n', (traceIdeal U e (statement ∘ family) w8 t' hI y_sub pDone).payReq m' =
        (tr0 y0 0).payReq ⟨pDone + m'.val,by omega⟩) →
      (∀ m' : Fin n', (traceIdeal U e (statement ∘ family) w8 t' hI y_sub pDone).payStore m' =
        (tr0 y0 0).payStore ⟨pDone + m'.val,by omega⟩) →
      (∀ m' : Fin n', (traceIdeal U e (statement ∘ family) w8 t' hI y_sub pDone).payOut m' =
        (tr0 y0 0).payOut ⟨pDone + m'.val,by omega⟩) →
      view8 U e (statement ∘ family) w w8 false t' hR phi_sub =
      view8 U e (statement ∘ family) w w8 true t' hI y_sub ∧
      realSummary U e (statement ∘ family) w t' hR phi_sub =
      idealSummary U e (statement ∘ family) w8 t' hI y_sub := by
  intro n' r' t'
  induction t' with
  | done v => intros; exact ⟨rfl,rfl⟩
  | @ask n' r' b k ih =>
    intro pDone aDone hp ha hR hI hinv y_sub phi_sub hy1 hy2 hp1 hp2 htr_ak htr_as htr_ap htr_pr htr_ps htr_po
    let j0 : Fin r0 := ⟨aDone,by omega⟩
    have hj0_ak : (tr0 y0 0).askKey j0 = some b := (htr_ak 0).symm
    have hj0_as : (tr0 y0 0).askStore j0 = hI := (htr_as 0).symm
    have hj0_ap : (tr0 y0 0).askPay j0 = pDone := (htr_ap 0).symm
    have hy0_2 : y_sub.2 0 = y0.2 j0 := hy2 0
    have hp0_2 : phi_sub.2 0 = (φ0 y0).2 j0 := hp2 0
    obtain ⟨hresp_eq,hinv'⟩ := coupled_ask_step U e family w w8 t0 all hg hinv hj0_ak hj0_as hj0_ap
    rw [← hy0_2,← hp0_2] at hresp_eq hinv'
    have hrec := ih (response U hI b (y_sub.2 0)) pDone (aDone + 1) hp (by omega)
      (save U hR b (phi_sub.2 0)) (save U hI b (y_sub.2 0)) hinv'
      (y_sub.1,Fin.tail y_sub.2) (phi_sub.1,Fin.tail phi_sub.2)
      hy1 (fun j' => (hy2 j'.succ).trans (congrArg y0.2 (Fin.ext (by simp; omega))))
      hp1 (fun j' => (hp2 j'.succ).trans (congrArg (φ0 y0).2 (Fin.ext (by simp; omega))))
      (fun j' => (htr_ak j'.succ).trans (congrArg (tr0 y0 0).askKey (Fin.ext (by simp; omega))))
      (fun j' => (htr_as j'.succ).trans (congrArg (tr0 y0 0).askStore (Fin.ext (by simp; omega))))
      (fun j' => (htr_ap j'.succ).trans (congrArg (tr0 y0 0).askPay (Fin.ext (by simp; omega))))
      (fun m' => htr_pr m') (fun m' => htr_ps m') (fun m' => htr_po m')
    refine ⟨?_,?_⟩
    · simp only [view8,hresp_eq,hrec.1]
    · simp only [realSummary,idealSummary,hresp_eq,hrec.2]
  | @pay n' r' idx k ih =>
    intro pDone aDone hp ha hR hI hinv y_sub phi_sub hy1 hy2 hp1 hp2 htr_ak htr_as htr_ap htr_pr htr_ps htr_po
    let m0 : Fin n0 := ⟨pDone,by omega⟩
    have hm0_pr : (tr0 y0 0).payReq m0 = some idx := (htr_pr 0).symm
    have hm0_ps : (tr0 y0 0).payStore m0 = hI := (htr_ps 0).symm
    have hy0_1 : y_sub.1 0 = y0.1 m0 := hy1 0
    have hp0_1 : phi_sub.1 0 = (φ0 y0).1 m0 := hp1 0
    obtain ⟨hout_eq,hinv'⟩ := coupled_pay_step U e family w w8 actOf t0 all hreal hw8 hg hout_all hinv hm0_pr hm0_ps
    set oI := report8 e (renderPayment e (statement (family idx))) (w8 idx).1 (w8 idx).2.1 (w8 idx).2.2 (y0.1 m0) with hoI_def
    have htr_pay : ∀ (j' : Fin r'),
        (traceIdeal U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).askKey j' =
          (traceIdeal U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).askKey j' := fun j' => by
      simp only [traceIdeal,Function.comp_apply,hy0_1,← hoI_def]
    have htr_as' : ∀ (j' : Fin r'),
        (traceIdeal U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).askStore j' =
          (traceIdeal U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).askStore j' := fun j' => by
      simp only [traceIdeal,Function.comp_apply,hy0_1,← hoI_def]
    have htr_ap' : ∀ (j' : Fin r'),
        (traceIdeal U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).askPay j' =
          (traceIdeal U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).askPay j' := fun j' => by
      simp only [traceIdeal,Function.comp_apply,hy0_1,← hoI_def]
    have htr_pr' : ∀ (m' : Fin n'),
        (traceIdeal U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).payReq m' =
          (traceIdeal U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).payReq m'.succ := fun m' => by
      simp only [traceIdeal,Function.comp_apply,Fin.cons_succ,hy0_1,← hoI_def]
    have htr_ps' : ∀ (m' : Fin n'),
        (traceIdeal U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).payStore m' =
          (traceIdeal U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).payStore m'.succ := fun m' => by
      simp only [traceIdeal,Function.comp_apply,Fin.cons_succ,hy0_1,← hoI_def]
    have htr_po' : ∀ (m' : Fin n'),
        (traceIdeal U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).payOut m' =
          (traceIdeal U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).payOut m'.succ := fun m' => by
      simp only [traceIdeal,Function.comp_apply,Fin.cons_succ,hy0_1,← hoI_def]
    have hrec := ih (serialise oI) (pDone + 1) aDone (by omega) ha
      (runPayment U e (request (w idx)) hR ((φ0 y0).1 m0)).2 (publish hI oI) hinv'
      (Fin.tail y_sub.1,y_sub.2) (Fin.tail phi_sub.1,phi_sub.2)
      (fun m' => (hy1 m'.succ).trans (congrArg y0.1 (Fin.ext (by simp; omega)))) hy2
      (fun m' => (hp1 m'.succ).trans (congrArg (φ0 y0).1 (Fin.ext (by simp; omega)))) hp2
      (fun j' => (htr_pay j').trans (htr_ak j'))
      (fun j' => (htr_as' j').trans (htr_as j'))
      (fun j' => (htr_ap' j').trans (htr_ap j'))
      (fun m' => (htr_pr' m').trans ((htr_pr m'.succ).trans (congrArg (tr0 y0 0).payReq (Fin.ext (by simp; omega)))))
      (fun m' => (htr_ps' m').trans ((htr_ps m'.succ).trans (congrArg (tr0 y0 0).payStore (Fin.ext (by simp; omega)))))
      (fun m' => (htr_po' m').trans ((htr_po m'.succ).trans (congrArg (tr0 y0 0).payOut (Fin.ext (by simp; omega)))))
    refine ⟨?_,?_⟩
    · simp only [view8,payment8,Function.comp_apply,Bool.false_eq_true,if_false,if_true,hy0_1,hp0_1,← hoI_def,hout_eq,hrec.1]
    · simp only [realSummary,idealSummary,Function.comp_apply,hy0_1,hp0_1,← hoI_def,hout_eq,hrec.2]

theorem swapCoins_coupled (all : complete U)
    (hreal : RealWitnesses e family w actOf) (hw8 : w8 = witness8Of e family w actOf)
    {y0 : CoinsFor n0 r0} (hg : GoodIdeal U e family w8 t0 y0) :
    view8 U e (statement ∘ family) w w8 false t0 start (φ0 y0) =
    view8 U e (statement ∘ family) w w8 true t0 start y0 ∧
    realSummary U e (statement ∘ family) w t0 start (φ0 y0) =
    idealSummary U e (statement ∘ family) w8 t0 start y0 := by
  have hinv0 : RealStoreInv U e family w w8 t0 y0 0 start start :=
    ⟨fun _ _ h => h,(fun _ _ _ h => by cases h),fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have hout_all := traceIdeal_payOut_eq U e (statement ∘ family) w8 t0 start y0 0
  exact coupled_exec U e family w w8 actOf t0 all hreal hw8 hg hout_all
    t0 0 0 (Nat.zero_add n0) (Nat.zero_add r0) start start hinv0 y0 (φ0 y0)
    (fun m => congrArg y0.1 (Fin.ext (Nat.zero_add m.val).symm))
    (fun j => congrArg y0.2 (Fin.ext (Nat.zero_add j.val).symm))
    (fun m => congrArg (φ0 y0).1 (Fin.ext (Nat.zero_add m.val).symm))
    (fun j => congrArg (φ0 y0).2 (Fin.ext (Nat.zero_add j.val).symm))
    (fun j => congrArg (tr0 y0 0).askKey (Fin.ext (Nat.zero_add j.val).symm))
    (fun j => congrArg (tr0 y0 0).askStore (Fin.ext (Nat.zero_add j.val).symm))
    (fun j => congrArg (tr0 y0 0).askPay (Fin.ext (Nat.zero_add j.val).symm))
    (fun m => congrArg (tr0 y0 0).payReq (Fin.ext (Nat.zero_add m.val).symm))
    (fun m => congrArg (tr0 y0 0).payStore (Fin.ext (Nat.zero_add m.val).symm))
    (fun m => congrArg (tr0 y0 0).payOut (Fin.ext (Nat.zero_add m.val).symm))

/-- Injectivity of `swapCoins` on `GoodIdeal`: if `φ y₁ = φ y₂`, both have identical real summaries,
hence identical ideal summaries and traces, hence identical `IsSwap` relations, hence `y₁ = y₂`! -/
theorem swapCoins_inj (all : complete U)
    (hreal : RealWitnesses e family w actOf) (hw8 : w8 = witness8Of e family w actOf)
    {y₁ y₂ : CoinsFor n0 r0}
    (hg₁ : GoodIdeal U e family w8 t0 y₁) (hg₂ : GoodIdeal U e family w8 t0 y₂)
    (hphi : φ0 y₁ = φ0 y₂) : y₁ = y₂ := by
  have hc₁ := (swapCoins_coupled U e family w w8 actOf t0 all hreal hw8 hg₁).2
  have hc₂ := (swapCoins_coupled U e family w w8 actOf t0 all hreal hw8 hg₂).2
  have hsum : idealSummary U e (statement ∘ family) w8 t0 start y₁ =
      idealSummary U e (statement ∘ family) w8 t0 start y₂ :=
    hc₁.symm.trans ((congrArg (realSummary U e (statement ∘ family) w t0 start) hphi).trans hc₂)
  have htr : tr0 y₁ 0 = tr0 y₂ 0 :=
    traceIdeal_eq_of_summary_eq U e (statement ∘ family) w8 t0 start y₁ y₂ 0 hsum
  have his_iff : ∀ j m ev, IsSwap U e family w w8 t0 y₁ j m ev ↔ IsSwap U e family w w8 t0 y₂ j m ev := by
    intro j m ev
    have hagr₁ := swapCoins_deepAgree U e family w w8 t0 (y := y₁) m
    have hagr₂ := swapCoins_deepAgree U e family w w8 t0 (y := y₂) m
    have hphi_m : (φ0 y₁).1 m = (φ0 y₂).1 m := congrFun (congrArg Prod.fst hphi) m
    have hinj₁ : Function.Injective (y₁.1 m) := fun s₁ s₂ heq => by
      by_contra hns; exact hg₁.1 ⟨m,m,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
    have hinj₂ : Function.Injective (y₂.1 m) := fun s₁ s₂ heq => by
      by_contra hns; exact hg₂.1 ⟨m,m,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
    have hinj_p1 : Function.Injective ((φ0 y₁).1 m) :=
      fun s₁ s₂ heq => (Prod.mk.inj (swapCoins_inj_all U e family w w8 t0 all hg₁ m m s₁ s₂ heq)).2
    have hdl_iff : isDeepLeaf e (y₁.1 m) ev ↔ isDeepLeaf e (y₂.1 m) ev :=
      (deepAgree_isDeepLeaf hagr₁ ev).trans (by rw [hphi_m]; exact (deepAgree_isDeepLeaf hagr₂ ev).symm)
    have hlk_eq : ∀ idx, isDeepLeaf e (y₁.1 m) ev →
        leafKeyOf U e (request (w idx)) (y₁.1 m) ev = leafKeyOf U e (request (w idx)) (y₂.1 m) ev := by
      intro idx ⟨i,trIdx,u,heq,_⟩; subst heq
      have h1 := (replay_leafKey_eq U e (request (w idx)) start start (y₁.1 m) ((φ0 y₁).1 m)
        hagr₁ hinj₁ hinj_p1 all (deepClear_start e _) (deepClear_start e _)).2 i trIdx u
      have h2 := (replay_leafKey_eq U e (request (w idx)) start start (y₂.1 m) ((φ0 y₂).1 m)
        hagr₂ hinj₂ (by rw [← hphi_m]; exact hinj_p1) all (deepClear_start e _) (deepClear_start e _)).2 i trIdx u
      unfold leafKeyOf
      rw [h1,hphi_m,← h2]
    unfold IsSwap
    rw [htr]
    constructor
    · rintro ⟨b,idx,h1,h2,h3,h4,h5,h6⟩
      exact ⟨b,idx,h1,h2,h3,h4,hdl_iff.mp h5,(hlk_eq idx h5).symm.trans h6⟩
    · rintro ⟨b,idx,h1,h2,h3,h4,h5,h6⟩
      have h5' := hdl_iff.mpr h5
      exact ⟨b,idx,h1,h2,h3,h4,h5',(hlk_eq idx h5').trans h6⟩
  apply Prod.ext
  · funext m s
    by_cases h1 : ∃ j ev, IsSwap U e family w w8 t0 y₁ j m ev ∧ Online.slot ev = s
    · obtain ⟨j,ev,hs₁,rfl⟩ := h1
      have hs₂ := (his_iff j m ev).mp hs₁
      have h2 := swapCoins_ask_of_swap U e family w w8 t0 all hg₁.1 hs₁
      have h3 := swapCoins_ask_of_swap U e family w w8 t0 all hg₂.1 hs₂
      have hp2 := congrFun (congrArg Prod.snd hphi) j
      exact h2.symm.trans (hp2.trans h3)
    · have h2 : ¬ ∃ j ev, IsSwap U e family w w8 t0 y₂ j m ev ∧ Online.slot ev = s := by
        rintro ⟨j,ev,hs₂,hslot⟩; exact h1 ⟨j,ev,(his_iff j m ev).mpr hs₂,hslot⟩
      have he1 := swapCoins_word_of_not_swap U e family w w8 t0 h1
      have he2 := swapCoins_word_of_not_swap U e family w w8 t0 h2
      have hp1 := congrFun (congrFun (congrArg Prod.fst hphi) m) s
      exact he1.symm.trans (hp1.trans he2)
  · funext j
    by_cases h1 : ∃ m ev, IsSwap U e family w w8 t0 y₁ j m ev
    · obtain ⟨m,ev,hs₁⟩ := h1
      have hs₂ := (his_iff j m ev).mp hs₁
      have h2 := swapCoins_word_of_swap U e family w w8 t0 all hg₁.1 hs₁
      have h3 := swapCoins_word_of_swap U e family w w8 t0 all hg₂.1 hs₂
      have hp1 := congrFun (congrFun (congrArg Prod.fst hphi) m) (Online.slot ev)
      exact h2.symm.trans (hp1.trans h3)
    · have h2 : ¬ ∃ m ev, IsSwap U e family w w8 t0 y₂ j m ev := by
        rintro ⟨m,ev,hs₂⟩; exact h1 ⟨m,ev,(his_iff j m ev).mpr hs₂⟩
      have he1 := swapCoins_ask_of_not_swap U e family w w8 t0 h1
      have he2 := swapCoins_ask_of_not_swap U e family w w8 t0 h2
      have hp2 := congrFun (congrArg Prod.snd hphi) j
      exact he1.symm.trans (hp2.trans he2)

/-- Observable-only frontier-hybrid privacy theorem for exact `Wire.real` vs exact `Wire.interact`,
for any adaptive client `t0` and real masked witnesses `w`. -/
theorem observableFrontier (q k p : ℕ) (queries : r0 ≤ q + 1369 * k + 2^28 * p)
    (hreal : RealWitnesses e family w actOf) :
    ∃ U : Finset Bytes, complete U ∧ domain e family w t0 ⊆ U ∧
      Close (real e family w t0) (interact e family t0 start)
        (min 1 (n0 * (Secret.cost internal 200 (Strict.limit n0 q k p) radix + Strict.loss) +
          chance (uniformOfFintype (CoinsFor n0 r0))
            (fun y => ¬ GoodIdeal U e family (witness8Of e family w actOf) t0 y))) := by
  obtain ⟨T,hT⟩ := TrialHash.universeExists
  let U := domain e family w t0 ∪ T
  have hU_comp : complete U := fun b hb => Finset.mem_union_right _ (hT b hb)
  have hU_inc : domain e family w t0 ⊆ U := Finset.subset_union_left
  let w8' := witness8Of e family w actOf
  refine ⟨U,hU_comp,hU_inc,observable8 e family w w8' t0 q k p queries U hU_inc
    (GoodIdeal U e family w8' t0) (swapCoins U e family w w8' t0)
    (fun y hg => (swapCoins_coupled U e family w w8' actOf t0 hU_comp hreal rfl hg).1)
    (fun y₁ y₂ hg₁ hg₂ hphi => swapCoins_inj U e family w w8' actOf t0 hU_comp hreal rfl hg₁ hg₂ hphi)⟩

end Coupled
end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
