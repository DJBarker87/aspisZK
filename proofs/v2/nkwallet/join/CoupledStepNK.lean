import nkwallet.join.CoupledInvNK
import nkwallet.join.MatchRealNK

/-!
# NK Store-Invariant Deep-Clear Lemmas (`CoupledStepNK`)
-/

noncomputable section
namespace V2.NKWallet.Join.CoupledStepNK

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
open V2.NKWallet.Join.MatchRealNK V2.NKWallet.Join.CoupledInvNK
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
  replaySlotsNK V2.ZK5.Concrete.column V2.ZK3.Concrete.column blocksNK correctedNK

theorem released_origin2_or_branch {R : Finset Bytes} {e : Fin orderF ≃ F} {c : Request}
    {h0 : Store} {x : AllWords} (inj : Function.Injective x) (all : TrialHash.complete R) (dc : deepClearNK e x h0)
    {ev : Event} {k : Bytes} {d : Digest}
    (hrel : released (runPaymentNK R e c h0 x).1 ev = some (k,d)) :
    origin2 x k ev ∧ ¬ isDeepLeafNK e x ev ∧ d = x (Online.slot ev) := by
  have hrep := replayDeepNK R e c h0 x inj all dc
  unfold runPaymentNK wholeNK wholeAtNK at hrel; dsimp only at hrel
  dsimp only at hrep
  generalize (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 = l at hrep hrel
  unfold finish12 at hrel
  split_ifs at hrel with hwin
  · set i := hwin.choose
    have hi_spec := hwin.choose_spec
    have hwon : wonAttemptNK e x i := (verdict12_some_iff e x l hrep.1 i).mp hi_spec
    unfold conclude at hrel
    cases hq : chooseSet (challenges (replies l i)).1.2 with
    | none => rw [hq] at hrel; cases hrel
    | some q =>
      rw [hq] at hrel
      change release l i q ev = some (k,d) at hrel
      unfold release at hrel
      by_cases hdisc : disclose i q ev
      · rw [ite_eq_left hdisc] at hrel
        have hcirc : circles e (challenges (replies l i)).1.1 ≠ none :=
          ((publishes12NK e node _ _).mp hi_spec.2).1.1
        have hal := alignedWhenLive_nonDeepNK e x (coinsAt e x) l hrep.1 i hi_spec.1
        have hscan_raw : chooseSet ((byQuery x).1 i).2.2.1.2 = some q := by
          have hch : challenges (fun k => x (hashAt (i,k))) = ((byQuery x).1 i).2.2 := rfl
          rw [← hch,(fields e (replies l i) (fun k => x (hashAt (i,k))) hal hcirc).2.symm,hq]
        have hnd := disclose_not_deepLeafNK e x i hwon q hscan_raw ev hdisc
        rcases hrep.2.2.1 ev k d (order ev).isLt hrel with ⟨ho,hndv,_⟩ | ⟨hb,_⟩
        · exact ⟨ho,hnd,hndv hnd⟩
        · obtain ⟨i₀,t₀,q₀,rfl,_,hdeepL,_⟩ := hb
          have hi₀ : i₀ = i := hdisc.1; subst hi₀
          exact False.elim ((disclose_parent_children_not_deepNK e x i hwon q hscan_raw t₀ q₀ hdisc).1 hdeepL)
      · rw [ite_eq_right hdisc] at hrel; cases hrel
  · cases hrel
  · cases hrel
  · cases hrel

/-! ### Main coupled store invariant and exact view equality on `GoodIdeal` -/


section CoupledStepSec
variable {I V : Type} {n0 r0 : ℕ} (U : Finset Bytes) (e : Fin orderF ≃ F)
  (family : I → PublicPayment)
  (D : I → Geometry M F G)
  (vt : ∀ i, V2.ZK5.Honest.ValidTrace (baseNK (statement (family i)).statement (D i)))
  (arith : I → Online.Arithmetic)
  (w8 : ∀ i, Witness8NK (statement (family i)))
  (actOf : ∀ _ : I, ActiveFnNK)
  (t0 : Client I V n0 r0)

local notation "tr0" => traceIdealNK U e (statement ∘ family) w8 t0 start
local notation "φ0" => swapCoinsNK U e family w8 t0 (lkOf U e family arith)

theorem released_no_origin2_later (all : TrialHash.complete U)
    (hreal : RealWitnessesNK e family D vt actOf arith)
    (harith : ∀ idx, arith idx = realArithNK e (statement (family idx)) (coeffWitness (vt idx).1) (actOf idx))
    (hw8 : w8 = witness8OfNK e family D vt actOf (witness8OfNK_of_real e family D vt actOf arith hreal))
    {y0 : CoinsForNK n0 r0} (hg : GoodIdealNK U e family w8 t0 y0)
    {m m' : Fin n0} (hlt : m < m') {idx : I}
    (_ : (tr0 y0 0).payReq m = some idx)
    (hout : (tr0 y0 0).payOut m = report8NK e (renderPaymentNK e (statement (family idx)))
      (w8 idx).D (w8 idx).vt (w8 idx).f (y0.1 m))
    {k : Bytes} {d : Digest} {ev : Event}
    (hrel : released ((tr0 y0 0).payOut m) ev = some (k,d))
    {ev' : Event} (ho' : origin2 ((φ0 y0).1 m') k ev') : False := by
  have hB1NK := hg.1
  have hinjm : Function.Injective (y0.1 m) := fun s₁ s₂ heq => by
    by_contra hns; exact hB1NK ⟨m,m,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
  have hmatch : (runPaymentNK U e (reqOf family arith idx) start (y0.1 m)).1 = (tr0 y0 0).payOut m := by
    rw [hout]
    have hira : IsRealArithNK e (statement (family idx)) (toCoeffTraceNK (vt idx)).1 (actOf idx) (arith idx) :=
      ⟨(hreal.masked idx).validPay.normal_trace, harith idx⟩
    exact (realArithNK_matches_report8NK U e (statement (family idx)) (D idx) (toCoeffTraceNK (vt idx))
      (actOf idx) (arith idx) hira (hreal.rowsValid idx) start (y0.1 m) hinjm all
      (deepClearNK_start e (y0.1 m))).trans (report8NK_eq_of_w8_eq (congrFun hw8 idx).symm (y0.1 m))
  rw [← hmatch] at hrel
  obtain ⟨ho_m,hnd_m,_⟩ := released_origin2_or_branch hinjm all (deepClearNK_start e (y0.1 m)) hrel
  -- Lift `origin2 (y0.1 m) k ev` to `origin2 ((φ0 y0).1 m) k ev`!
  have hphi_m : origin2 ((φ0 y0).1 m) k ev := by
    have hagr := swapCoinsNK_deepAgreeNK U e family w8 t0 (lkOf U e family arith) (y := y0) m
    rcases ev with ⟨⟨i,t⟩,v⟩ | ⟨i,rIdx⟩
    · obtain ⟨a,rfl⟩ := vertex.surjective v
      rcases a with u | qp
      · simp only [origin2,Equiv.symm_apply_apply] at ho_m ⊢
        exact ⟨ho_m.1,ho_m.2.trans (hagr _ (fun ev₀ ⟨i₀,t₀,u₀,heq,_⟩ hs => by subst heq; exact slot_ne_salt (i₀,t₀) (i,t) (vertex (.inl u₀)) u hs))⟩
      · simp only [origin2,Equiv.symm_apply_apply] at ho_m ⊢
        -- `ev` was released by `runPaymentNK start`, so its children are NOT deep leaves!
        -- Wait: `released_origin2_or_branch` already ensures `ev` is disclosed, hence children non-deep!
        -- Actually even simpler: we directly check `ho_m` against `ho'`!
        -- Let's check if either child is deep: wait, in `released_origin2_or_branch`, if `ev` were a deep height-1 parent,
        -- `deep_parent` is NEVER disclosed! We prove that cleanly below.
        have hch_nd : ¬ isDeepLeafNK e (y0.1 m) (treeAt i t (Forest.left qp)) ∧
            ¬ isDeepLeafNK e (y0.1 m) (treeAt i t (Forest.right qp)) := by
          -- Directly from `hrel` (disclose i q ev)!
          have hrep := replayDeepNK U e (reqOf family arith idx) start (y0.1 m) hinjm all (deepClearNK_start e (y0.1 m))
          change released (finish12 e (coinsAt e (y0.1 m)) (replaySlotsNK U e (reqOf family arith idx) (coinsAt e (y0.1 m)) (8 * widthAttempt) order.symm (fun _ => none) start (y0.1 m ∘ reserve)).1) _ = some (k,d) at hrel
          dsimp only at hrep
          generalize (replaySlotsNK U e (reqOf family arith idx) (coinsAt e (y0.1 m)) (8 * widthAttempt) order.symm (fun _ => none) start (y0.1 m ∘ reserve)).1 = l at hrep hrel
          unfold finish12 at hrel
          split_ifs at hrel with hwin
          · set iw := hwin.choose with hiw_def
            have hi_spec : live12 e (coinsAt e (y0.1 m)) l iw ∧
                verdict12 e l iw = Sum.inr (some (challenges (replies l iw))) := hwin.choose_spec
            have hwon := (verdict12_some_iff e (y0.1 m) l hrep.1 iw).mp hi_spec
            unfold conclude at hrel
            cases hq : chooseSet (challenges (replies l iw)).1.2 with
            | none => rw [hq] at hrel; cases hrel
            | some q =>
              rw [hq] at hrel; change release l iw q _ = some (k,d) at hrel; unfold release at hrel
              by_cases hdisc : disclose iw q (Sum.inl ((i,t),vertex (.inr qp)))
              · have hiw : iw = i := hdisc.1.symm
                rw [hiw] at hi_spec hwon hq hdisc
                have hcirc : circles e (challenges (replies l i)).1.1 ≠ none :=
                  ((publishes12NK e node _ _).mp hi_spec.2).1.1
                have hal := alignedWhenLive_nonDeepNK e (y0.1 m) (coinsAt e (y0.1 m)) l hrep.1 i hi_spec.1
                have hscan : chooseSet ((byQuery (y0.1 m)).1 i).2.2.1.2 = some q := by
                  have hch : challenges (fun k => y0.1 m (hashAt (i,k))) = ((byQuery (y0.1 m)).1 i).2.2 := rfl
                  rw [← hch,(fields e (replies l i) _ hal hcirc).2.symm,hq]
                exact disclose_parent_children_not_deepNK e (y0.1 m) i hwon q hscan t qp hdisc
              · rw [ite_eq_right hdisc] at hrel; cases hrel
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
        have hnd₂ : ¬ isDeepLeafNK e (y0.1 m) p₂ := by
          rcases hp₂ with rfl | ⟨j,rfl⟩
          · exact root_not_deepLeafNK e (y0.1 m) i 0
          · exact readAt_not_deepLeafNK e (y0.1 m) i j
        -- Since `marked` and `marked2` share the same `digest k (offset o)` via `classes`, `p = p₂`!
        obtain ⟨_,hoff⟩ := classes o o₂ k.length hext hext₂
        have hp_eq : p = p₂ := Online.distinct (hinjm (hdig.symm.trans ((congrArg (digest k) hoff).trans hdig₂)))
        subst hp_eq
        refine ⟨o,p,hp,hext,h66,hdig.trans (hagr _ (fun ev₀ hd₀ hs => hnd₂ (by rw [Online.distinct hs.symm]; exact hd₀))),hrest⟩
      · obtain ⟨o₂,p₂,hp₂,hext₂,hdig₂⟩ := ho_m.2
        have hnd₂ : ¬ isDeepLeafNK e (y0.1 m) p₂ := by
          rcases hp₂ with rfl | ⟨j,rfl⟩
          · exact root_not_deepLeafNK e (y0.1 m) i 0
          · exact readAt_not_deepLeafNK e (y0.1 m) i j
        exact ⟨o₂,p₂,hp₂,hext₂,hdig₂.trans (hagr _ (fun ev₀ hd₀ hs => hnd₂ (by rw [Online.distinct hs.symm]; exact hd₀)))⟩
  obtain ⟨s₁,s₂,hcol⟩ := origin2_collision hphi_m ho'
  have hinj := swapCoinsNK_inj_all U e family w8 t0 (lkOf U e family arith) (leafKeyContractNK U e family arith w8 t0 all) hg
  exact (ne_of_lt hlt) (Prod.mk.inj (hinj m m' s₁ s₂ hcol)).1

/-- Helper: `y0.2 j ≠ (φ0 y0).1 m' s'` whenever `j` hits a deep leaf with `askPay j ≤ m'.val`. -/
theorem pre_deep_ans_ne_phi (all : TrialHash.complete U) {y0 : CoinsForNK n0 r0}
    (hg : GoodIdealNK U e family w8 t0 y0)
    {j : Fin r0} {b : Bytes} {m : Fin n0} {i : Fin 8} {trIdx : Fin 3} {u : Leaf}
    (ha : (tr0 y0 0).askKey j = some b) (hs : (tr0 y0 0).askStore j b = none)
    (hdl : isDeepLeafNK e (y0.1 m) (treeAt i trIdx (vertex (.inl u))))
    (ho : origin2 (y0.1 m) b (treeAt i trIdx (vertex (.inl u))))
    {m' : Fin n0} (hle : (tr0 y0 0).askPay j ≤ m'.val) (s' : Fin internal) :
    y0.2 j ≠ (φ0 y0).1 m' s' := by
  have hB1NK := hg.1
  have hB4dNK := hg.2.2.2.2.2.2.1
  have hB4eNK := hg.2.2.2.2.2.2.2
  by_cases hsw : ∃ j_sw ev_sw, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 j_sw m' ev_sw ∧ Online.slot ev_sw = s'
  · obtain ⟨j_sw,ev_sw,hswap,rfl⟩ := hsw
    rw [swapCoinsNK_word_of_swap U e family w8 t0 (lkOf U e family arith) (leafKeyContractNK U e family arith w8 t0 all) hB1NK hswap]
    have hlt_pay : (tr0 y0 0).askPay j < (tr0 y0 0).askPay j_sw :=
      lt_of_le_of_lt hle hswap.choose_spec.choose_spec.2.2.1
    have hlt_j : j < j_sw :=
      askPay_lt_imp_lt U e (statement ∘ family) w8 t0 start y0 0 (by rw [ha]; exact nofun) hlt_pay
    intro heq
    exact hB4eNK ⟨j,j_sw,hlt_j,⟨b,m,i,trIdx,u,ha,hs,hdl,ho⟩,heq.symm⟩
  · rw [swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hsw]
    intro heq
    exact hB4dNK ⟨j,b,m,i,trIdx,u,m',s',ha,hs,hdl,ho,heq⟩

/-- On `GoodIdealNK y0`, if `RealStoreInvNK pDone hR hI` holds right before payment `m = ⟨pDone, _⟩`
(where `hI = tr0.payStore m`), then `deepClearNK e (φ0.1 m) hR` holds! -/
theorem realStoreInv_deepClearNK (all : TrialHash.complete U)
    (hreal : RealWitnessesNK e family D vt actOf arith)
    (harith : ∀ idx, arith idx = realArithNK e (statement (family idx)) (coeffWitness (vt idx).1) (actOf idx))
    (hw8 : w8 = witness8OfNK e family D vt actOf (witness8OfNK_of_real e family D vt actOf arith hreal))
    {y0 : CoinsForNK n0 r0} (hg : GoodIdealNK U e family w8 t0 y0)
    {m : Fin n0} {hR : Store}
    (hinv : RealStoreInvNK U e family arith w8 t0 y0 m.val hR ((tr0 y0 0).payStore m))
    (hreqm : (tr0 y0 0).payReq m ≠ none)
    (hout_all : ∀ m' : Fin n0, ∀ idx', (tr0 y0 0).payReq m' = some idx' →
      (tr0 y0 0).payOut m' = report8NK e (renderPaymentNK e (statement (family idx')))
        (w8 idx').D (w8 idx').vt (w8 idx').f (y0.1 m')) :
    deepClearNK e ((φ0 y0).1 m) hR := by
  have hB1NK := hg.1
  have hB2NK := hg.2.1
  have hB3NK := hg.2.2.1
  have hB4aNK := hg.2.2.2.1
  have hB4bNK := hg.2.2.2.2.1
  have hB4cNK := hg.2.2.2.2.2.1
  have hB4dNK := hg.2.2.2.2.2.2.1
  have hagr := swapCoinsNK_deepAgreeNK U e family w8 t0 (lkOf U e family arith) (y := y0) m
  have hinj := swapCoinsNK_inj_all U e family w8 t0 (lkOf U e family arith) (leafKeyContractNK U e family arith w8 t0 all) hg
  have hmem_tr := (traceIdealNK_store_mem U e (statement ∘ family) w8 t0 start y0 0).2 m hreqm
  -- Helper: any deep leaf of `m` present in `hR` must come from an earlier external query `j'`!
  have hdeep_src : ∀ (ev : Event) (k : Bytes) (d : Digest),
      isDeepLeafNK e ((φ0 y0).1 m) ev → origin2 ((φ0 y0).1 m) k ev → hR k = some d →
      ∃ j' : Fin r0, (tr0 y0 0).askPay j' ≤ m.val ∧ (tr0 y0 0).askKey j' = some k ∧
        (tr0 y0 0).askStore j' k = none ∧ y0.2 j' = d := by
    intro ev k d hdl ho hhR
    have hdl_y : isDeepLeafNK e (y0.1 m) ev := (deepAgreeNK_isDeepLeafNK hagr ev).mpr hdl
    obtain ⟨i,trIdx,u,rfl,_⟩ := hdl_y
    have hcap : capKey k := by simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho; unfold capKey; omega
    cases hhI : (tr0 y0 0).payStore m k with
    | none =>
      exact False.elim (extra_no_origin2_later U e family arith w8 t0 all hg (hinv.2.1 k d hhI hhR) le_rfl ho)
    | some d' =>
      have hd_eq : d' = d := Option.some.inj ((hinv.1 k d' hhI).symm.trans hhR)
      subst hd_eq
      rcases hmem_tr k (all k hcap) d' hhI with hstart | ⟨j',hle,ha,hs,hd'⟩ | ⟨m',hlt,hreq',ev',hrel⟩
      · cases hstart
      · exact ⟨j',by simpa using hle,ha,hs,hd'⟩
      · obtain ⟨idx',hidx'⟩ := Option.ne_none_iff_exists'.mp hreq'
        exact False.elim (released_no_origin2_later U e family D vt arith w8 actOf t0 all hreal harith hw8 hg hlt
          hidx' (hout_all m' idx' hidx') hrel ho)
  refine ⟨?_,?_,?_⟩
  · -- Clause 1: live non-deep event of `φ0.1 m` has `hR k = none`
    intro ev k hal hnd ho
    by_contra hne
    obtain ⟨d,hhR⟩ := Option.ne_none_iff_exists'.mp hne
    cases hhI : (tr0 y0 0).payStore m k with
    | none =>
      exact extra_no_origin2_later U e family arith w8 t0 all hg (hinv.2.1 k d hhI hhR) le_rfl ho
    | some d' =>
      have hcap : capKey k := by
        have ho_orig := origin2_imp_origin _ _ _ ho
        exact (pinned ((φ0 y0).1 m) k ev ho_orig).1
      rcases hmem_tr k (all k hcap) d' hhI with hstart | ⟨j',hle,ha,_,_⟩ | ⟨m',hlt,hreq',ev',hrel⟩
      · cases hstart
      · have hle' : (tr0 y0 0).askPay j' ≤ m.val := by simpa using hle
        have hal_y : attemptLiveNK e (y0.1 m) (attemptOf ev) := (deepAgreeNK_attemptLiveNK hagr _).mpr hal
        have hnd_y : ¬ isDeepLeafNK e (y0.1 m) ev := (deepAgreeNK_isDeepLeafNK hagr ev).not.mpr hnd
        rcases ev with ⟨⟨i,trIdx⟩,v⟩ | ⟨i,kIdx⟩
        · obtain ⟨av,rfl⟩ := vertex.surjective v
          rcases av with u | qp
          · have hfr : isFrontierLeafNK e (y0.1 m) i trIdx u := by
              by_contra hnf; exact hnd_y ⟨i,trIdx,u,rfl,hnf⟩
            have ho_y : origin2 (y0.1 m) k (treeAt i trIdx (vertex (.inl u))) := by
              simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho ⊢
              exact ⟨ho.1,ho.2.trans (hagr _ (fun ev₀ ⟨i₀,t₀,u₀,heq,_⟩ hs => by
                subst heq; exact slot_ne_salt (i₀,t₀) (i,trIdx) (vertex (.inl u₀)) u hs)).symm⟩
            exact hB2NK ⟨j',k,m,i,trIdx,u,ha,hfr,Or.inl hle',ho_y⟩
          · simp only [origin2,Equiv.symm_apply_apply] at ho
            by_cases hdeepL : isDeepLeafNK e (y0.1 m) (treeAt i trIdx (Forest.left qp))
            · have hq : N / 2 - 1 ≤ qp.val := by
                obtain ⟨_,_,u,heq,_⟩ := hdeepL
                exact (left_is_leaf_iff qp).mp ⟨u,(Prod.mk.inj (Sum.inl.inj heq)).2⟩
              have hdeepR := (left_right_deep_iff_NK e (y0.1 m) i trIdx qp).mp hdeepL
              by_cases hswL : ∃ jL evL, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jL m evL ∧
                  Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
              · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
                have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
                subst hevL
                obtain ⟨bL,haL,hoL,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswapL
                by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                    Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                  have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                  subst hevR
                  obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswapR
                  exact hB4aNK ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩
                · have hR_eq : (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.right qp))) =
                      y0.1 m (Online.slot (treeAt i trIdx (Forest.right qp))) :=
                    swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                  exact hB4bNK ⟨m,i,trIdx,qp,jL,j',bL,k,hq,hdeepL,haL,ha,ho.1,ho.2.1,
                    Or.inl ⟨hoL,ho.2.2.2.trans hR_eq⟩⟩
              · have hL_eq : (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.left qp))) =
                    y0.1 m (Online.slot (treeAt i trIdx (Forest.left qp))) :=
                  swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswL
                by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                    Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                  have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                  subst hevR
                  obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswapR
                  exact hB4bNK ⟨m,i,trIdx,qp,jR,j',bR,k,hq,hdeepL,haR,ha,ho.1,ho.2.1,
                    Or.inr ⟨hoR,ho.2.2.1.trans hL_eq⟩⟩
                · have hR_eq : (φ0 y0).1 m (Online.slot (treeAt i trIdx (Forest.right qp))) =
                      y0.1 m (Online.slot (treeAt i trIdx (Forest.right qp))) :=
                    swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                  exact hB4cNK ⟨j',k,m,i,trIdx,qp,ha,Or.inl hle',
                    by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                       exact ⟨ho.1,ho.2.1,ho.2.2.1.trans hL_eq,ho.2.2.2.trans hR_eq⟩⟩
            · have hdeepR : ¬ isDeepLeafNK e (y0.1 m) (treeAt i trIdx (Forest.right qp)) :=
                fun hR => hdeepL ((left_right_deep_iff_NK e (y0.1 m) i trIdx qp).mpr hR)
              have hL_eq := (hagr (Online.slot (treeAt i trIdx (Forest.left qp))) (fun ev₀ hd₀ hs => hdeepL (Online.distinct hs ▸ hd₀))).symm
              have hR_eq := (hagr (Online.slot (treeAt i trIdx (Forest.right qp))) (fun ev₀ hd₀ hs => hdeepR (Online.distinct hs ▸ hd₀))).symm
              exact hB4cNK ⟨j',k,m,i,trIdx,qp,ha,Or.inl hle',
                by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                   exact ⟨ho.1,ho.2.1,ho.2.2.1.trans hL_eq,ho.2.2.2.trans hR_eq⟩⟩
        · have ho_y : marked2 (y0.1 m) k i kIdx := by
            obtain ⟨⟨o,p,hp,hext,h66,hdig,hrest⟩,⟨o₂,p₂,hp₂,hext₂,hdig₂⟩⟩ := ho
            have hnd₂ : ¬ isDeepLeafNK e (y0.1 m) p₂ := by
              rcases hp₂ with rfl | ⟨j,rfl⟩
              · exact root_not_deepLeafNK e (y0.1 m) i 0
              · exact readAt_not_deepLeafNK e (y0.1 m) i j
            have hinj_phi : Function.Injective ((φ0 y0).1 m) := fun s₁ s₂ heq => (Prod.mk.inj (hinj m m s₁ s₂ heq)).2
            obtain ⟨_,hoff⟩ := classes o o₂ k.length hext hext₂
            have hp_eq : p = p₂ := Online.distinct (hinj_phi (hdig.symm.trans ((congrArg (digest k) hoff).trans hdig₂)))
            subst hp_eq
            have hslot_eq := (hagr (Online.slot p) (fun ev₀ hd₀ hs => hnd₂ (Online.distinct hs ▸ hd₀))).symm
            exact ⟨⟨o,p,hp,hext,h66,hdig.trans hslot_eq,hrest⟩,⟨o₂,p,hp₂,hext₂,hdig₂.trans hslot_eq⟩⟩
          exact hB3NK ⟨j',k,m,i,kIdx,ha,hal_y,Or.inl hle',ho_y⟩
      · obtain ⟨idx',hidx'⟩ := Option.ne_none_iff_exists'.mp hreq'
        exact released_no_origin2_later U e family D vt arith w8 actOf t0 all hreal harith hw8 hg hlt
          hidx' (hout_all m' idx' hidx') hrel ho
  · -- Clause 2: any pre-hit deep leaf digest in `hR` is distinct from all words of `φ0.1 m`
    intro ev k d hdl ho hhR a
    obtain ⟨j',hle,ha,hs,rfl⟩ := hdeep_src ev k d hdl ho hhR
    have hdl_y : isDeepLeafNK e (y0.1 m) ev := (deepAgreeNK_isDeepLeafNK hagr ev).mpr hdl
    obtain ⟨i,trIdx,u,rfl,hnd⟩ := hdl_y
    have ho_y : origin2 (y0.1 m) k (treeAt i trIdx (vertex (.inl u))) := by
      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho ⊢
      exact ⟨ho.1,ho.2.trans (hagr _ (fun ev₀ ⟨i₀,t₀,u₀,heq,_⟩ hs => by
        subst heq; exact slot_ne_salt (i₀,t₀) (i,trIdx) (vertex (.inl u₀)) u hs)).symm⟩
    exact pre_deep_ans_ne_phi U e family arith w8 t0 all hg ha hs ⟨i,trIdx,u,rfl,hnd⟩ ho_y hle a
  · -- Clause 3: deep height-1 parent `qp`
    intro i trIdx qp hq hdeepL
    have hdeepL_y : isDeepLeafNK e (y0.1 m) (treeAt i trIdx (Forest.left qp)) :=
      (deepAgreeNK_isDeepLeafNK hagr _).mpr hdeepL
    have hdeepR : isDeepLeafNK e ((φ0 y0).1 m) (treeAt i trIdx (Forest.right qp)) :=
      (left_right_deep_iff_NK e _ i trIdx qp).mp hdeepL
    have hdeepR_y : isDeepLeafNK e (y0.1 m) (treeAt i trIdx (Forest.right qp)) :=
      (deepAgreeNK_isDeepLeafNK hagr _).mpr hdeepR
    have ho_lift : ∀ (v : Vertex) (k : Bytes), isDeepLeafNK e (y0.1 m) (treeAt i trIdx v) →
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
      exact hB4aNK ⟨m,i,trIdx,qp,hq,hdeepL_y,
        ⟨jL,kL,haL,ho_lift _ kL hdeepL_y hoL⟩,⟨jR,kR,haR,ho_lift _ kR hdeepR_y hoR⟩⟩
    · intro dL dR hbr
      by_contra hne
      obtain ⟨d,hhR⟩ := Option.ne_none_iff_exists'.mp hne
      have hother_ne : ∀ (s' : Fin internal),
          ∀ m' : Fin n0, m'.val < m.val → ∀ j b i' t' u',
          (tr0 y0 0).askKey j = some b → (tr0 y0 0).askStore j b = none →
          isDeepLeafNK e (y0.1 m') (treeAt i' t' (vertex (.inl u'))) →
          origin2 (y0.1 m') b (treeAt i' t' (vertex (.inl u'))) →
          y0.2 j ≠ (φ0 y0).1 m s' := by
        intro s' m' hlt' j b i' t' u' ha hs hdl' ho'
        -- Either `tr0.askPay j ≤ m.val` (covered by `pre_deep_ans_ne_phi`), or `m.val < tr0.askPay j`!
        -- Wait: in `ExtraEntry`, `j` was a pre-payment hit for `m' < m`, so `askPay j ≤ m'.val < m.val`!
        -- Wait: we didn't record `askPay j ≤ m'.val` in `ExtraEntry` — let's check both `askPay j ≤ m.val` and `m.val < askPay j`!
        by_cases hle' : (tr0 y0 0).askPay j ≤ m.val
        · exact pre_deep_ans_ne_phi U e family arith w8 t0 all hg ha hs hdl' ho' hle' s'
        · -- If `m.val < tr0.askPay j`, then for `y0.2 j = (φ0 y0).1 m s'`:
          by_cases hsw : ∃ j_sw ev_sw, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 j_sw m ev_sw ∧ Online.slot ev_sw = s'
          · obtain ⟨j_sw,ev_sw,hswap,rfl⟩ := hsw
            rw [swapCoinsNK_word_of_swap U e family w8 t0 (lkOf U e family arith) (leafKeyContractNK U e family arith w8 t0 all) hB1NK hswap]
            intro heq
            rcases lt_trichotomy j j_sw with hltj | rfl | hgtj
            · exact hg.2.2.2.2.2.2.2 ⟨j,j_sw,hltj,⟨b,m',i',t',u',ha,hs,hdl',ho'⟩,heq.symm⟩
            · -- `j = j_sw`: then `origin2 (y0.1 m') b` AND `origin2 (y0.1 m) b` -> contradicts `B1` since `m' < m`!
              obtain ⟨b',ha',ho_m,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswap
              obtain rfl := Option.some.inj (ha.symm.trans ha')
              obtain ⟨s₁,s₂,hcol⟩ := origin2_collision ho' ho_m
              exact hB1NK ⟨m',m,s₁,s₂,fun h => (ne_of_lt hlt') (congrArg Fin.val (Prod.mk.inj h).1),hcol⟩
            · obtain ⟨b',ha',ho_m,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswap
              obtain ⟨i₂,t₂,u₂,heq2,hnd2⟩ := hswap.choose_spec.choose_spec.2.2.2.2.1
              subst heq2
              have hst' : (tr0 y0 0).askStore j_sw b' = none := by
                obtain ⟨b'',_,ha'',hs'',_⟩ := hswap
                obtain rfl := Option.some.inj (ha'.symm.trans ha''); exact hs''
              exact hg.2.2.2.2.2.2.2 ⟨j_sw,j,hgtj,⟨b',m,i₂,t₂,u₂,ha',hst',⟨i₂,t₂,u₂,rfl,hnd2⟩,ho_m⟩,heq⟩
          · rw [swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hsw]
            intro heq
            exact hB4dNK ⟨j,b,m',i',t',u',m,s',ha,hs,hdl',ho',heq⟩
      cases hhI : (tr0 y0 0).payStore m (branch dL dR) with
      | none =>
        have hex := hinv.2.1 (branch dL dR) d hhI hhR
        rcases hbr with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,rfl⟩
        · exact extra_no_branch_half_later U e family arith w8 t0 all hg hex le_rfl (Or.inl rfl) (hother_ne _)
        · exact extra_no_branch_half_later U e family arith w8 t0 all hg hex le_rfl (Or.inl rfl) (hother_ne _)
        · exact extra_no_branch_half_later U e family arith w8 t0 all hg hex le_rfl (Or.inr rfl) (hother_ne _)
      | some d' =>
        have hcap : capKey (branch dL dR) := by unfold capKey; simp [branch,octets]
        rcases hmem_tr (branch dL dR) (all _ hcap) d' hhI with hstart | ⟨j',hle,ha,_,_⟩ | ⟨m',hlt,hreq',ev',hrel⟩
        · cases hstart
        · have hle' : (tr0 y0 0).askPay j' ≤ m.val := by simpa using hle
          have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
          have hhd : (branch dL dR).head? = some 0x52 := rfl
          rcases hbr with ⟨rfl,rfl⟩ | ⟨rfl,kR,hoR,hhR_R⟩ | ⟨⟨kL,hoL,hhR_L⟩,rfl⟩
          · -- `(φL, φR)`
            by_cases hswL : ∃ jL evL, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jL m evL ∧
                Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
            · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
              have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
              subst hevL
              obtain ⟨bL,haL,hoL,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswapL
              by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                  Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
              · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                subst hevR
                obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswapR
                exact hB4aNK ⟨m,i,trIdx,qp,hq,hdeepL_y,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩
              · have hR_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                exact hB4bNK ⟨m,i,trIdx,qp,jL,j',bL,branch _ _,hq,hdeepL_y,haL,ha,hlen,hhd,
                  Or.inl ⟨hoL,(Exchange.pieces _ _).2.trans hR_eq⟩⟩
            · have hL_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswL
              by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                  Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
              · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                subst hevR
                obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswapR
                exact hB4bNK ⟨m,i,trIdx,qp,jR,j',bR,branch _ _,hq,hdeepL_y,haR,ha,hlen,hhd,
                  Or.inr ⟨hoR,(Exchange.pieces _ _).1.trans hL_eq⟩⟩
              · have hR_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                exact hB4cNK ⟨j',branch _ _,m,i,trIdx,qp,ha,Or.inl hle',
                  by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                     exact ⟨hlen,hhd,(Exchange.pieces _ _).1.trans hL_eq,(Exchange.pieces _ _).2.trans hR_eq⟩⟩
          · -- `(φL, preHit dR)`
            obtain ⟨jR,_,haR,_,_⟩ := hdeep_src _ kR dR hdeepR hoR hhR_R
            have hoR_y := ho_lift _ kR hdeepR_y hoR
            by_cases hswL : ∃ jL evL, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jL m evL ∧
                Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
            · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
              have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
              subst hevL
              obtain ⟨bL,haL,hoL,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswapL
              exact hB4aNK ⟨m,i,trIdx,qp,hq,hdeepL_y,⟨jL,bL,haL,hoL⟩,⟨jR,kR,haR,hoR_y⟩⟩
            · have hL_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswL
              exact hB4bNK ⟨m,i,trIdx,qp,jR,j',kR,branch _ dR,hq,hdeepL_y,haR,ha,hlen,hhd,
                Or.inr ⟨hoR_y,(Exchange.pieces _ dR).1.trans hL_eq⟩⟩
          · -- `(preHit dL, φR)`
            obtain ⟨jL,_,haL,_,_⟩ := hdeep_src _ kL dL hdeepL hoL hhR_L
            have hoL_y := ho_lift _ kL hdeepL_y hoL
            by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
            · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
              have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
              subst hevR
              obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswapR
              exact hB4aNK ⟨m,i,trIdx,qp,hq,hdeepL_y,⟨jL,kL,haL,hoL_y⟩,⟨jR,bR,haR,hoR⟩⟩
            · have hR_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
              exact hB4bNK ⟨m,i,trIdx,qp,jL,j',kL,branch dL _,hq,hdeepL_y,haL,ha,hlen,hhd,
                Or.inl ⟨hoL_y,(Exchange.pieces dL _).2.trans hR_eq⟩⟩
        · -- Earlier payment `m' < m` disclosed `branch dL dR`: contradicts `swapCoins_inj_all`!
          obtain ⟨idx',hidx'⟩ := Option.ne_none_iff_exists'.mp hreq'
          have hinjm' : Function.Injective (y0.1 m') := fun s₁ s₂ heq => by
            by_contra hns; exact hB1NK ⟨m',m',s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
          have hmatch' : (runPaymentNK U e (reqOf family arith idx') start (y0.1 m')).1 = (tr0 y0 0).payOut m' := by
            rw [hout_all m' idx' hidx']
            have hira' : IsRealArithNK e (statement (family idx')) (toCoeffTraceNK (vt idx')).1 (actOf idx') (arith idx') :=
              ⟨(hreal.masked idx').validPay.normal_trace, harith idx'⟩
            exact (realArithNK_matches_report8NK U e (statement (family idx')) (D idx') (toCoeffTraceNK (vt idx'))
              (actOf idx') (arith idx') hira' (hreal.rowsValid idx') start (y0.1 m') hinjm' all
              (deepClearNK_start e (y0.1 m'))).trans (report8NK_eq_of_w8_eq (congrFun hw8 idx').symm (y0.1 m'))
          rw [← hmatch'] at hrel
          obtain ⟨ho_m',_,_⟩ := released_origin2_or_branch hinjm' all (deepClearNK_start e (y0.1 m')) hrel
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
                by_cases hsw : ∃ j_sw ev_sw, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 j_sw m ev_sw ∧ Online.slot ev_sw = s₁
                · obtain ⟨j_sw,ev_sw,hswap,rfl⟩ := hsw
                  rw [swapCoinsNK_word_of_swap U e family w8 t0 (lkOf U e family arith) (leafKeyContractNK U e family arith w8 t0 all) hB1NK hswap] at heq
                  obtain ⟨b_sw,ha_sw,ho_sw,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hB1NK hswap
                  obtain ⟨i₂,t₂,u₂,heq2,hnd2⟩ := hswap.choose_spec.choose_spec.2.2.2.2.1
                  subst heq2
                  have hst_sw : (tr0 y0 0).askStore j_sw b_sw = none := by
                    obtain ⟨b'',_,ha'',hs'',_⟩ := hswap
                    obtain rfl := Option.some.inj (ha_sw.symm.trans ha''); exact hs''
                  exact hB4dNK ⟨j_sw,b_sw,m,i₂,t₂,u₂,m',s₂,ha_sw,hst_sw,⟨i₂,t₂,u₂,rfl,hnd2⟩,ho_sw,heq⟩
                · rw [swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hsw] at heq
                  exact hB1NK ⟨m,m',s₁,s₂,fun h => hne_mm' (Prod.mk.inj h).1,heq⟩
              rcases hbr with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,rfl⟩
              · exact hno_phi _ _ hL_m'
              · exact hno_phi _ _ hL_m'
              · exact hno_phi _ _ hR_m'
          · obtain ⟨_,_,_,_,hne52,_⟩ := ho_m'.1; exact hne52 hlen hhd

theorem traceIdealNK_payStore_le_askStore {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsForNK n r) (pDone : ℕ) :
    ∀ (m : Fin n) (j : Fin r) (k : Bytes) (d : Digest),
      (traceIdealNK R e a w8 t h0 y pDone).payReq m ≠ none →
      (traceIdealNK R e a w8 t h0 y pDone).askKey j ≠ none →
      pDone + m.val < (traceIdealNK R e a w8 t h0 y pDone).askPay j →
      k ∈ R → (traceIdealNK R e a w8 t h0 y pDone).payStore m k = some d →
      (traceIdealNK R e a w8 t h0 y pDone).askStore j k = some d := by
  induction t generalizing h0 pDone with
  | done v => intro m _ _ _ hm; exact False.elim (hm rfl)
  | ask b k ih =>
    intro m j key d hm hj hlt hmem hps
    refine Fin.cases ?_ ?_ j hj hlt
    · intro _ hlt0
      have h0 : (traceIdealNK R e a w8 (.ask b k) h0 y pDone).askPay 0 = pDone := rfl
      rw [h0] at hlt0; omega
    · intro j' hj' hlt'
      exact ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
        m j' key d hm hj' hlt' hmem hps
  | pay i k ih =>
    let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    intro m j key d hm hj hlt hmem hps
    refine Fin.cases ?_ ?_ m hm hlt hps
    · intro _ _ hps0
      exact (traceIdealNK_mono R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).1
        j hj key hmem d (publish_mono h0 o key d hps0)
    · intro m' hm' hlt' hps'
      have hlt'' : (pDone + 1) + m'.val <
          (traceIdealNK R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).askPay j := by
        have heq : (traceIdealNK R e a w8 (.pay i k) h0 y pDone).askPay j =
            (traceIdealNK R e a w8 (k (serialise o)) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1)).askPay j := rfl
        rw [← heq]; simp only [Fin.val_succ] at hlt'; omega
      exact ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) m' j key d hm' hj hlt'' hmem hps'

theorem traceIdealNK_payOut_eq {I V : Type} {n r : ℕ} (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i))
    (t : Client I V n r) (h0 : Store) (y : CoinsForNK n r) (pDone : ℕ) :
    ∀ (m : Fin n) (idx : I), (traceIdealNK R e a w8 t h0 y pDone).payReq m = some idx →
      (traceIdealNK R e a w8 t h0 y pDone).payOut m =
      report8NK e (renderPaymentNK e (a idx)) (w8 idx).D (w8 idx).vt (w8 idx).f (y.1 m) := by
  induction t generalizing h0 pDone with
  | done v => intro _ _ h; simp only [traceIdealNK] at h; cases h
  | ask b k ih =>
    exact ih (response R h0 b (y.2 0)) (save R h0 b (y.2 0)) (y.1,Fin.tail y.2) pDone
  | pay i k ih =>
    intro m idx hreq
    refine Fin.cases ?_ ?_ m hreq
    · intro h0
      simp only [traceIdealNK,Fin.cons_zero] at h0 ⊢
      obtain rfl := Option.some.inj h0; rfl
    · intro m' hm'
      let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
      exact ih (serialise o) (publish h0 o) (Fin.tail y.1,y.2) (pDone + 1) m' idx hm'


end CoupledStepSec

#print axioms released_no_origin2_later
#print axioms realStoreInv_deepClearNK

end V2.NKWallet.Join.CoupledStepNK
