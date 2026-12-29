import nkwallet.join.CoupledStepNK

/-!
# NK Coupled Step Induction and Frontier Coupling (`CoupledExecNK`)
-/

noncomputable section
namespace V2.NKWallet.Join.CoupledExecNK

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
open V2.NKWallet.Join.MatchRealNK V2.NKWallet.Join.CoupledInvNK V2.NKWallet.Join.CoupledStepNK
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

private theorem wonAttemptNK_unique (e : Fin orderF ≃ F) (x : AllWords) {i₁ i₂ : Fin 8}
    (h₁ : wonAttemptNK e x i₁) (h₂ : wonAttemptNK e x i₂) : i₁ = i₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hno := (h₂.1.2 i₁ hlt).2
    rw [h₁.2] at hno; cases hno
  · have hno := (h₁.1.2 i₂ hgt).2
    rw [h₂.2] at hno; cases hno

section CoupledExecSec
variable {I V : Type} {n0 r0 : ℕ} (U : Finset Bytes) (e : Fin orderF ≃ F)
  (family : I → PublicPayment)
  (D : I → Geometry M F G)
  (vt : ∀ i, V2.ZK5.Honest.ValidTrace (baseNK (statement (family i)).statement (D i)))
  (arith : I → Online.Arithmetic)
  (w8 : ∀ i, Witness8NK (statement (family i)))
  (actOf : ∀ _ : I, ActiveFnNK)
  (t0 : Client I V n0 r0)
  (hdeep : ∀ idx {x₁ x₂ : AllWords}, deepAgreeNK e x₁ x₂ →
    report8NK e (renderPaymentNK e (statement (family idx))) (D idx) (toCoeffTraceNK (vt idx))
      (realFamilyNK e (statement (family idx)) (D idx) (actOf idx)) x₁ =
    report8NK e (renderPaymentNK e (statement (family idx))) (D idx) (toCoeffTraceNK (vt idx))
      (realFamilyNK e (statement (family idx)) (D idx) (actOf idx)) x₂)

local notation "tr0" => traceIdealNK U e (statement ∘ family) w8 t0 start
local notation "φ0" => swapCoinsNK U e family w8 t0 (lkOf U e family arith)

theorem coupled_ask_step (all : TrialHash.complete U)
    {y0 : CoinsForNK n0 r0} (hg : GoodIdealNK U e family w8 t0 y0)
    {pDone : ℕ} {hR hI : Store}
    (hinv : RealStoreInvNK U e family arith w8 t0 y0 pDone hR hI)
    {j0 : Fin r0} {b : Bytes}
    (hj0_ak : (tr0 y0 0).askKey j0 = some b)
    (hj0_as : (tr0 y0 0).askStore j0 = hI)
    (hj0_ap : (tr0 y0 0).askPay j0 = pDone) :
    response U hR b ((φ0 y0).2 j0) = response U hI b (y0.2 j0) ∧
    RealStoreInvNK U e family arith w8 t0 y0 pDone (save U hR b ((φ0 y0).2 j0)) (save U hI b (y0.2 j0)) := by
    have hresp_eq : response U hR b ((φ0 y0).2 j0) = response U hI b (y0.2 j0) := by
      unfold Deferred.response
      by_cases hbU : b ∈ U
      · rw [ite_eq_left hbU,ite_eq_left hbU]
        cases hhI : hI b with
        | some d =>
          rw [hinv.1 b d hhI,Option.getD_some,Option.getD_some]
        | none =>
          rw [Option.getD_none]
          cases hhR : hR b with
          | none =>
            rw [Option.getD_none]
            apply swapCoinsNK_ask_of_not_swap
            rintro ⟨m,ev,hsw⟩
            obtain ⟨b',idx,ha',_,hlt_p,hreq_m,hdl_m,hlk_m⟩ := hsw
            obtain rfl := Option.some.inj (hj0_ak.symm.trans ha')
            rw [hj0_ap] at hlt_p
            have hps_none : (tr0 y0 0).payStore m b = none := by
              cases hps : (tr0 y0 0).payStore m b with
              | none => rfl
              | some d =>
                have has_d := traceIdealNK_payStore_le_askStore U e (statement ∘ family) w8 t0 start y0 0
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
            · have hsw : IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 j0 m ev :=
                ⟨b,idx,hj0_ak,by rw [hj0_as]; exact hhI,by rw [hj0_ap]; exact hlt_p,hreq_m,hdl_m,hlk_m⟩
              exact swapCoinsNK_word_of_swap U e family w8 t0 (lkOf U e family arith) (leafKeyContractNK U e family arith w8 t0 all) hg.1 hsw
            · -- Non-deep extra entry hit by external query `j0`: impossible by `GoodIdeal`!
              have hB2NK := hg.2.1; have hB3NK := hg.2.2.1; have hB4bNK := hg.2.2.2.2.1; have hB4cNK := hg.2.2.2.2.2.1
              have hagr_m := swapCoinsNK_deepAgreeNK U e family w8 t0 (lkOf U e family arith) (y := y0) m
              have hinj_m : Function.Injective ((φ0 y0).1 m) :=
                fun s₁ s₂ heq => (Prod.mk.inj (swapCoinsNK_inj_all U e family w8 t0 (lkOf U e family arith) (leafKeyContractNK U e family arith w8 t0 all) hg m m s₁ s₂ heq)).2
              rcases hshape with ho_m | ⟨i,trIdx,qp,rfl,hq,hdeepL,dL,dR,rfl,hd⟩
              · rcases ev with ⟨⟨i,trIdx⟩,v⟩ | ⟨i,kIdx⟩
                · obtain ⟨av,rfl⟩ := vertex.surjective v
                  rcases av with u | qp
                  · have hfr : isFrontierLeafNK e (y0.1 m) i trIdx u := by
                      by_contra hnf; exact hnd_m ⟨i,trIdx,u,rfl,hnf⟩
                    have hnop : ¬ isOpenedLeafNK e (y0.1 m) i trIdx u := by
                      rintro ⟨hwon_i,q_w,hq_w,ln,hln,hloc⟩
                      exact hndisc i q_w hwon_i hq_w ⟨rfl,ln,hln,0,by simp only [vertex_inl_val,Fin.val_zero,pow_zero,Nat.div_one,hloc]; omega⟩
                    have ho_y : origin2 (y0.1 m) b (treeAt i trIdx (vertex (.inl u))) := by
                      simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho_m ⊢
                      exact ⟨ho_m.1,ho_m.2.trans (hagr_m _ (fun ev₀ ⟨i₀,t₀,u₀,heq,_⟩ hs => by
                        subst heq; exact slot_ne_salt (i₀,t₀) (i,trIdx) (vertex (.inl u₀)) u hs)).symm⟩
                    exact False.elim (hB2NK ⟨j0,b,m,i,trIdx,u,hj0_ak,hfr,Or.inr hnop,ho_y⟩)
                  · have hndp : ¬ isDisclosedParentNK e (y0.1 m) i trIdx qp := by
                      rintro ⟨hwon_i,q_w,hq_w,hd_p⟩
                      exact hndisc i q_w hwon_i hq_w hd_p
                    simp only [origin2,Equiv.symm_apply_apply] at ho_m
                    by_cases hdeepL : isDeepLeafNK e (y0.1 m) (treeAt i trIdx (Forest.left qp))
                    · have hq : N / 2 - 1 ≤ qp.val := by
                        obtain ⟨_,_,u,heq,_⟩ := hdeepL
                        exact (left_is_leaf_iff qp).mp ⟨u,(Prod.mk.inj (Sum.inl.inj heq)).2⟩
                      by_cases hswL : ∃ jL evL, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jL m evL ∧
                          Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
                      · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
                        have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
                        subst hevL
                        obtain ⟨bL,haL,hoL,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapL
                        by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                            Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                        · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                          have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                          subst hevR
                          obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapR
                          exact False.elim (hg.2.2.2.1 ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩)
                        · have hR_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                          exact False.elim (hB4bNK ⟨m,i,trIdx,qp,jL,j0,bL,b,hq,hdeepL,haL,hj0_ak,ho_m.1,ho_m.2.1,
                            Or.inl ⟨hoL,ho_m.2.2.2.trans hR_eq⟩⟩)
                      · have hL_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswL
                        by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                            Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                        · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                          have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                          subst hevR
                          obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapR
                          exact False.elim (hB4bNK ⟨m,i,trIdx,qp,jR,j0,bR,b,hq,hdeepL,haR,hj0_ak,ho_m.1,ho_m.2.1,
                            Or.inr ⟨hoR,ho_m.2.2.1.trans hL_eq⟩⟩)
                        · have hR_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                          exact False.elim (hB4cNK ⟨j0,b,m,i,trIdx,qp,hj0_ak,Or.inr hndp,
                            by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                               exact ⟨ho_m.1,ho_m.2.1,ho_m.2.2.1.trans hL_eq,ho_m.2.2.2.trans hR_eq⟩⟩)
                    · have hdeepR : ¬ isDeepLeafNK e (y0.1 m) (treeAt i trIdx (Forest.right qp)) :=
                        fun hR => hdeepL ((left_right_deep_iff_NK e (y0.1 m) i trIdx qp).mpr hR)
                      have hL_eq := (hagr_m (Online.slot (treeAt i trIdx (Forest.left qp))) (fun ev₀ hd₀ hs => hdeepL (Online.distinct hs ▸ hd₀))).symm
                      have hR_eq := (hagr_m (Online.slot (treeAt i trIdx (Forest.right qp))) (fun ev₀ hd₀ hs => hdeepR (Online.distinct hs ▸ hd₀))).symm
                      exact False.elim (hB4cNK ⟨j0,b,m,i,trIdx,qp,hj0_ak,Or.inr hndp,
                        by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                           exact ⟨ho_m.1,ho_m.2.1,ho_m.2.2.1.trans hL_eq,ho_m.2.2.2.trans hR_eq⟩⟩)
                · have hnw : ¬ wonAttemptNK e (y0.1 m) i := by
                    intro hwon_i
                    obtain ⟨⟨_,hscan,_,_⟩,_,_,_⟩ := (publishes12NK e node _ _).mp hwon_i.2
                    obtain ⟨q_w,hq_w⟩ := Option.ne_none_iff_exists'.mp hscan
                    exact hndisc i q_w hwon_i hq_w rfl
                  have ho_y : marked2 (y0.1 m) b i kIdx := by
                    obtain ⟨⟨o,p,hp,hext,h66,hdig,hrest⟩,⟨o₂,p₂,hp₂,hext₂,hdig₂⟩⟩ := ho_m
                    have hnd₂ : ¬ isDeepLeafNK e (y0.1 m) p₂ := by
                      rcases hp₂ with rfl | ⟨j,rfl⟩
                      · exact root_not_deepLeafNK e (y0.1 m) i 0
                      · exact readAt_not_deepLeafNK e (y0.1 m) i j
                    obtain ⟨_,hoff⟩ := classes o o₂ b.length hext hext₂
                    have hp_eq : p = p₂ := Online.distinct (hinj_m (hdig.symm.trans ((congrArg (digest b) hoff).trans hdig₂)))
                    subst hp_eq
                    have hslot_eq := (hagr_m (Online.slot p) (fun ev₀ hd₀ hs => hnd₂ (Online.distinct hs ▸ hd₀))).symm
                    exact ⟨⟨o,p,hp,hext,h66,hdig.trans hslot_eq,hrest⟩,⟨o₂,p,hp₂,hext₂,hdig₂.trans hslot_eq⟩⟩
                  exact False.elim (hB3NK ⟨j0,b,m,i,kIdx,hj0_ak,hal_m,Or.inr hnw,ho_y⟩)
              · -- Deep branch shape hit by external query `j0`: impossible by `¬ B4a, ¬ B4b, ¬ B4c`!
                have hndp : ¬ isDisclosedParentNK e (y0.1 m) i trIdx qp := by
                  rintro ⟨hwon_i,q_w,hq_w,hd_p⟩
                  exact hndisc i q_w hwon_i hq_w hd_p
                have hlen : (branch dL dR).length = 66 := by simp [branch,octets]
                have hhd : (branch dL dR).head? = some 0x52 := rfl
                rcases hd with ⟨rfl,rfl | ⟨jR,bR,haR,_,hoR,_⟩⟩ | ⟨rfl,rfl | ⟨jL,bL,haL,_,hoL,_⟩⟩
                · by_cases hswL : ∃ jL evL, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jL m evL ∧
                      Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
                  · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
                    have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
                    subst hevL
                    obtain ⟨bL,haL,hoL,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapL
                    by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                        Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                    · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                      have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                      subst hevR
                      obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapR
                      exact False.elim (hg.2.2.2.1 ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩)
                    · have hR_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                      exact False.elim (hB4bNK ⟨m,i,trIdx,qp,jL,j0,bL,branch _ _,hq,hdeepL,haL,hj0_ak,hlen,hhd,
                        Or.inl ⟨hoL,(Exchange.pieces _ _).2.trans hR_eq⟩⟩)
                  · have hL_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswL
                    by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                        Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                    · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                      have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                      subst hevR
                      obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapR
                      exact False.elim (hB4bNK ⟨m,i,trIdx,qp,jR,j0,bR,branch _ _,hq,hdeepL,haR,hj0_ak,hlen,hhd,
                        Or.inr ⟨hoR,(Exchange.pieces _ _).1.trans hL_eq⟩⟩)
                    · have hR_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                      exact False.elim (hB4cNK ⟨j0,branch _ _,m,i,trIdx,qp,hj0_ak,Or.inr hndp,
                        by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                           exact ⟨hlen,hhd,(Exchange.pieces _ _).1.trans hL_eq,(Exchange.pieces _ _).2.trans hR_eq⟩⟩)
                · by_cases hswL : ∃ jL evL, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jL m evL ∧
                      Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
                  · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
                    have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
                    subst hevL
                    obtain ⟨bL,haL,hoL,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapL
                    exact False.elim (hg.2.2.2.1 ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩)
                  · have hL_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswL
                    exact False.elim (hB4bNK ⟨m,i,trIdx,qp,jR,j0,bR,branch _ dR,hq,hdeepL,haR,hj0_ak,hlen,hhd,
                      Or.inr ⟨hoR,(Exchange.pieces _ dR).1.trans hL_eq⟩⟩)
                · by_cases hswL : ∃ jL evL, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jL m evL ∧
                      Online.slot evL = Online.slot (treeAt i trIdx (Forest.left qp))
                  · obtain ⟨jL,evL,hswapL,hslotL⟩ := hswL
                    have hevL : evL = treeAt i trIdx (Forest.left qp) := Online.distinct hslotL
                    subst hevL
                    obtain ⟨bL,haL,hoL,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapL
                    by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                        Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                    · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                      have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                      subst hevR
                      obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapR
                      exact False.elim (hg.2.2.2.1 ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩)
                    · have hR_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                      exact False.elim (hB4bNK ⟨m,i,trIdx,qp,jL,j0,bL,branch _ _,hq,hdeepL,haL,hj0_ak,hlen,hhd,
                        Or.inl ⟨hoL,(Exchange.pieces _ _).2.trans hR_eq⟩⟩)
                  · have hL_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswL
                    by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                        Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                    · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                      have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                      subst hevR
                      obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapR
                      exact False.elim (hB4bNK ⟨m,i,trIdx,qp,jR,j0,bR,branch _ _,hq,hdeepL,haR,hj0_ak,hlen,hhd,
                        Or.inr ⟨hoR,(Exchange.pieces _ _).1.trans hL_eq⟩⟩)
                    · have hR_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                      exact False.elim (hB4cNK ⟨j0,branch _ _,m,i,trIdx,qp,hj0_ak,Or.inr hndp,
                        by simp only [origin2,treeAt,Equiv.symm_apply_apply]
                           exact ⟨hlen,hhd,(Exchange.pieces _ _).1.trans hL_eq,(Exchange.pieces _ _).2.trans hR_eq⟩⟩)
                · by_cases hswR : ∃ jR evR, IsSwapNK U e family w8 t0 (lkOf U e family arith) y0 jR m evR ∧
                      Online.slot evR = Online.slot (treeAt i trIdx (Forest.right qp))
                  · obtain ⟨jR,evR,hswapR,hslotR⟩ := hswR
                    have hevR : evR = treeAt i trIdx (Forest.right qp) := Online.distinct hslotR
                    subst hevR
                    obtain ⟨bR,haR,hoR,_⟩ := isSwapNK_origin2 U e family arith w8 t0 all hg.1 hswapR
                    exact False.elim (hg.2.2.2.1 ⟨m,i,trIdx,qp,hq,hdeepL,⟨jL,bL,haL,hoL⟩,⟨jR,bR,haR,hoR⟩⟩)
                  · have hR_eq := swapCoinsNK_word_of_not_swap U e family w8 t0 (lkOf U e family arith) hswR
                    exact False.elim (hB4bNK ⟨m,i,trIdx,qp,jL,j0,bL,branch dL _,hq,hdeepL,haL,hj0_ak,hlen,hhd,
                      Or.inl ⟨hoL,(Exchange.pieces dL _).2.trans hR_eq⟩⟩)
      · rw [ite_eq_right hbU,ite_eq_right hbU]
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
                exact (leafKeyOfNK_origin2 U e (reqOf family arith idx) (y0.1 m) hinjm all i trIdx u hlk).2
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
    have hinv' : RealStoreInvNK U e family arith w8 t0 y0 pDone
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
            exact all b (leafKeyOfNK_origin2 U e (reqOf family arith idx) (y0.1 m) hinjm all i trIdx u hlk).2
          exact save_mono U hR b ((φ0 y0).2 j0) b _ hmem hprev
        · rw [save,Function.update_of_ne hkb]; exact hprev
    exact ⟨hresp_eq,hinv'⟩

/-- Store-invariant preservation for a single `.pay` step, parametrized by an opaque `zRun : Log × Store`
so the kernel never unfolds `replaySlots`. -/
theorem coupled_pay_inv (all : TrialHash.complete U)
    (hreal : RealWitnessesNK e family D vt actOf arith)
    (harith : ∀ idx, arith idx = realArithNK e (statement (family idx)) (coeffWitness (vt idx).1) (actOf idx))
    (hw8 : w8 = witness8OfNK e family D vt actOf (witness8OfNK_of_real e family D vt actOf arith hreal))
    {y0 : CoinsForNK n0 r0} (hg : GoodIdealNK U e family w8 t0 y0)
    (hout_all : ∀ m' : Fin n0, ∀ idx', (tr0 y0 0).payReq m' = some idx' →
      (tr0 y0 0).payOut m' = report8NK e (renderPaymentNK e (statement (family idx')))
        (w8 idx').D (w8 idx').vt (w8 idx').f (y0.1 m'))
    {m0 : Fin n0} {idx : I} {hR hI : Store}
    (hinv : RealStoreInvNK U e family arith w8 t0 y0 m0.val hR hI)
    (hm0_pr : (tr0 y0 0).payReq m0 = some idx)
    (hm0_ps : (tr0 y0 0).payStore m0 = hI)
    (hdc : deepClearNK e ((φ0 y0).1 m0) hR)
    (hinj_phi : Function.Injective ((φ0 y0).1 m0))
    (hinjy : Function.Injective (y0.1 m0))
    (hagr_m : deepAgreeNK e (y0.1 m0) ((φ0 y0).1 m0))
    {oI : Outcome}
    (hout_eq : (runPaymentNK U e (reqOf family arith idx) hR ((φ0 y0).1 m0)).1 = oI)
    (zRun : Log × Store)
    (hrep : nonDeepLabelsNK e (coinsAt e ((φ0 y0).1 m0)) ((φ0 y0).1 m0) zRun.1 (8 * widthAttempt) ∧
      activeLoggedNK e (coinsAt e ((φ0 y0).1 m0)) zRun.1 (8 * widthAttempt) ∧
      deepKeyOKNK e ((φ0 y0).1 m0) hR zRun.1 (8 * widthAttempt) ∧
      storeMatch hR zRun.2 zRun.1 (8 * widthAttempt) ∧
      replayRecordNK e (reqOf family arith idx) (coinsAt e ((φ0 y0).1 m0)) ((φ0 y0).1 m0) hR zRun.1 (8 * widthAttempt))
    (hlk_all : ∀ i trIdx u, leafKeyOfNK U e (reqOf family arith idx) (y0.1 m0) (treeAt i trIdx (vertex (.inl u))) =
      (zRun.1 (treeAt i trIdx (vertex (.inl u)))).map Prod.fst)
    (hrun_eq : runPaymentNK U e (reqOf family arith idx) hR ((φ0 y0).1 m0) = (finish12 e (coinsAt e ((φ0 y0).1 m0)) zRun.1,zRun.2)) :
    RealStoreInvNK U e family arith w8 t0 y0 (m0.val + 1) zRun.2 (publish hI oI) := by
      refine ⟨?_,?_,?_⟩
      · intro key d hp_eq
        rcases publish_mem hI oI key d hp_eq with hhI | ⟨hhI,ev,hrel⟩
        · exact hrep.2.2.2.1.1 key d (hinv.1 key d hhI)
        · rw [← hout_eq,hrun_eq] at hrel
          have hl_ev : zRun.1 ev = some (key,d) := by
            dsimp only at hrel; unfold finish12 at hrel
            split_ifs at hrel with hwin
            · unfold conclude at hrel
              cases hq : chooseSet (challenges (replies zRun.1 hwin.choose)).1.2 with
              | none => rw [hq] at hrel; cases hrel
              | some q =>
                rw [hq] at hrel; change release zRun.1 hwin.choose q ev = some (key,d) at hrel
                unfold release at hrel
                by_cases hd : disclose hwin.choose q ev
                · rw [ite_eq_left hd] at hrel; exact hrel
                · rw [ite_eq_right hd] at hrel; cases hrel
            · cases hrel
            · cases hrel
            · cases hrel
          cases hhR : hR key with
          | some d' =>
            have hrel_run : released (runPaymentNK U e (reqOf family arith idx) hR ((φ0 y0).1 m0)).1 ev = some (key,d) := by
              rw [hrun_eq]; exact hrel
            obtain ⟨ho_ev,hnd_ev,_⟩ := released_origin2_or_branch hinj_phi all hdc hrel_run
            have hact_ev : attemptLiveNK e ((φ0 y0).1 m0) (attemptOf ev) := by
              have hrec_ev := hrep.2.2.2.2.2 ev (order ev).isLt
              rw [hl_ev] at hrec_ev; dsimp only at hrec_ev
              cases hu : nextNK e (reqOf family arith idx) (coinsAt e ((φ0 y0).1 m0))
                  (fun j' => if time j' < time ev then zRun.1 j' else none) ev with
              | none => rw [hu] at hrec_ev; cases hrec_ev
              | some b =>
                have hlive := nextNK_some_live12 e (reqOf family arith idx) (coinsAt e ((φ0 y0).1 m0)) _ ev hu
                have hold_pre : nonDeepLabelsNK e (coinsAt e ((φ0 y0).1 m0)) ((φ0 y0).1 m0)
                    (fun j' => if time j' < time ev then zRun.1 j' else none) (time ev) := by
                  intro j' hlt' ha' hnd'
                  have ha_full : activeNK e (coinsAt e ((φ0 y0).1 m0)) zRun.1 j' :=
                    stableNK e (coinsAt e ((φ0 y0).1 m0)) zRun.1 (fun j' => if time j' < time ev then zRun.1 j' else none)
                      j' (fun z hz => (ite_eq_left (hz.trans hlt')).symm) ha'
                  have h1 := hrep.1 j' (hlt'.trans (order ev).isLt) ha_full hnd'
                  simpa [answer,ite_eq_left hlt'] using h1
                exact live12_imp_attemptLiveNKNK e ((φ0 y0).1 m0) _ ev hold_pre (attemptOf ev) le_rfl hlive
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
              unfold Online.publish
              rw [show (hI key).isSome = false by simp [hhI],ite_eq_right Bool.false_ne_true,
                dite_eq_left ⟨d,ev,hrel⟩]
              exact nofun
            exact hpub hpub_none
          have hndisc : ∀ i_w q_w, wonAttemptNK e (y0.1 m0) i_w →
              chooseSet ((byQuery (y0.1 m0)).1 i_w).2.2.1.2 = some q_w → ¬ disclose i_w q_w ev := by
            intro i_w q_w hwon_w hq_w hdisc
            apply hndisc_o
            rw [← hout_eq,hrun_eq]
            dsimp only; unfold finish12
            have hwon_phi := (deepAgreeNK_wonAttemptNK hagr_m i_w).mp hwon_w
            have hi_spec := (verdict12_some_iff e ((φ0 y0).1 m0) zRun.1 hrep.1 i_w).mpr hwon_phi
            have hex : ∃ i, live12 e (coinsAt e ((φ0 y0).1 m0)) zRun.1 i ∧
                verdict12 e zRun.1 i = Sum.inr (some (challenges (replies zRun.1 i))) := ⟨i_w,hi_spec⟩
            rw [dite_eq_left hex]
            have hch_eq : hex.choose = i_w := by
              have hwon_c := (verdict12_some_iff e ((φ0 y0).1 m0) zRun.1 hrep.1 hex.choose).mp hex.choose_spec
              exact wonAttemptNK_unique e ((φ0 y0).1 m0) hwon_c hwon_phi
            rw [hch_eq]
            unfold conclude
            have hcirc : circles e (challenges (replies zRun.1 i_w)).1.1 ≠ none :=
              by simpa [V2.ZK5.Honest.Trial.model, V2.ZK5.Concrete.attempt] using ((publishes12NK e node _ _).mp hi_spec.2).1.1
            have hal := alignedWhenLive_nonDeepNK e ((φ0 y0).1 m0) (coinsAt e ((φ0 y0).1 m0)) zRun.1 hrep.1 i_w hi_spec.1
            have hscan : chooseSet (challenges (replies zRun.1 i_w)).1.2 = some q_w := by
              have hch : challenges (fun k => (φ0 y0).1 m0 (hashAt (i_w,k))) = ((byQuery ((φ0 y0).1 m0)).1 i_w).2.2 := rfl
              rw [(fields e (replies zRun.1 i_w) _ hal hcirc).2,hch,← deepAgreeNK_byQuery_fst hagr_m,hq_w]
            rw [hscan]
            change release zRun.1 i_w q_w ev = some (key,d)
            rw [release,ite_eq_left hdisc,hl_ev]
          have hal_ev : attemptLiveNK e (y0.1 m0) (attemptOf ev) := by
            have hrec_ev := hrep.2.2.2.2.2 ev hlt_ev
            rw [hl_ev] at hrec_ev; dsimp only at hrec_ev
            cases hu : nextNK e (reqOf family arith idx) (coinsAt e ((φ0 y0).1 m0))
                (fun j' => if time j' < time ev then zRun.1 j' else none) ev with
            | none => rw [hu] at hrec_ev; cases hrec_ev
            | some b =>
              have hlive := nextNK_some_live12 e (reqOf family arith idx) (coinsAt e ((φ0 y0).1 m0)) _ ev hu
              have hold_pre : nonDeepLabelsNK e (coinsAt e ((φ0 y0).1 m0)) ((φ0 y0).1 m0)
                  (fun j' => if time j' < time ev then zRun.1 j' else none) (time ev) := by
                intro j' hlt' ha' hnd'
                have ha_full : activeNK e (coinsAt e ((φ0 y0).1 m0)) zRun.1 j' :=
                  stableNK e (coinsAt e ((φ0 y0).1 m0)) zRun.1 (fun j' => if time j' < time ev then zRun.1 j' else none)
                    j' (fun z hz => (ite_eq_left (hz.trans hlt')).symm) ha'
                simpa [answer,ite_eq_left hlt'] using hrep.1 j' (hlt'.trans hlt_ev) ha_full hnd'
              exact (deepAgreeNK_attemptLiveNK hagr_m _).mpr
                (live12_imp_attemptLiveNKNK e ((φ0 y0).1 m0) _ ev hold_pre (attemptOf ev) le_rfl hlive)
          refine ⟨m0,idx,ev,Nat.lt_succ_self m0.val,hm0_pr,?_⟩
          by_cases hdl_y : isDeepLeafNK e (y0.1 m0) ev
          · left
            have hdl_phi := (deepAgreeNK_isDeepLeafNK hagr_m ev).mp hdl_y
            obtain ⟨i,trIdx,u,rfl,hnd⟩ := hdl_y
            have hlk : leafKeyOfNK U e (reqOf family arith idx) (y0.1 m0) (treeAt i trIdx (vertex (.inl u))) = some key := by
              rw [hlk_all i trIdx u,hl_ev]; rfl
            rcases hrep.2.2.1 _ key d hlt_ev hl_ev with ⟨_,_,hdv⟩ | ⟨hb,_⟩
            · have hd_eq : d = (φ0 y0).1 m0 (Online.slot (treeAt i trIdx (vertex (.inl u)))) := by
                have := hdv hdl_phi; rw [hhR,Option.getD_none] at this; exact this
              exact ⟨⟨i,trIdx,u,rfl,hnd⟩,hlk,hd_eq⟩
            · obtain ⟨i',t',q',heq,_⟩ := hb
              cases (vertex.injective (Prod.mk.inj (Sum.inl.inj heq)).2)
          · right
            have hnd_phi := (deepAgreeNK_isDeepLeafNK hagr_m ev).not.mp hdl_y
            rcases hrep.2.2.1 ev key d hlt_ev hl_ev with ⟨ho,hndv,_⟩ | ⟨hb,hv⟩
            · exact ⟨hdl_y,hndisc,hal_ev,hndv hnd_phi,Or.inl ho⟩
            · obtain ⟨i,trIdx,qp,rfl,hq,hdeepL_phi,dL,dR,rfl,hd⟩ := hb
              have hdeepL_y := (deepAgreeNK_isDeepLeafNK hagr_m _).mpr hdeepL_phi
              have hdeepR_y := (left_right_deep_iff_NK e (y0.1 m0) i trIdx qp).mp hdeepL_y
              have hdeepR_phi := (left_right_deep_iff_NK e ((φ0 y0).1 m0) i trIdx qp).mp hdeepL_phi
              have hmem_m0 := (traceIdealNK_store_mem U e (statement ∘ family) w8 t0 start y0 0).2 m0 (by rw [hm0_pr]; exact nofun)
              have hpre_src : ∀ (v : Vertex) (k' : Bytes) (d' : Digest),
                  isDeepLeafNK e (y0.1 m0) (treeAt i trIdx v) →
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
                  exact False.elim (extra_no_origin2_later U e family arith w8 t0 all hg (hinv.2.1 k' d' hhI' hhR') le_rfl ho')
                | some d'' =>
                  have hd_eq : d'' = d' := Option.some.inj ((hinv.1 k' d'' (hm0_ps ▸ hhI')).symm.trans hhR')
                  subst hd_eq
                  rcases hmem_m0 k' (all k' hcap') d'' hhI' with hst | ⟨j',_,ha',hs',hd'⟩ | ⟨m',hlt',hreq',ev',hrel'⟩
                  · cases hst
                  · exact ⟨j',ha',hs',ho_y',hd'.symm⟩
                  · obtain ⟨idx',hidx'⟩ := Option.ne_none_iff_exists'.mp hreq'
                    exact False.elim (released_no_origin2_later U e family D vt arith w8 actOf t0 all hreal harith hw8 hg hlt'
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
            have hdl_phi := (deepAgreeNK_isDeepLeafNK hagr_m _).mp ⟨i,trIdx,u,rfl,hnd⟩
            have hhI_k : hI k1 = none := by rw [← hm0_ps]; exact hps
            have hhR_k : hR k1 = none := by
              cases h : hR k1 with
              | none => rfl
              | some d' =>
                have ho_k := (leafKeyOfNK_origin2 U e (reqOf family arith idx) (y0.1 m) hinjy all i trIdx u (by
                  rw [hlk_all i trIdx u,hl_ev]; rfl)).1
                have ho_phi : origin2 ((φ0 y0).1 m) k1 (treeAt i trIdx (vertex (.inl u))) := by
                  simp only [origin2,treeAt,Equiv.symm_apply_apply] at ho_k ⊢
                  exact ⟨ho_k.1,ho_k.2.trans (hagr_m _ (fun ev₀ ⟨i₀,t₀,u₀,heq0,_⟩ hs => by
                    subst heq0; exact slot_ne_salt (i₀,t₀) (i,trIdx) (vertex (.inl u₀)) u hs))⟩
                exact False.elim (extra_no_origin2_later U e family arith w8 t0 all hg (hinv.2.1 k1 d' hhI_k h) le_rfl ho_phi)
            rcases hrep.2.2.1 _ k1 k2 (Online.order _).isLt hl_ev with ⟨_,_,hdv⟩ | ⟨hb,_⟩
            · have hkv2 : k2 = (φ0 y0).1 m (Online.slot (treeAt i trIdx (vertex (.inl u)))) := by
                have := hdv hdl_phi; rw [hhR_k,Option.getD_none] at this; exact this
              rw [hkv2] at hl_ev
              exact (hrep.2.2.2.1.2 k1 hhR_k _).mpr ⟨_,(Online.order _).isLt,hl_ev⟩
            · obtain ⟨i',t',q',heq,_⟩ := hb
              cases (vertex.injective (Prod.mk.inj (Sum.inl.inj heq)).2)

theorem wholeAt_eq (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (w : Coins)
    (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (y : Words m) :
    wholeAtNK R e c w m p l h y =
      (finish12 e w (replaySlotsNK R e c w m p l h y).1, (replaySlotsNK R e c w m p l h y).2) := rfl

theorem runPayment_eq_replay (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (h : Store) (x : AllWords) :
    runPaymentNK R e c h x =
      (finish12 e (coinsAt e x)
        (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h (x ∘ reserve)).1,
       (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h (x ∘ reserve)).2) :=
  wholeAt_eq R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h (x ∘ reserve)


include hdeep in
theorem coupled_pay_out (all : TrialHash.complete U)
    (hreal : RealWitnessesNK e family D vt actOf arith)
    (harith : ∀ idx, arith idx = realArithNK e (statement (family idx)) (coeffWitness (vt idx).1) (actOf idx))
    (hw8 : w8 = witness8OfNK e family D vt actOf (witness8OfNK_of_real e family D vt actOf arith hreal))
    {y0 : CoinsForNK n0 r0} (hg : GoodIdealNK U e family w8 t0 y0)
    {m0 : Fin n0} {idx : I} {hR : Store}
    (hdc : deepClearNK e ((φ0 y0).1 m0) hR) :
    (runPaymentNK U e (reqOf family arith idx) hR ((φ0 y0).1 m0)).1 =
      report8NK e (renderPaymentNK e (statement (family idx))) (w8 idx).D (w8 idx).vt (w8 idx).f (y0.1 m0) := by
  have hc := leafKeyContractNK U e family arith w8 t0 all
  have hinj_phi : Function.Injective ((φ0 y0).1 m0) :=
    fun s₁ s₂ heq => (Prod.mk.inj (swapCoinsNK_inj_all U e family w8 t0 (lkOf U e family arith) hc hg m0 m0 s₁ s₂ heq)).2
  have hagr_m := swapCoinsNK_deepAgreeNK U e family w8 t0 (lkOf U e family arith) (y := y0) m0
  have hira : IsRealArithNK e (statement (family idx)) (toCoeffTraceNK (vt idx)).1 (actOf idx) (arith idx) :=
    ⟨(hreal.masked idx).validPay.normal_trace, harith idx⟩
  have hmatch := realArithNK_matches_report8NK U e (statement (family idx)) (D idx) (toCoeffTraceNK (vt idx))
    (actOf idx) (arith idx) hira (hreal.rowsValid idx) hR ((φ0 y0).1 m0) hinj_phi all hdc
  have hdp := hdeep idx (deepAgreeNK_symm hagr_m)
  exact (hmatch.trans hdp).trans (report8NK_eq_of_w8_eq (congrFun hw8 idx).symm (y0.1 m0))

theorem leafKeyOf_eq_replay (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (x : AllWords) (ev : Event) :
    leafKeyOfNK R e c x ev =
      ((replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) start (x ∘ reserve)).1 ev).map Prod.fst :=
  rfl

theorem wholeAt_snd (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (w : Coins)
    (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (y : Words m) :
    (wholeAtNK R e c w m p l h y).2 = (replaySlotsNK R e c w m p l h y).2 := rfl

theorem runPayment_snd_eq_replay (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (h : Store) (x : AllWords) :
    (runPaymentNK R e c h x).2 =
      (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h (x ∘ reserve)).2 :=
  wholeAt_snd R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h (x ∘ reserve)

theorem replayDeep_unlet (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (h0 : Store) (x : AllWords)
    (inj : Function.Injective x) (all : TrialHash.complete R) (dc : deepClearNK e x h0) :
    nonDeepLabelsNK e (coinsAt e x) x
      (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 (8 * widthAttempt) ∧
    activeLoggedNK e (coinsAt e x)
      (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 (8 * widthAttempt) ∧
    deepKeyOKNK e x h0
      (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 (8 * widthAttempt) ∧
    storeMatch h0
      (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).2
      (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 (8 * widthAttempt) ∧
    replayRecordNK e c (coinsAt e x) x h0
      (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) order.symm (fun _ => none) h0 (x ∘ reserve)).1 (8 * widthAttempt) :=
  replayDeepNK R e c h0 x inj all dc

theorem leafKeyOf_eq_replay_store (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request)
    (h₂ : Store) (x₁ x₂ : AllWords) (hagr : deepAgreeNK e x₁ x₂)
    (inj₁ : Function.Injective x₁) (inj₂ : Function.Injective x₂)
    (all : TrialHash.complete R) (dc₂ : deepClearNK e x₂ h₂) :
    ∀ i trIdx u, leafKeyOfNK R e c x₁ (treeAt i trIdx (vertex (.inl u))) =
      ((replaySlotsNK R e c (coinsAt e x₂) (8 * widthAttempt) order.symm (fun _ => none) h₂ (x₂ ∘ reserve)).1
        (treeAt i trIdx (vertex (.inl u)))).map Prod.fst :=
  fun i trIdx u => (leafKeyOf_eq_replay R e c x₁ _).trans
    ((replay_leafKey_eqNK R e c start h₂ x₁ x₂ hagr inj₁ inj₂ all (deepClearNK_start e x₁) dc₂).2 i trIdx u)

include hdeep in
theorem coupled_pay_step (all : TrialHash.complete U)
    (hreal : RealWitnessesNK e family D vt actOf arith)
    (harith : ∀ idx, arith idx = realArithNK e (statement (family idx)) (coeffWitness (vt idx).1) (actOf idx))
    (hw8 : w8 = witness8OfNK e family D vt actOf (witness8OfNK_of_real e family D vt actOf arith hreal))
    {y0 : CoinsForNK n0 r0} (hg : GoodIdealNK U e family w8 t0 y0)
    (hout_all : ∀ m' : Fin n0, ∀ idx', (tr0 y0 0).payReq m' = some idx' →
      (tr0 y0 0).payOut m' = report8NK e (renderPaymentNK e (statement (family idx')))
        (w8 idx').D (w8 idx').vt (w8 idx').f (y0.1 m'))
    {m0 : Fin n0} {idx : I} {hR hI : Store}
    (hinv : RealStoreInvNK U e family arith w8 t0 y0 m0.val hR hI)
    (hm0_pr : (tr0 y0 0).payReq m0 = some idx)
    (hm0_ps : (tr0 y0 0).payStore m0 = hI) :
    let oI := report8NK e (renderPaymentNK e (statement (family idx))) (w8 idx).D (w8 idx).vt (w8 idx).f (y0.1 m0)
    (runPaymentNK U e (reqOf family arith idx) hR ((φ0 y0).1 m0)).1 = oI ∧
    RealStoreInvNK U e family arith w8 t0 y0 (m0.val + 1)
      (runPaymentNK U e (reqOf family arith idx) hR ((φ0 y0).1 m0)).2 (publish hI oI) := by
  intro oI
  have hinv_m : RealStoreInvNK U e family arith w8 t0 y0 m0.val hR ((tr0 y0 0).payStore m0) := by
    rw [hm0_ps]; exact hinv
  have hdc : deepClearNK e ((φ0 y0).1 m0) hR :=
    realStoreInv_deepClearNK U e family D vt arith w8 actOf t0 all hreal harith hw8 hg hinv_m
      (by rw [hm0_pr]; exact nofun) hout_all
  have hinj_phi : Function.Injective ((φ0 y0).1 m0) :=
    fun s₁ s₂ heq => (Prod.mk.inj (swapCoinsNK_inj_all U e family w8 t0 (lkOf U e family arith) (leafKeyContractNK U e family arith w8 t0 all) hg m0 m0 s₁ s₂ heq)).2
  have hagr_m := swapCoinsNK_deepAgreeNK U e family w8 t0 (lkOf U e family arith) (y := y0) m0
  have hout_eq : (runPaymentNK U e (reqOf family arith idx) hR ((φ0 y0).1 m0)).1 = oI :=
    coupled_pay_out U e family D vt arith w8 actOf t0 hdeep all hreal harith hw8 hg hdc
  refine ⟨hout_eq,?_⟩
  have hinjy : Function.Injective (y0.1 m0) := fun s₁ s₂ heq => by
    by_contra hns; exact hg.1 ⟨m0,m0,s₁,s₂,fun h => hns (Prod.mk.inj h).2,heq⟩
  rw [runPayment_snd_eq_replay U e (reqOf family arith idx) hR ((φ0 y0).1 m0)]
  exact coupled_pay_inv U e family D vt arith w8 actOf t0 all hreal harith hw8 hg hout_all hinv hm0_pr hm0_ps
    hdc hinj_phi hinjy hagr_m hout_eq
    (replaySlotsNK U e (reqOf family arith idx) (coinsAt e ((φ0 y0).1 m0)) (8 * widthAttempt)
      order.symm (fun _ => none) hR ((φ0 y0).1 m0 ∘ reserve))
    (replayDeep_unlet U e (reqOf family arith idx) hR ((φ0 y0).1 m0) hinj_phi all hdc)
    (leafKeyOf_eq_replay_store U e (reqOf family arith idx) hR (y0.1 m0) ((φ0 y0).1 m0) hagr_m hinjy hinj_phi all hdc)
    (runPayment_eq_replay U e (reqOf family arith idx) hR ((φ0 y0).1 m0))


include hdeep in
theorem coupled_exec (all : TrialHash.complete U)
    (hreal : RealWitnessesNK e family D vt actOf arith)
    (harith : ∀ idx, arith idx = realArithNK e (statement (family idx)) (coeffWitness (vt idx).1) (actOf idx))
    (hw8 : w8 = witness8OfNK e family D vt actOf (witness8OfNK_of_real e family D vt actOf arith hreal))
    {y0 : CoinsForNK n0 r0} (hg : GoodIdealNK U e family w8 t0 y0)
    (hout_all : ∀ m' : Fin n0, ∀ idx', (tr0 y0 0).payReq m' = some idx' →
      (tr0 y0 0).payOut m' = report8NK e (renderPaymentNK e (statement (family idx')))
        (w8 idx').D (w8 idx').vt (w8 idx').f (y0.1 m')) :
    ∀ {n' r' : ℕ} (t' : Client I V n' r') (pDone aDone : ℕ)
      (_ : pDone + n' = n0) (_ : aDone + r' = r0)
      (hR hI : Store),
      RealStoreInvNK U e family arith w8 t0 y0 pDone hR hI →
      ∀ (y_sub phi_sub : CoinsForNK n' r'),
      (∀ m' : Fin n', y_sub.1 m' = y0.1 ⟨pDone + m'.val,by omega⟩) →
      (∀ j' : Fin r', y_sub.2 j' = y0.2 ⟨aDone + j'.val,by omega⟩) →
      (∀ m' : Fin n', phi_sub.1 m' = (φ0 y0).1 ⟨pDone + m'.val,by omega⟩) →
      (∀ j' : Fin r', phi_sub.2 j' = (φ0 y0).2 ⟨aDone + j'.val,by omega⟩) →
      (∀ j' : Fin r', (traceIdealNK U e (statement ∘ family) w8 t' hI y_sub pDone).askKey j' =
        (tr0 y0 0).askKey ⟨aDone + j'.val,by omega⟩) →
      (∀ j' : Fin r', (traceIdealNK U e (statement ∘ family) w8 t' hI y_sub pDone).askStore j' =
        (tr0 y0 0).askStore ⟨aDone + j'.val,by omega⟩) →
      (∀ j' : Fin r', (traceIdealNK U e (statement ∘ family) w8 t' hI y_sub pDone).askPay j' =
        (tr0 y0 0).askPay ⟨aDone + j'.val,by omega⟩) →
      (∀ m' : Fin n', (traceIdealNK U e (statement ∘ family) w8 t' hI y_sub pDone).payReq m' =
        (tr0 y0 0).payReq ⟨pDone + m'.val,by omega⟩) →
      (∀ m' : Fin n', (traceIdealNK U e (statement ∘ family) w8 t' hI y_sub pDone).payStore m' =
        (tr0 y0 0).payStore ⟨pDone + m'.val,by omega⟩) →
      (∀ m' : Fin n', (traceIdealNK U e (statement ∘ family) w8 t' hI y_sub pDone).payOut m' =
        (tr0 y0 0).payOut ⟨pDone + m'.val,by omega⟩) →
      execRealNK U e (instantiateNK (reqOf family arith) t') hR phi_sub =
      execIdeal8NK U e (statement ∘ family) w8 t' hI y_sub ∧
      realSummaryNK U e (reqOf family arith) t' hR phi_sub =
      idealSummaryNK U e (statement ∘ family) w8 t' hI y_sub := by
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
    obtain ⟨hresp_eq,hinv'⟩ := coupled_ask_step U e family arith w8 t0 all hg hinv hj0_ak hj0_as hj0_ap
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
    · simp only [execRealNK,execIdeal8NK,instantiateNK,hresp_eq,hrec.1]
    · simp only [realSummaryNK,idealSummaryNK,hresp_eq,hrec.2]
  | @pay n' r' idx k ih =>
    intro pDone aDone hp ha hR hI hinv y_sub phi_sub hy1 hy2 hp1 hp2 htr_ak htr_as htr_ap htr_pr htr_ps htr_po
    let m0 : Fin n0 := ⟨pDone,by omega⟩
    have hm0_pr : (tr0 y0 0).payReq m0 = some idx := (htr_pr 0).symm
    have hm0_ps : (tr0 y0 0).payStore m0 = hI := (htr_ps 0).symm
    have hy0_1 : y_sub.1 0 = y0.1 m0 := hy1 0
    have hp0_1 : phi_sub.1 0 = (φ0 y0).1 m0 := hp1 0
    obtain ⟨hout_eq,hinv'⟩ := coupled_pay_step U e family D vt arith w8 actOf t0 hdeep all hreal harith hw8 hg hout_all hinv hm0_pr hm0_ps
    set oI := report8NK e (renderPaymentNK e (statement (family idx))) (w8 idx).D (w8 idx).vt (w8 idx).f (y0.1 m0) with hoI_def
    have htr_pay : ∀ (j' : Fin r'),
        (traceIdealNK U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).askKey j' =
          (traceIdealNK U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).askKey j' := fun j' => by
      simp only [traceIdealNK,Function.comp_apply,hy0_1,← hoI_def]
    have htr_as' : ∀ (j' : Fin r'),
        (traceIdealNK U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).askStore j' =
          (traceIdealNK U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).askStore j' := fun j' => by
      simp only [traceIdealNK,Function.comp_apply,hy0_1,← hoI_def]
    have htr_ap' : ∀ (j' : Fin r'),
        (traceIdealNK U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).askPay j' =
          (traceIdealNK U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).askPay j' := fun j' => by
      simp only [traceIdealNK,Function.comp_apply,hy0_1,← hoI_def]
    have htr_pr' : ∀ (m' : Fin n'),
        (traceIdealNK U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).payReq m' =
          (traceIdealNK U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).payReq m'.succ := fun m' => by
      simp only [traceIdealNK,Function.comp_apply,Fin.cons_succ,hy0_1,← hoI_def]
    have htr_ps' : ∀ (m' : Fin n'),
        (traceIdealNK U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).payStore m' =
          (traceIdealNK U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).payStore m'.succ := fun m' => by
      simp only [traceIdealNK,Function.comp_apply,Fin.cons_succ,hy0_1,← hoI_def]
    have htr_po' : ∀ (m' : Fin n'),
        (traceIdealNK U e (statement ∘ family) w8 (k (serialise oI)) (publish hI oI) (Fin.tail y_sub.1,y_sub.2) (pDone + 1)).payOut m' =
          (traceIdealNK U e (statement ∘ family) w8 (.pay idx k) hI y_sub pDone).payOut m'.succ := fun m' => by
      simp only [traceIdealNK,Function.comp_apply,Fin.cons_succ,hy0_1,← hoI_def]
    have hrec := ih (serialise oI) (pDone + 1) aDone (by omega) ha
      (runPaymentNK U e (reqOf family arith idx) hR ((φ0 y0).1 m0)).2 (publish hI oI) hinv'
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
    · simp only [execRealNK,execIdeal8NK,instantiateNK,Function.comp_apply,hy0_1,hp0_1,← hoI_def,hout_eq,hrec.1]
    · simp only [realSummaryNK,idealSummaryNK,Function.comp_apply,hy0_1,hp0_1,← hoI_def,hout_eq,hrec.2]

include hdeep in
theorem swapCoins_coupled (all : TrialHash.complete U)
    (hreal : RealWitnessesNK e family D vt actOf arith)
    (harith : ∀ idx, arith idx = realArithNK e (statement (family idx)) (coeffWitness (vt idx).1) (actOf idx))
    (hw8 : w8 = witness8OfNK e family D vt actOf (witness8OfNK_of_real e family D vt actOf arith hreal))
    {y0 : CoinsForNK n0 r0} (hg : GoodIdealNK U e family w8 t0 y0) :
    execRealNK U e (instantiateNK (reqOf family arith) t0) start (φ0 y0) =
    execIdeal8NK U e (statement ∘ family) w8 t0 start y0 ∧
    realSummaryNK U e (reqOf family arith) t0 start (φ0 y0) =
    idealSummaryNK U e (statement ∘ family) w8 t0 start y0 := by
  have hinv0 : RealStoreInvNK U e family arith w8 t0 y0 0 start start :=
    ⟨fun _ _ h => h,(fun _ _ _ h => by cases h),fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have hout_all := traceIdealNK_payOut_eq U e (statement ∘ family) w8 t0 start y0 0
  exact coupled_exec U e family D vt arith w8 actOf t0 hdeep all hreal harith hw8 hg hout_all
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

include hdeep in
theorem observableFrontierNK_coupled (all : TrialHash.complete U)
    (hreal : RealWitnessesNK e family D vt actOf arith)
    (harith : ∀ idx, arith idx = realArithNK e (statement (family idx)) (coeffWitness (vt idx).1) (actOf idx)) :
    let w8' := witness8OfNK e family D vt actOf (witness8OfNK_of_real e family D vt actOf arith hreal)
    let μ := V2.ZK3.uniformOfFintype (CoinsForNK n0 r0)
    Close
      (integratedNK U e (instantiateNK (reqOf family arith) t0) start)
      (interact12NK U e (statement ∘ family) t0 start)
      (samplingNK n0 + V2.ZK3.Honest.chance μ (fun y => ¬ GoodIdealNK U e family w8' t0 y)) := by
  intro w8' μ
  let lk := lkOf U e family arith
  have hc := leafKeyContractNK U e family arith w8' t0 all
  have hcoupl_all : ∀ y, GoodIdealNK U e family w8' t0 y →
      execRealNK U e (instantiateNK (reqOf family arith) t0) start (swapCoinsNK U e family w8' t0 lk y) =
        execIdeal8NK U e (statement ∘ family) w8' t0 start y ∧
      realSummaryNK U e (reqOf family arith) t0 start (swapCoinsNK U e family w8' t0 lk y) =
        idealSummaryNK U e (statement ∘ family) w8' t0 start y :=
    fun y hg => swapCoins_coupled U e family D vt arith w8' actOf t0 hdeep all hreal harith rfl hg
  have hinj : ∀ y₁ y₂, GoodIdealNK U e family w8' t0 y₁ → GoodIdealNK U e family w8' t0 y₂ →
      swapCoinsNK U e family w8' t0 lk y₁ = swapCoinsNK U e family w8' t0 lk y₂ → y₁ = y₂ :=
    fun y₁ y₂ hg₁ hg₂ hphi =>
      swapCoinsNK_inj U e family w8' t0 lk hc (realSummaryNK U e (reqOf family arith) t0 start)
        (fun y hg => (hcoupl_all y hg).2) hg₁ hg₂ hphi
  have hshifts : ∀ y, GoodIdealNK U e family w8' t0 y →
      ChangesNK (execIdeal8NK U e (statement ∘ family) w8' t0 start y)
        (execRealNK U e (instantiateNK (reqOf family arith) t0) start (swapCoinsNK U e family w8' t0 lk y)) :=
    fun y hg => (hcoupl_all y hg).1.symm ▸ ChangesNK.same _
  have hfront := (observableFrontierNK U e family w8' t0 lk
    (execRealNK U e (instantiateNK (reqOf family arith) t0) start) hinj hshifts).2
  rw [← integratedNK_eq_bind U e (instantiateNK (reqOf family arith) t0) start] at hfront
  exact hfront

end CoupledExecSec

#print axioms swapCoins_coupled
#print axioms observableFrontierNK_coupled

end V2.NKWallet.Join.CoupledExecNK
