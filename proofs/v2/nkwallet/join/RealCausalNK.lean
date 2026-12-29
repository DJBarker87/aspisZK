import nkwallet.join.RealArithInstanceNK
import B12P14Causal

noncomputable section
namespace V2.NKWallet.Join.RealCausalNK

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5 V2.ZK5.Concrete V2.ZK5.Concrete.Fibre V2.ZK5.Concrete.Dependence
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred V2.ZK3.Campaign.Seeded
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK3.Campaign.Seeded.Online.Wire.TrialHash (agreeTo alwaysOpen)
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.RankUpper V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK
open V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Join.RealArithInstanceNK
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

theorem W_smallNK_eq {p₁ p₂ : V2.ZK5.Concrete.Points} (r j : ℕ) (hr : r < 8)
    (hx : r < 5 → p₁.x = p₂.x) (ht : 5 ≤ r → p₁.t = p₂.t) :
    W_NK p₁ r j = W_NK p₂ r j := by
  by_cases h0 : r = 0
  · subst h0; rfl
  · have h1 : W_NK p₁ r j = V2.ZK3.Concrete.W (pts3of5 p₁) r j := by
      unfold W_NK V2.ZK3.Concrete.W; simp only [h0, ite_false]; split_ifs; all_goals rfl
    have h2 : W_NK p₂ r j = V2.ZK3.Concrete.W (pts3of5 p₂) r j := by
      unfold W_NK V2.ZK3.Concrete.W; simp only [h0, ite_false]; split_ifs; all_goals rfl
    rw [h1, h2]
    exact W_small_eq r j hr hx ht

theorem baseWeightNK_eq (p₁ p₂ : V2.ZK5.Concrete.Points) (v : IOP.Witness M) (c : Fin 27) (i : Fin 92)
    (hlo : i.val ≠ 0) (hhi : i.val < 8) (hw : ∀ j, W_NK p₁ i.val j = W_NK p₂ i.val j) :
    Wire.baseWeight (V2.ZK5.Concrete.full p₁ v) c i = Wire.baseWeight (V2.ZK5.Concrete.full p₂ v) c i := by
  rw [full5_eq_full3 p₁ v, full5_eq_full3 p₂ v]
  refine baseWeight_eq (pts3of5 p₁) (pts3of5 p₂) v c i hlo hhi fun j => ?_
  have h1 : V2.ZK3.Concrete.W (pts3of5 p₁) i.val j = W_NK p₁ i.val j := by
    unfold W_NK V2.ZK3.Concrete.W; simp only [hlo, ite_false]; split_ifs; all_goals rfl
  have h2 : V2.ZK3.Concrete.W (pts3of5 p₂) i.val j = W_NK p₂ i.val j := by
    unfold W_NK V2.ZK3.Concrete.W; simp only [hlo, ite_false]; split_ifs; all_goals rfl
  rw [h1, h2, hw j]

theorem dualWeightNK_eq {p₁ p₂ : V2.ZK5.Concrete.Points} (hx : p₁.x = p₂.x) (ht : p₁.t = p₂.t)
    (hk : p₁.kappa = p₂.kappa) (j : ℕ) :
    dualWeight_NK p₁ j = dualWeight_NK p₂ j := by
  unfold dualWeight_NK
  apply congrArg (algebraMap F G)
  apply Finset.sum_congr rfl; intro k hk'
  have hlt := Finset.mem_range.mp hk'
  rw [hk, W_smallNK_eq k j hlt (fun _ => hx) (fun _ => ht)]

theorem dualNK_eq {p₁ p₂ : V2.ZK5.Concrete.Points} (hx : p₁.x = p₂.x) (ht : p₁.t = p₂.t)
    (hk : p₁.kappa = p₂.kappa) (ha : p₁.alpha = p₂.alpha) (i : ℕ) :
    dual_NK p₁ i = dual_NK p₂ i := by
  unfold dual_NK
  refine congrArg (· / 4) ?_
  apply Finset.sum_congr rfl; intro h _
  rw [dualWeightNK_eq hx ht hk, ha]

theorem maskEvalNK_eq_maskFunction (p : V2.ZK5.Concrete.Points) (u : BalancedNK p) (x : Point) :
    maskEvalNK p x u = Payment.maskFunction u.val.2 x := by
  unfold maskEvalNK Payment.maskFunction
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Payment.mono]
  have hsplit : ∀ i : Fin 10,
      (∑ k : Fin 28,
        (if k.val = 0 then u.val.2 ⟨270 + i.val, by omega⟩
         else u.val.2 ⟨27 * i.val + (k.val - 1), by omega⟩) * x i ^ k.val) =
      u.val.2 ⟨270 + i.val, by omega⟩ +
      ∑ k : Fin 27, u.val.2 ⟨27 * i.val + k.val, by omega⟩ * x i ^ (k.val + 1) := fun i => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, ite_true, Fin.val_succ, Nat.succ_ne_zero,
      ite_false, Nat.add_sub_cancel]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [← (finProdFinEquiv (m := 10) (n := 27)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  have hval : (finProdFinEquiv (i, k)).val = 27 * i.val + k.val := by
    simp [finProdFinEquiv]; omega
  have hround : Payment.roundAt (finProdFinEquiv (i, k)) = i := by
    apply Fin.ext; simp [Payment.roundAt, hval]; omega
  have hmod : (finProdFinEquiv (i, k)).val % 27 = k.val := by
    rw [hval]; omega
  rw [hround, hmod]
  congr 1
  exact congrArg u.val.2 (Fin.ext hval.symm)

attribute [local irreducible] paddingNK in
theorem messageNK_eq_coefficients (p : V2.ZK5.Concrete.Points) (s : Statement) (fix : FixedNK)
    (η : F) (u : BalancedNK p) :
    messageNK p s fix η u =
      Payment.coefficients p.x (fun pt => terminalAtNK s fix.z fix.theta fix.y fix.mu η pt (varyNK p fix u pt)) := by
  have h := affineCoefficientsNK p.x s fix.z fix.theta fix.y fix.mu
    (openedAt fix.t) (varyNK p fix u) (varyNK_fixedBase p fix u) η
  have hdiff : (fun x => varyNK p fix u x 3 29 - openedAt fix.t x 3 29) =
      (fun x => Payment.maskFunction u.val.2 x) := by
    funext x
    have h1 : varyNK p fix u x 3 29 - openedAt fix.t x 3 29 = maskEvalNK p x u := by
      unfold varyNK; simp
    exact h1.trans (maskEvalNK_eq_maskFunction p u x)
  have hv : (fun x => diffNK (openedAt fix.t x) (varyNK p fix u x)) =
      (LinearMap.pi fun x : Point => (paddingNK p x 0).prod (paddingNK p x 1)) u := by
    funext x
    rw [varyNK_diff p fix u x]
    unfold variationAtNK
    simp only [LinearMap.pi_apply, LinearMap.prod_apply]
    rfl
  rw [h, hdiff, hv, Payment.maskResponse]
  unfold messageNK fixedPartNK slopeNK maskBalNK
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.snd_apply, Submodule.coe_subtype]
  have hp : V2.ZK5.Honest.positive u.val.2 = V2.ZK.Honest.positive u.val.2 := rfl
  rw [hp]
  abel

theorem realArithNK_second_causal (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) (d : Observer.Expansion) {r₁ r₂ : Prefix}
    (h : agreeTo r₁ r₂ 13) :
    (realArithNK e a t actOf).second d r₁ = (realArithNK e a t actOf).second d r₂ := by
  funext c
  simp only [realArithNK, copyCh_eq e h]

attribute [local irreducible] terminalAtNK varyNK
  fullTraceNK correctedNK wideNK

theorem backward10NK_indep (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf)
    (d : Observer.Expansion) (raw : Prefix) :
    let z := challenges raw
    let p3 := Wire.points e z
    let p := pts5of3 p3
    let act := actOf (X d) (copyCh e raw)
    let u := correctedNK p (takeNK (Ydraw e d))
    let fix := realFixedNK e t (X d) raw act
    let y2 := messageNK p a.statement fix (V2.ZK3.Honest.value e 21 z.2) u
    let last := terminalAtNK a.statement fix.z fix.theta fix.y fix.mu
      (V2.ZK3.Honest.value e 21 z.2) p.x (varyNK p fix u p.x)
    Wire.backward p3 y2 last 10 =
      ∑ b : IOP.Bits, Payment.maskFunction (balCoinsNK e d).2 (Payment.bitPoint b) := by
  intro z p3 p act u fix y2 last
  have ht29 : ∀ r, fix.t 29 r = 0 := by
    intro r
    simp only [fix,realFixedNK,realTraceNK,show (29 : IOP.Col).val = 29 from rfl,
      show ¬(29 < 27) by decide,show (29 : ℕ) ≠ 27 by decide,show (29 : ℕ) ≠ 28 by decide,
      dite_false,if_false]
  let f := summandNK a.statement (fullTraceNK p fix u) fix.z fix.theta fix.y fix.mu
    (V2.ZK3.Honest.value e 21 z.2)
  have hf_eq : (fun pt => terminalAtNK a.statement fix.z fix.theta fix.y fix.mu
      (V2.ZK3.Honest.value e 21 z.2) pt (varyNK p fix u pt)) = f :=
    funext fun pt => terminalAtNK_varyNK_eq a.statement p fix ht29 u _ pt
  have hy2 : y2 = Payment.coefficients p.x f := by
    rw [← hf_eq]; exact messageNK_eq_coefficients p a.statement fix _ u
  have hlast : last = f p.x := congrFun hf_eq p.x
  have hpx : p.x = p3.x := rfl
  rw [hy2,hlast,hpx]
  have hrec := (recoverRounds p3 (individualNK a.statement (fullTraceNK p fix u)
    fix.z fix.theta fix.y fix.mu (V2.ZK3.Honest.value e 21 z.2)) 0).1
  rw [hrec]
  have hsum : (∑ b : IOP.Bits, f (Payment.bitPoint b)) =
      (∑ b : IOP.Bits, Payment.openedAt (fullTraceNK p fix u) (Payment.bitPoint b) 3 29) +
      V2.ZK3.Honest.value e 21 z.2 *
        ((∑ b : IOP.Bits, rowTermNK a.statement (fullTraceNK p fix u)
            fix.z fix.theta fix.y (Payment.bitPoint b)) +
         (∑ b : IOP.Bits, helperTermNK (fullTraceNK p fix u) fix.mu (Payment.bitPoint b))) := by
    simp only [f, summandNK, terminalAtNK, rowTermNK, helperTermNK]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [hsum]
  have hrow0 : ∑ b : IOP.Bits,
      rowTermNK a.statement (fullTraceNK p fix u) fix.z fix.theta fix.y (Payment.bitPoint b) = 0 := by
    rw [← Equiv.sum_comp Payment.bitOrder]
    apply Finset.sum_eq_zero; intro r _
    change rowTermNK a.statement (fullTraceNK p fix u) fix.z fix.theta fix.y (Payment.cubePt r) = 0
    rw [rowTermNK,funext (rowIdentityNK a.statement (fullTraceNK p fix u) r fix.z)]
    have hz : rowsNK a.statement fix.z (fullTraceNK p fix u) (Payment.rowOrder r) = 0 :=
      funext (fullTraceNK_rows_zero a.statement t actOf hv e p (X d) raw u (Payment.rowOrder r))
    rw [hz]
    have hpoly : Polynomial.ofFn 33 (0 : Fin 33 → F) = 0 := by
      rw [Polynomial.ofFn_eq_sum_monomial]; simp
    rw [hpoly,Polynomial.eval_zero,mul_zero]
  have hhelp0 : ∑ b : IOP.Bits, helperTermNK (fullTraceNK p fix u) fix.mu (Payment.bitPoint b) = 0 := by
    rw [helperSumNK]
    have hsj : ∀ j : Fin 4, sumsNK (fullTraceNK p fix u) j = 0 :=
      fullTraceNK_sums_zero a.statement t actOf hv e p (X d) raw u
    simp only [hsj,zero_mul,add_zero]
  rw [hrow0,hhelp0,add_zero,mul_zero,add_zero]
  apply Finset.sum_congr rfl; intro b _
  rw [fullTraceNK_openedAt_mask p fix u (Payment.bitPoint b), maskEvalNK_eq_maskFunction, balCoinsNK_eq e p d]

/-! #### 2. Causality of `realArith.second`, `realArith.folded`, and `realArith.body` -/

theorem realArithNK_body_causal (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) (hv : ValidPaymentRowsNK a.statement t actOf) (d : Observer.Expansion)
    {r₁ r₂ : Prefix} {m : Fin 245} {r : ℕ} {tag : Bytes} {n : ℕ}
    (hshape : Exchange.shape r = some (tag,n))
    (hloc : m.val = locateRow r ∧ r ≤ 55)
    (hr_body : r ≠ 4 ∧ r ≠ 31)
    (hagree : ∀ k : Fin 245, k.val < m.val → TrialHash.openSlot e r₁ k.val → r₁ k = r₂ k)
    (hcirc : 131 ≤ m.val → circles e (challenges r₂).1.1 ≠ none)
    (hscan : 221 ≤ m.val → chooseSet (challenges r₂).1.2 ≠ none)
    (k : ℕ) (hk : k < if r = 33 then 60 else n / 4) :
    (realArithNK e a t actOf).body d r₁ r k = (realArithNK e a t actOf).body d r₂ r k := by
  have hopen : ∀ j : Fin 245, j.val < m.val →
      (j.val < 83 ∨ (132 ≤ j.val ∧ j.val < 205) ∨ 221 ≤ j.val) → r₁ j = r₂ j := by
    intro j hlt hrange
    apply hagree j hlt
    exact alwaysOpen (stops e r₁) j.val (by omega) (by omega)
  have hs : ∀ j : ℕ, j < m.val →
      (j < 83 ∨ (132 ≤ j ∧ j < 205) ∨ 221 ≤ j) → Wire.scalar e r₁ j = Wire.scalar e r₂ j := by
    intro j hj hr
    unfold Wire.scalar
    have hval : (Fin.ofNat 245 j).val = j := Nat.mod_eq_of_lt (by omega)
    rw [hopen (Fin.ofNat 245 j) (by omega) (by rw [hval]; exact hr)]
  have hn_pos : r = 33 ∨ 4 ≤ n := by
    by_cases h33 : r = 33
    · exact Or.inl h33
    · right; rw [ite_eq_right h33] at hk; omega
  have hcases : r = 16 ∨ (17 ≤ r ∧ r ≤ 26) ∨ r = 27 ∨ r = 30 ∨ r = 32 ∨ r = 33 ∨ r = 34 ∨
      r = 49 ∨ (50 ≤ r ∧ r ≤ 55) := by
    unfold Exchange.shape at hshape
    split_ifs at hshape with c1 c2 c3 c4 c5 c6
    · cases hshape; omega
    · exact False.elim (hr_body.1 c2)
    · exact Or.inl c3
    · exact Or.inr (Or.inl c4)
    · exact Or.inr (Or.inr (Or.inl c5))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr c6)))))))
    · match r, hshape with
      | 30, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 31, _ => exact False.elim (hr_body.2 rfl)
      | 32, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | 33, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | 34, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | 35, hsh => cases hsh; omega
      | 49, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have haligned_circ : 131 ≤ m.val → circles e (challenges r₁).1.1 = circles e (challenges r₂).1.1 := by
    intro hm131
    have hblocks : ∀ i : Fin 3,
        TrialHash.blockDraw e r₁ i = TrialHash.blockDraw e r₂ i := by
      have hready2 : TrialHash.ready e r₂ := TrialHash.allReady e r₂ (hcirc hm131)
      intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        by_contra bad
        obtain ⟨j,diff,stop⟩ := TrialHash.unequal _ _ _ _ _ bad
        have le : j ≤ (stops e r₁).outside i := by
          by_contra! lt
          exact stoppedEarly (TrialHash.trigger e r₁ i) j lt (stop _ lt)
        apply diff
        apply hagree (Schedule.number (.inl (i,j)))
        · simp only [Schedule.number]; omega
        · rw [TrialHash.openSlot,(squeezeSlots _ i j 0).1,ite_eq_left (Fin.le_def.mp le)]
          exact nofun
    unfold circles
    exact TrialHash.tripleCongr _ _ _ hblocks
  have hx_all : 82 ≤ m.val → (Wire.points e (challenges r₁)).x = (Wire.points e (challenges r₂)).x := by
    intro hm82
    funext i
    apply points_x_eq
    apply hopen
    · simp only [Schedule.ordinary,ite_eq_left i.isLt]; omega
    · left; simp only [Schedule.ordinary,ite_eq_left i.isLt]; omega
  have ht_all : 131 ≤ m.val → (Wire.points e (challenges r₁)).t = (Wire.points e (challenges r₂)).t := by
    intro hm131
    funext i
    change ((circles e (challenges r₁).1.1).map (fun t => (t i).val)).getD 0 =
      ((circles e (challenges r₂).1.1).map (fun t => (t i).val)).getD 0
    rw [haligned_circ hm131]
  rcases hcases with rfl | ⟨h17,h26⟩ | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h50,h55⟩
  · -- r = 16 (m = 49)
    simp only [realArithNK,show (16 : ℕ) ≤ 30 by decide,if_true]
    rw [backward10NK_indep e a t actOf hv d r₁,backward10NK_indep e a t actOf hv d r₂]
  · -- 17 ≤ r ≤ 26 (m = 1 + 3 * r = 52 + 3 * (r - 17))
    have hm : m.val = 1 + 3 * r := by rw [hloc.1]; unfold locateRow; rw [ite_eq_left (by omega)]
    have hlow : agreeTo r₁ r₂ 51 := fun j hj => hopen j (by omega) (Or.inl (by omega))
    have hcopy : copyCh e r₁ = copyCh e r₂ := copyCh_eq e (fun j hj => hlow j (by omega))
    have heta : V2.ZK3.Honest.value e 21 (challenges r₁).2 = V2.ZK3.Honest.value e 21 (challenges r₂).2 := by
      change reduce e (r₁ ⟨50,by decide⟩) = reduce e (r₂ ⟨50,by decide⟩)
      rw [hlow ⟨50,by decide⟩ (by decide)]
    have hbase_fix : ∀ q : V2.ZK5.Concrete.Points,
        let f₁ := summandNK a.statement (fullTraceNK q (realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁)))
            (correctedNK q (takeNK (Ydraw e d))))
            (realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁))).z
            (realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁))).theta
            (realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁))).y
            (realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁))).mu
            (V2.ZK3.Honest.value e 21 (challenges r₁).2)
        let f₂ := summandNK a.statement (fullTraceNK (pts5of3 (Wire.points e (challenges r₂)))
            (realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂)))
            (correctedNK (pts5of3 (Wire.points e (challenges r₂))) (takeNK (Ydraw e d))))
            (realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂))).z
            (realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂))).theta
            (realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂))).y
            (realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂))).mu
            (V2.ZK3.Honest.value e 21 (challenges r₂).2)
        f₁ = f₂ := by
      intro q
      have hu : (correctedNK q (takeNK (Ydraw e d))).val =
          (correctedNK (pts5of3 (Wire.points e (challenges r₂))) (takeNK (Ydraw e d))).val := by
        rw [balCoinsNK_eq e q d,balCoinsNK_eq e _ d]
      have ht_eq : fullTraceNK q (realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁)))
            (correctedNK q (takeNK (Ydraw e d))) =
          fullTraceNK (pts5of3 (Wire.points e (challenges r₂))) (realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂)))
            (correctedNK (pts5of3 (Wire.points e (challenges r₂))) (takeNK (Ydraw e d))) := by
        funext c row
        simp only [fullTraceNK,realFixedNK,hcopy,hu]
      have hth : (realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁))).theta =
          (realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂))).theta :=
        hs 14 (by omega) (Or.inl (by omega))
      have hmu : (realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁))).mu =
          (realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂))).mu :=
        hs 47 (by omega) (Or.inl (by omega))
      have hy : (realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁))).y =
          (realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂))).y := by
        funext i; exact hs (17 + 3 * i.val) (by omega) (Or.inl (by omega))
      have hz : (realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁))).z =
          (realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂))).z := hcopy
      dsimp only
      rw [ht_eq,hz,hth,hy,hmu,heta]
    simp only [realArithNK,show r ≤ 30 by omega,if_true,show r ≠ 16 by omega,if_false,
      show r < 27 by omega]
    apply congrArg (Base.proj (Fin.ofNat 5 k))
    let p3₁ := Wire.points e (challenges r₁)
    let p3₂ := Wire.points e (challenges r₂)
    let p₁ := pts5of3 p3₁
    let p₂ := pts5of3 p3₂
    let fix₁ := realFixedNK e t (X d) r₁ (actOf (X d) (copyCh e r₁))
    let fix₂ := realFixedNK e t (X d) r₂ (actOf (X d) (copyCh e r₂))
    let u₁ := correctedNK p₁ (takeNK (Ydraw e d))
    let u₂ := correctedNK p₂ (takeNK (Ydraw e d))
    let f₁ := summandNK a.statement (fullTraceNK p₁ fix₁ u₁) fix₁.z fix₁.theta fix₁.y fix₁.mu
      (V2.ZK3.Honest.value e 21 (challenges r₁).2)
    let f₂ := summandNK a.statement (fullTraceNK p₂ fix₂ u₂) fix₂.z fix₂.theta fix₂.y fix₂.mu
      (V2.ZK3.Honest.value e 21 (challenges r₂).2)
    have ht29₁ : ∀ row, fix₁.t 29 row = 0 := by
      intro row; simp only [fix₁,realFixedNK,realTraceNK,show (29 : IOP.Col).val = 29 from rfl,
        show ¬(29 < 27) by decide,show (29 : ℕ) ≠ 27 by decide,show (29 : ℕ) ≠ 28 by decide,
        dite_false,if_false]
    have ht29₂ : ∀ row, fix₂.t 29 row = 0 := by
      intro row; simp only [fix₂,realFixedNK,realTraceNK,show (29 : IOP.Col).val = 29 from rfl,
        show ¬(29 < 27) by decide,show (29 : ℕ) ≠ 27 by decide,show (29 : ℕ) ≠ 28 by decide,
        dite_false,if_false]
    have hfeq₁ : (fun pt => terminalAtNK a.statement fix₁.z fix₁.theta fix₁.y fix₁.mu
        (V2.ZK3.Honest.value e 21 (challenges r₁).2) pt (varyNK p₁ fix₁ u₁ pt)) = f₁ :=
      funext fun pt => terminalAtNK_varyNK_eq a.statement p₁ fix₁ ht29₁ u₁ _ pt
    have hfeq₂ : (fun pt => terminalAtNK a.statement fix₂.z fix₂.theta fix₂.y fix₂.mu
        (V2.ZK3.Honest.value e 21 (challenges r₂).2) pt (varyNK p₂ fix₂ u₂ pt)) = f₂ :=
      funext fun pt => terminalAtNK_varyNK_eq a.statement p₂ fix₂ ht29₂ u₂ _ pt
    have hind₁ := individualNK a.statement (fullTraceNK p₁ fix₁ u₁)
      fix₁.z fix₁.theta fix₁.y fix₁.mu (V2.ZK3.Honest.value e 21 (challenges r₁).2)
    have hind₂ := individualNK a.statement (fullTraceNK p₂ fix₂ u₂)
      fix₂.z fix₂.theta fix₂.y fix₂.mu (V2.ZK3.Honest.value e 21 (challenges r₂).2)
    have hpre : ∀ j : Fin 10, j < Fin.ofNat 10 (r - 17) → p₁.x j = p₂.x j := by
      intro j hj
      have hjv : j.val < r - 17 := by
        change j.val < (r - 17) % 10 at hj
        rw [Nat.mod_eq_of_lt (by omega)] at hj; exact hj
      apply points_x_eq
      apply hopen
      · simp only [Schedule.ordinary,ite_eq_left j.isLt]; omega
      · left; simp only [Schedule.ordinary,ite_eq_left j.isLt]; omega
    have hpoly := partialPoly_congr hind₁ hind₂ (hbase_fix p₁) (Fin.ofNat 10 (r - 17)) p₁.x p₂.x hpre
    have hmess₁ : messageNK p₁ a.statement fix₁ (V2.ZK3.Honest.value e 21 (challenges r₁).2) u₁ =
        Payment.coefficients p₁.x f₁ := by
      rw [← hfeq₁]; exact messageNK_eq_coefficients p₁ a.statement fix₁ _ u₁
    have hmess₂ : messageNK p₂ a.statement fix₂ (V2.ZK3.Honest.value e 21 (challenges r₂).2) u₂ =
        Payment.coefficients p₂.x f₂ := by
      rw [← hfeq₂]; exact messageNK_eq_coefficients p₂ a.statement fix₂ _ u₂
    have hlast₁ : terminalAtNK a.statement fix₁.z fix₁.theta fix₁.y fix₁.mu
        (V2.ZK3.Honest.value e 21 (challenges r₁).2) p₁.x (varyNK p₁ fix₁ u₁ p₁.x) = f₁ p₁.x :=
      congrFun hfeq₁ p₁.x
    have hlast₂ : terminalAtNK a.statement fix₂.z fix₂.theta fix₂.y fix₂.mu
        (V2.ZK3.Honest.value e 21 (challenges r₂).2) p₂.x (varyNK p₂ fix₂ u₂ p₂.x) = f₂ p₂.x :=
      congrFun hfeq₂ p₂.x
    change Wire.sentAt p3₁ (messageNK p₁ a.statement fix₁ (V2.ZK3.Honest.value e 21 (challenges r₁).2) u₁) _
        (Fin.ofNat 10 (r - 17)) (Fin.ofNat 27 (k / 5)) =
      Wire.sentAt p3₂ (messageNK p₂ a.statement fix₂ (V2.ZK3.Honest.value e 21 (challenges r₂).2) u₂) _
        (Fin.ofNat 10 (r - 17)) (Fin.ofNat 27 (k / 5))
    have hpx₁ : p₁.x = p3₁.x := rfl
    have hpx₂ : p₂.x = p3₂.x := rfl
    rw [hpx₁,hpx₂] at hpoly
    rw [hmess₁,hmess₂,hlast₁,hlast₂,hpx₁,hpx₂]
    unfold Wire.sentAt
    by_cases hk0 : (Fin.ofNat 27 (k / 5)).val = 0
    · rw [ite_eq_left hk0,ite_eq_left hk0,
        (recoverRounds p3₁ hind₁ _).2,(recoverRounds p3₂ hind₂ _).2,hpoly]
    · rw [ite_eq_right hk0,ite_eq_right hk0]
      let idx : Fin 270 := ⟨27 * (Fin.ofNat 10 (r - 17)).val + (Fin.ofNat 27 (k / 5)).val,by omega⟩
      have hidx_r : Payment.roundAt idx = Fin.ofNat 10 (r - 17) := by
        apply Fin.ext; simp only [Payment.roundAt,idx]; omega
      have hidx_m : idx.val % 27 = (Fin.ofNat 27 (k / 5)).val := by
        simp only [idx]; omega
      have hr1 := Payment.recovers p3₁.x hind₁ idx
      have hr2 := Payment.recovers p3₂.x hind₂ idx
      rw [hidx_r,hidx_m] at hr1 hr2
      change Payment.coefficients p3₁.x f₁ idx = Payment.coefficients p3₂.x f₂ idx
      rw [hr1,hr2,hpoly]
  · -- r = 27 (m = 82)
    have hm : m.val = 82 := by rw [hloc.1]; decide
    have hn : n = 2400 := by unfold Exchange.shape at hshape; simp at hshape; exact hshape.2
    have hk' : k < 600 := by rw [ite_eq_right (by decide : (27 : ℕ) ≠ 33),hn] at hk; omega
    have hcopy : copyCh e r₁ = copyCh e r₂ := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have hx := hx_all (by omega)
    simp only [realArithNK,show (27 : ℕ) ≤ 30 by decide,if_true,show (27 : ℕ) ≠ 16 by decide,
      show ¬(27 < 27) by decide,show (27 : ℕ) ≠ 30 by decide,if_false,zero_add]
    apply congrArg (Base.proj (Fin.ofNat 5 k))
    have hrow_lt : k / 5 / 30 < 4 := by omega
    unfold answerAt
    by_cases hc : (Fin.ofNat 30 (k / 5)).val < 27
    · rw [dite_eq_left hc,dite_eq_left hc]
      have hlt : (Fin.ofNat 92 (k / 5 / 30 + 1)).val = k / 5 / 30 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      exact baseWeightNK_eq _ _ _ _ _ (by omega) (by omega) (fun j => by
        rw [hlt]; exact W_smallNK_eq (p₁ := pts5of3 (Wire.points e (challenges r₁))) (p₂ := pts5of3 (Wire.points e (challenges r₂))) _ j (by omega) (fun _ => hx) (fun h => by omega))
    · rw [dite_eq_right hc,dite_eq_right hc,hcopy]
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl; intro j _
      have hr : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + k / 5 / 30 + 1)).val =
          92 * ((Fin.ofNat 30 (k / 5)).val - 27) + k / 5 / 30 + 1 :=
        Nat.mod_eq_of_lt (by have := (Fin.ofNat 30 (k / 5)).isLt; omega)
      have h276 : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + k / 5 / 30 + 1)).val < 276 := by
        rw [hr]; have := (Fin.ofNat 30 (k / 5)).isLt; omega
      have hmod : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + k / 5 / 30 + 1)).val % 92 =
          k / 5 / 30 + 1 := by rw [hr]; omega
      simp only [jointMatrixNK,ite_eq_left h276,hmod]
      rw [W_smallNK_eq (p₁ := pts5of3 (Wire.points e (challenges r₁))) (p₂ := pts5of3 (Wire.points e (challenges r₂))) _ _ (by omega) (fun _ => hx) (fun h => by omega)]
  · -- r = 30 (m = 133)
    have hm : m.val = 133 := by rw [hloc.1]; decide
    have hn : n = 1800 := by unfold Exchange.shape at hshape; simp at hshape; exact hshape.2
    have hk' : k < 450 := by rw [ite_eq_right (by decide : (30 : ℕ) ≠ 33),hn] at hk; omega
    have hcopy : copyCh e r₁ = copyCh e r₂ := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have ht := ht_all (by omega)
    simp only [realArithNK,show (30 : ℕ) ≤ 30 by decide,if_true,show (30 : ℕ) ≠ 16 by decide,
      show ¬(30 < 27) by decide,if_false]
    apply congrArg (Base.proj (Fin.ofNat 5 k))
    have hrow_lt : k / 5 / 30 < 3 := by omega
    unfold answerAt
    by_cases hc : (Fin.ofNat 30 (k / 5)).val < 27
    · rw [dite_eq_left hc,dite_eq_left hc]
      have hlt : (Fin.ofNat 92 (4 + k / 5 / 30 + 1)).val = 5 + k / 5 / 30 :=
        (Nat.mod_eq_of_lt (by omega)).trans (by omega)
      exact baseWeightNK_eq _ _ _ _ _ (by omega) (by omega) (fun j => by
        rw [hlt]; exact W_smallNK_eq (p₁ := pts5of3 (Wire.points e (challenges r₁))) (p₂ := pts5of3 (Wire.points e (challenges r₂))) _ j (by omega) (fun h => by omega) (fun _ => ht))
    · rw [dite_eq_right hc,dite_eq_right hc,hcopy]
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl; intro j _
      have hr : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + (4 + k / 5 / 30) + 1)).val =
          92 * ((Fin.ofNat 30 (k / 5)).val - 27) + 5 + k / 5 / 30 :=
        (Nat.mod_eq_of_lt (by have := (Fin.ofNat 30 (k / 5)).isLt; omega)).trans (by omega)
      have h276 : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + (4 + k / 5 / 30) + 1)).val < 276 := by
        rw [hr]; have := (Fin.ofNat 30 (k / 5)).isLt; omega
      have hmod : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + (4 + k / 5 / 30) + 1)).val % 92 =
          5 + k / 5 / 30 := by rw [hr]; omega
      simp only [jointMatrixNK,ite_eq_left h276,hmod]
      rw [W_smallNK_eq (p₁ := pts5of3 (Wire.points e (challenges r₁))) (p₂ := pts5of3 (Wire.points e (challenges r₂))) _ _ (by omega) (fun h => by omega) (fun _ => ht)]
  · -- r = 32 (m = 196)
    have hm : m.val = 196 := by rw [hloc.1]; decide
    have hn : n = 240 := by unfold Exchange.shape at hshape; simp at hshape; exact hshape.2
    have hk' : k < 60 := by rw [ite_eq_right (by decide : (32 : ℕ) ≠ 33),hn] at hk; omega
    have hcopy := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have hmix := mixers_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hx := hx_all (by omega)
    have ht := ht_all (by omega)
    have hg := points_g_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hkap := points_kappa_eq e (hopen ⟨194,by decide⟩ (by change 194 < m.val; omega)
      (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    simp only [realArithNK,show ¬(32 ≤ 30) by decide,if_false,wideNK,if_true,hcopy,hmix]
    apply congrArg (limb k)
    have hdeg : Wire.degree (k / 10) < 7 := by unfold Wire.degree; split_ifs <;> omega
    have hC_lt : Dependence.C (Wire.degree (k / 10)) < 254 := by unfold Dependence.C; omega
    have hC_ge : 92 ≤ Dependence.C (Wire.degree (k / 10)) := by unfold Dependence.C; omega
    have hC_ge2 : 148 ≤ Dependence.C (Wire.degree (k / 10)) - 92 := by unfold Dependence.C; omega
    have hC_even : (Dependence.C (Wire.degree (k / 10)) - 92) % 2 = 0 := by unfold Dependence.C; omega
    have hq_eq : batchRest (Wire.points e (challenges r₁)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) =
        batchRest (Wire.points e (challenges r₂)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) := by
      unfold batchRest; rw [hg]
    rw [hq_eq]
    simp only [V2.ZK5.Concrete.Dependence.read, V2.ZK3.Concrete.Dependence.read,LinearMap.proj_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct,Nat.mod_eq_of_lt hC_lt]
    apply Finset.sum_congr rfl; intro j _
    refine congrArg (· * _) ?_
    simp only [unrestrictedNK,ite_eq_right (show ¬Dependence.C (Wire.degree (k / 10)) < 92 by omega),
      L_NK,ite_eq_right (show ¬Dependence.C (Wire.degree (k / 10)) - 92 < 64 by omega),
      ite_eq_right (show ¬Dependence.C (Wire.degree (k / 10)) - 92 < 148 by omega),ite_eq_left hC_even]
    split_ifs
    · rw [dualWeightNK_eq (p₁ := pts5of3 (Wire.points e (challenges r₁))) (p₂ := pts5of3 (Wire.points e (challenges r₂))) hx ht hkap]
    · rfl
  · -- r = 33 (m = 200)
    have hm : m.val = 200 := by rw [hloc.1]; decide
    have hk' : k < 60 := by rw [ite_eq_left rfl] at hk; exact hk
    have hcopy := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have hmix := mixers_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hx := hx_all (by omega)
    have ht := ht_all (by omega)
    have hg := points_g_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hkap := points_kappa_eq e (hopen ⟨194,by decide⟩ (by change 194 < m.val; omega)
      (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    have halpha := points_alpha_eq e
      (hopen ⟨197,by decide⟩ (by change 197 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
      (hopen ⟨198,by decide⟩ (by change 198 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    simp only [realArithNK,show ¬(33 ≤ 30) by decide,show (33 : ℕ) ≠ 32 by decide,if_false,wideNK,
      if_true,hcopy,hmix]
    apply congrArg (limb k)
    have hdeg : Wire.degree (k / 10) < 7 := by unfold Wire.degree; split_ifs <;> omega
    have hE_lt : Dependence.E (Wire.degree (k / 10)) < 254 := by unfold Dependence.E; omega
    have hE_ge2 : 148 ≤ Dependence.E (Wire.degree (k / 10)) - 92 := by unfold Dependence.E; omega
    have hE_odd : (Dependence.E (Wire.degree (k / 10)) - 92) % 2 ≠ 0 := by unfold Dependence.E; omega
    have hq_eq : batchRest (Wire.points e (challenges r₁)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) =
        batchRest (Wire.points e (challenges r₂)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) := by
      unfold batchRest; rw [hg]
    rw [hq_eq]
    simp only [V2.ZK5.Concrete.Dependence.read, V2.ZK3.Concrete.Dependence.read,LinearMap.proj_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct,Nat.mod_eq_of_lt hE_lt]
    apply Finset.sum_congr rfl; intro j _
    refine congrArg (· * _) ?_
    simp only [unrestrictedNK,ite_eq_right (show ¬Dependence.E (Wire.degree (k / 10)) < 92 by unfold Dependence.E; omega),
      L_NK,ite_eq_right (show ¬Dependence.E (Wire.degree (k / 10)) - 92 < 64 by omega),
      ite_eq_right (show ¬Dependence.E (Wire.degree (k / 10)) - 92 < 148 by omega),ite_eq_right hE_odd]
    split_ifs
    · rw [show (pts5of3 (Wire.points e (challenges r₁))).alpha = (pts5of3 (Wire.points e (challenges r₂))).alpha from halpha, dualNK_eq (p₁ := pts5of3 (Wire.points e (challenges r₁))) (p₂ := pts5of3 (Wire.points e (challenges r₂))) hx ht hkap halpha]
    · rfl
  · -- r = 34 (m = 204)
    have hm : m.val = 204 := by rw [hloc.1]; decide
    have hn : n = 2560 := by unfold Exchange.shape at hshape; simp at hshape; exact hshape.2
    have hk' : k < 640 := by rw [ite_eq_right (by decide : (34 : ℕ) ≠ 33),hn] at hk; omega
    have hcopy := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have hmix := mixers_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hg := points_g_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have halpha := points_alpha_eq e
      (hopen ⟨197,by decide⟩ (by change 197 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
      (hopen ⟨198,by decide⟩ (by change 198 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    have hbeta := points_beta_eq e
      (hopen ⟨201,by decide⟩ (by change 201 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
      (hopen ⟨202,by decide⟩ (by change 202 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    simp only [realArithNK,show ¬(34 ≤ 30) by decide,show (34 : ℕ) ≠ 32 by decide,
      show (34 : ℕ) ≠ 33 by decide,if_false,wideNK,if_true,hcopy,hmix]
    apply congrArg (limb k)
    have hq_eq : batchRest (Wire.points e (challenges r₁)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) =
        batchRest (Wire.points e (challenges r₂)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) := by
      unfold batchRest; rw [hg]
    rw [hq_eq]
    have hlt : 92 + k / 10 < 254 := by omega
    have h64 : k / 10 < 64 := by omega
    simp only [foldedMessage,V2.ZK5.Concrete.Dependence.read, V2.ZK3.Concrete.Dependence.read,LinearMap.proj_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct,Nat.mod_eq_of_lt hlt]
    apply Finset.sum_congr rfl; intro j _
    refine congrArg (· * _) ?_
    simp only [unrestrictedNK,ite_eq_right (show ¬92 + k / 10 < 92 by omega),
      Nat.add_sub_cancel_left,L_NK,ite_eq_left h64,show (pts5of3 (Wire.points e (challenges r₁))).alpha = (pts5of3 (Wire.points e (challenges r₂))).alpha from halpha, show (pts5of3 (Wire.points e (challenges r₁))).beta = (pts5of3 (Wire.points e (challenges r₂))).beta from hbeta]
  · -- r = 49 (m = 224)
    have hm : m.val = 224 := by rw [hloc.1]; decide
    have hcopy := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have hmix := mixers_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hx := hx_all (by omega)
    have ht := ht_all (by omega)
    have hg := points_g_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hkap := points_kappa_eq e (hopen ⟨194,by decide⟩ (by change 194 < m.val; omega)
      (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    have halpha := points_alpha_eq e
      (hopen ⟨197,by decide⟩ (by change 197 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
      (hopen ⟨198,by decide⟩ (by change 198 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    have hbeta := points_beta_eq e
      (hopen ⟨201,by decide⟩ (by change 201 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
      (hopen ⟨202,by decide⟩ (by change 202 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    have hscan_eq : chooseSet (challenges r₁).1.2 = chooseSet (challenges r₂).1.2 := by
      apply scanStable e
      intro j hj
      apply hagree (Schedule.number (.inr (.inl j))) (by simp only [Schedule.number]; omega)
      rw [TrialHash.openSlot,(squeezeSlots _ 0 0 j).2,ite_eq_left (Fin.le_def.mp hj)]
      exact nofun
    have hseq : V2.ZK3.Honest.Trial.Lines.sequence (challenges r₁) = V2.ZK3.Honest.Trial.Lines.sequence (challenges r₂) := by
      apply sequenceStable e r₁ r₂ (by rw [hscan_eq]; exact hscan (by omega))
      intro j hj
      apply hagree (Schedule.number (.inr (.inl j))) (by simp only [Schedule.number]; omega)
      rw [TrialHash.openSlot,(squeezeSlots _ 0 0 j).2,ite_eq_left (Fin.le_def.mp hj)]
      exact nofun
    have h222 : Wire.scalar e r₁ 222 = Wire.scalar e r₂ 222 := hs 222 (by omega) (Or.inr (Or.inr (by omega)))
    simp only [realArithNK,show ¬(49 ≤ 30) by decide,show (49 : ℕ) ≠ 32 by decide,
      show (49 : ℕ) ≠ 33 by decide,show (49 : ℕ) ≠ 34 by decide,if_false,wideNK,if_true,hcopy,hmix]
    apply congrArg (limb k)
    have hq_eq : batchRest (Wire.points e (challenges r₁)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) =
        batchRest (Wire.points e (challenges r₂)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) := by
      unfold batchRest; rw [hg]
    rw [hq_eq]
    unfold claimsNK dot64
    apply Finset.sum_congr rfl; intro j hj
    have hj64 : j < 64 := Finset.mem_range.mp hj
    let qv := batchRest (Wire.points e (challenges r₂)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) +
      batchBase (mixers e r₂) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)
    have hfm : foldedMessage ((unrestrictedNK (pts5of3 (Wire.points e (challenges r₁)))).mulVecLin qv) j =
        foldedMessage ((unrestrictedNK (pts5of3 (Wire.points e (challenges r₂)))).mulVecLin qv) j := by
      simp only [foldedMessage,V2.ZK5.Concrete.Dependence.read, V2.ZK3.Concrete.Dependence.read,LinearMap.proj_apply,Matrix.mulVecLin_apply,
        Matrix.mulVec,dotProduct,Nat.mod_eq_of_lt (show 92 + j < 254 by omega)]
      apply Finset.sum_congr rfl; intro i _
      refine congrArg (· * _) ?_
      simp only [unrestrictedNK,ite_eq_right (show ¬92 + j < 92 by omega),
        Nat.add_sub_cancel_left,L_NK,ite_eq_left hj64,show (pts5of3 (Wire.points e (challenges r₁))).alpha = (pts5of3 (Wire.points e (challenges r₂))).alpha from halpha, show (pts5of3 (Wire.points e (challenges r₁))).beta = (pts5of3 (Wire.points e (challenges r₂))).beta from hbeta]
    rw [show batchRest (Wire.points e (challenges r₂)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) +
      batchBase (mixers e r₂) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) = qv from rfl,hfm]
    refine congrArg (_ * ·) ?_
    split_ifs
    · unfold relationWeightNK
      refine congrArg (· / 16) ?_
      apply Finset.sum_congr rfl; intro s _
      rw [dualWeightNK_eq (p₁ := pts5of3 (Wire.points e (challenges r₁))) (p₂ := pts5of3 (Wire.points e (challenges r₂))) hx ht hkap,show (pts5of3 (Wire.points e (challenges r₁))).alpha = (pts5of3 (Wire.points e (challenges r₂))).alpha from halpha, show (pts5of3 (Wire.points e (challenges r₁))).beta = (pts5of3 (Wire.points e (challenges r₂))).beta from hbeta]
    · unfold queryWeight
      apply Finset.sum_congr rfl; intro i _
      rw [h222,hseq]
  · -- 50 ≤ r ≤ 55 (m = 224 + 3 * (r - 49) = 227 + 3 * (r - 50))
    have hm : m.val = 224 + 3 * (r - 49) := by
      rw [hloc.1]; unfold locateRow
      simp only [show ¬(r ≤ 27) by omega,show r ≠ 30 by omega,show r ≠ 31 by omega,
        show r ≠ 32 by omega,show r ≠ 33 by omega,show r ≠ 34 by omega,show r ≠ 35 by omega,if_false]
    have hcopy := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have hmix := mixers_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hx := hx_all (by omega)
    have ht := ht_all (by omega)
    have hg := points_g_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hkap := points_kappa_eq e (hopen ⟨194,by decide⟩ (by change 194 < m.val; omega)
      (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    have halpha := points_alpha_eq e
      (hopen ⟨197,by decide⟩ (by change 197 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
      (hopen ⟨198,by decide⟩ (by change 198 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    have hbeta := points_beta_eq e
      (hopen ⟨201,by decide⟩ (by change 201 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
      (hopen ⟨202,by decide⟩ (by change 202 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    have hscan_eq : chooseSet (challenges r₁).1.2 = chooseSet (challenges r₂).1.2 := by
      apply scanStable e
      intro j hj
      apply hagree (Schedule.number (.inr (.inl j))) (by simp only [Schedule.number]; omega)
      rw [TrialHash.openSlot,(squeezeSlots _ 0 0 j).2,ite_eq_left (Fin.le_def.mp hj)]
      exact nofun
    have hseq : V2.ZK3.Honest.Trial.Lines.sequence (challenges r₁) = V2.ZK3.Honest.Trial.Lines.sequence (challenges r₂) := by
      apply sequenceStable e r₁ r₂ (by rw [hscan_eq]; exact hscan (by omega))
      intro j hj
      apply hagree (Schedule.number (.inr (.inl j))) (by simp only [Schedule.number]; omega)
      rw [TrialHash.openSlot,(squeezeSlots _ 0 0 j).2,ite_eq_left (Fin.le_def.mp hj)]
      exact nofun
    have h222 : Wire.scalar e r₁ 222 = Wire.scalar e r₂ 222 := hs 222 (by omega) (Or.inr (Or.inr (by omega)))
    have h225 : Wire.scalar e r₁ 225 = Wire.scalar e r₂ 225 := hs 225 (by omega) (Or.inr (Or.inr (by omega)))
    simp only [realArithNK,show ¬(r ≤ 30) by omega,show r ≠ 32 by omega,show r ≠ 33 by omega,
      show r ≠ 34 by omega,show r ≠ 49 by omega,if_false,wideNK,hcopy,hmix]
    apply congrArg (limb k)
    have hq_eq : batchRest (Wire.points e (challenges r₁)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) =
        batchRest (Wire.points e (challenges r₂)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) := by
      unfold batchRest; rw [hg]
    rw [hq_eq]
    have hred : ∀ (f₁ f₂ : ℕ → G) (steps : ℕ), steps ≤ r - 50 →
        (∀ j, j < 64 → f₁ j = f₂ j) →
        ∀ j, j < 64 / 2 ^ steps →
          reducePairs e r₁ f₁ steps j = reducePairs e r₂ f₂ steps j := by
      intro f₁ f₂ steps
      induction steps with
      | zero =>
        intro _ hf j hj; exact hf j hj
      | succ s ih =>
        intro hle hf j hj
        unfold reducePairs
        have hstep_slot : 228 + 3 * s < m.val := by omega
        have hsc : Wire.scalar e r₁ (228 + 3 * s) = Wire.scalar e r₂ (228 + 3 * s) :=
          hs (228 + 3 * s) hstep_slot (Or.inr (Or.inr (by omega)))
        have h2j : 2 * j < 64 / 2 ^ s := by
          rw [Nat.pow_succ] at hj
          have : 64 / (2 ^ s * 2) = (64 / 2 ^ s) / 2 := (Nat.div_div_eq_div_mul 64 (2 ^ s) 2).symm
          omega
        have h2j1 : 2 * j + 1 < 64 / 2 ^ s := by
          rw [Nat.pow_succ] at hj
          have : 64 / (2 ^ s * 2) = (64 / 2 ^ s) / 2 := (Nat.div_div_eq_div_mul 64 (2 ^ s) 2).symm
          omega
        rw [ih (by omega) hf (2 * j) h2j,ih (by omega) hf (2 * j + 1) h2j1,hsc]
    let qv := batchRest (Wire.points e (challenges r₂)) (jointVecNK e d (actOf (X d) (copyCh e r₂))) +
      batchBase (mixers e r₂) (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)
    have hfm_eq : ∀ j, j < 64 →
        foldedMessage ((unrestrictedNK (pts5of3 (Wire.points e (challenges r₁)))).mulVecLin qv) j =
        foldedMessage ((unrestrictedNK (pts5of3 (Wire.points e (challenges r₂)))).mulVecLin qv) j := by
      intro j hj64
      simp only [foldedMessage,V2.ZK5.Concrete.Dependence.read, V2.ZK3.Concrete.Dependence.read,LinearMap.proj_apply,Matrix.mulVecLin_apply,
        Matrix.mulVec,dotProduct,Nat.mod_eq_of_lt (show 92 + j < 254 by omega)]
      apply Finset.sum_congr rfl; intro i _
      refine congrArg (· * _) ?_
      simp only [unrestrictedNK,ite_eq_right (show ¬92 + j < 92 by omega),
        Nat.add_sub_cancel_left,L_NK,ite_eq_left hj64,show (pts5of3 (Wire.points e (challenges r₁))).alpha = (pts5of3 (Wire.points e (challenges r₂))).alpha from halpha, show (pts5of3 (Wire.points e (challenges r₁))).beta = (pts5of3 (Wire.points e (challenges r₂))).beta from hbeta]
    have hdv_eq : ∀ j, j < 64 →
        dualVectorNK (pts5of3 (Wire.points e (challenges r₁))) (challenges r₁) e r₁ j =
        dualVectorNK (pts5of3 (Wire.points e (challenges r₂))) (challenges r₂) e r₂ j := by
      intro j _
      unfold dualVectorNK relationWeightNK Wire.queryWeight
      rw [h225,h222,hseq]
      refine congrArg (· + _) ?_
      refine congrArg (· / 16) ?_
      apply Finset.sum_congr rfl; intro s _
      rw [dualWeightNK_eq (p₁ := pts5of3 (Wire.points e (challenges r₁))) (p₂ := pts5of3 (Wire.points e (challenges r₂))) hx ht hkap,show (pts5of3 (Wire.points e (challenges r₁))).alpha = (pts5of3 (Wire.points e (challenges r₂))).alpha from halpha, show (pts5of3 (Wire.points e (challenges r₁))).beta = (pts5of3 (Wire.points e (challenges r₂))).beta from hbeta]
    unfold certificateAtNK
    apply Finset.sum_congr rfl; intro j hj
    have hj_lt : j < 32 / 2 ^ (r - 50) := Finset.mem_range.mp hj
    have hpow : 2 ^ (r - 50) ∣ 32 := by
      have : r - 50 ≤ 5 := by omega
      interval_cases (r - 50) <;> decide
    have h2j : 2 * j < 64 / 2 ^ (r - 50) := by
      have : 64 / 2 ^ (r - 50) = 2 * (32 / 2 ^ (r - 50)) := by
        rw [show (64 : ℕ) = 2 * 32 by decide,Nat.mul_div_assoc 2 hpow]
      omega
    have h2j1 : 2 * j + 1 < 64 / 2 ^ (r - 50) := by
      have : 64 / 2 ^ (r - 50) = 2 * (32 / 2 ^ (r - 50)) := by
        rw [show (64 : ℕ) = 2 * 32 by decide,Nat.mul_div_assoc 2 hpow]
      omega
    rw [hred _ _ (r - 50) le_rfl hfm_eq (2 * j) h2j,
      hred _ _ (r - 50) le_rfl hdv_eq (2 * j) h2j,
      hred _ _ (r - 50) le_rfl hfm_eq (2 * j + 1) h2j1,
      hred _ _ (r - 50) le_rfl hdv_eq (2 * j + 1) h2j1]


#print axioms realArithNK_second_causal
#print axioms backward10NK_indep
#print axioms realArithNK_body_causal

end V2.NKWallet.Join.RealCausalNK
