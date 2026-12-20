import Priv.P14.Attempted
import Priv.P14.History
import P8.Total

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Honest
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace Joint
open TrialHash Sound.RO.Exchange.Strict.Sequential Concrete Concrete.Fibre

attribute [local irreducible] Concrete.column Concrete.blocks Concrete.corrected Concrete.full

/-! ### Payment validity and causal evaluation of `realArith`

A valid masked payment witness satisfies all 33 payment AIR and copy-argument row
constraints and all 4 helper column sum constraints on `realTrace t x (actOf x z)`
for every free-mask vector `x : V M 8250` and copy challenges `z`. Under this
condition, the sumcheck initial claim absorbed at row 16 (`slot 49`) equals the
mask polynomial's boolean-hypercube sum, independent of `η` (`slot 50`) and the
sumcheck challenges `p.x` (`slots 53..80`). Every other row and tree of `realArith`
likewise depends only on transcript slots strictly prior to its execution tick. -/

def ValidPayment (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn) : Prop :=
  ∀ (x : V M 8250) (z : IOP.Challenges F),
    (∀ r : IOP.Row, ∀ j : Fin 33,
      Payment.rows a.statement z (realTrace t x (actOf x z)) r j = 0) ∧
    (∀ j : Fin 4, Payment.sums (realTrace t x (actOf x z)) j = 0)

/-! #### 1. Lifting `Trial.vary` to a full trace for sumcheck causality -/

def maskCoeffVec (m : V F 280) : Fin 1024 → F := fun r =>
  ∑ i : Fin 10, ∑ j : Fin 28,
    if r.val = Concrete.maskIndex i.val j.val then
      (if h : j.val = 0 then m ⟨270 + i.val,by omega⟩
       else m ⟨27 * i.val + (j.val - 1),by omega⟩)
    else 0

def fullTrace (p : Points) (fix : Trial.Fixed) (u : (Concrete.blocks p).balanced Concrete.balance) :
    IOP.Trace F := fun c r =>
  if c.val < 27 then fix.t c r
  else if c.val = 27 then
    fix.t 27 r + ∑ j : Fin 817,
      if (Payment.number r).val = Concrete.column Concrete.inactive j.val then
        u.val.1 ⟨j.val,by omega⟩
      else 0
  else if c.val = 28 then
    fix.t 28 r + ∑ j : Fin 817,
      if (Payment.number r).val = Concrete.column Concrete.inactive j.val then
        u.val.1 ⟨817 + j.val,by omega⟩
      else 0
  else maskCoeffVec u.val.2 (Payment.number r)

theorem inactive_col_is_inactive (j : Fin 817) :
    Concrete.inactive (Concrete.column Concrete.inactive j.val) = true := by
  have h := (Concrete.column_spec Concrete.inactive j.val).2
  rcases h with h0 | h1
  · rw [h0]; decide
  · exact h1

theorem balance_helper_sum (p : Points) (u : (Concrete.blocks p).balanced Concrete.balance)
    (b : Fin 2) : ∑ j : Fin 817, u.val.1 ⟨817 * b.val + j.val,by omega⟩ = 0 := by
  have hbal : Concrete.balance ((Concrete.blocks p).random u.val) ⟨b.val,by omega⟩ = 0 :=
    congrFun u.property ⟨b.val,by omega⟩
  have ev : Concrete.balance ((Concrete.blocks p).random u.val) ⟨b.val,by omega⟩ =
      (∑ k : Fin 2378, jointMatrix p ⟨92 * b.val,by omega⟩ (spareCol k) * u.val.1 k) +
      (∑ k : Fin 280, jointMatrix p ⟨92 * b.val,by omega⟩ (maskCol k) * u.val.2 k) := by
    simp only [Concrete.balance,LinearMap.pi_apply,LinearMap.proj_apply,Blocks.random,
      LinearMap.coprod_apply,Concrete.blocks,Pi.add_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct,restrictCols]
  rw [ev] at hbal
  have hmask : ∑ k : Fin 280, jointMatrix p ⟨92 * b.val,by omega⟩ (maskCol k) * u.val.2 k = 0 := by
    apply Finset.sum_eq_zero; intro k _
    have hge : 2048 ≤ (maskCol k).val := by
      unfold maskCol; split_ifs <;> simp only <;> omega
    have hlt : (maskCol k).val < 3072 := (maskCol k).isLt
    have hdiv : (maskCol k).val / 1024 = 2 := by omega
    have hne : (92 * b.val) / 92 ≠ (maskCol k).val / 1024 := by omega
    simp only [jointMatrix,if_pos (show 92 * b.val < 276 by omega),if_neg hne,zero_mul]
  rw [hmask,add_zero] at hbal
  have hspare : (∑ k : Fin 2378, jointMatrix p ⟨92 * b.val,by omega⟩ (spareCol k) * u.val.1 k) =
      ∑ j : Fin 817, u.val.1 ⟨817 * b.val + j.val,by omega⟩ := by
    have split1 : ∀ k : Fin 2378,
        jointMatrix p ⟨92 * b.val,by omega⟩ (spareCol k) * u.val.1 k =
        if 817 * b.val ≤ k.val ∧ k.val < 817 * (b.val + 1) then u.val.1 k else 0 := by
      intro k
      simp only [jointMatrix,if_pos (show 92 * b.val < 276 by omega),
        show 92 * b.val / 92 = b.val by omega,show 92 * b.val % 92 = 0 by omega,W,if_true]
      by_cases hlt1634 : k.val < 1634
      · have hcol : (spareCol k).val = 1024 * (k.val / 817) + Concrete.column Concrete.inactive (k.val % 817) := by
          simp only [spareCol,dif_pos hlt1634]
        have hcs := (Concrete.column_spec Concrete.inactive (k.val % 817)).1
        have hdiv : (spareCol k).val / 1024 = k.val / 817 := by rw [hcol]; omega
        have hmod : (spareCol k).val % 1024 = Concrete.column Concrete.inactive (k.val % 817) := by rw [hcol]; omega
        rw [hdiv,hmod]
        by_cases hb : b.val = k.val / 817
        · have hrange : 817 * b.val ≤ k.val ∧ k.val < 817 * (b.val + 1) := by omega
          have hin : Concrete.inactive (Concrete.column Concrete.inactive (k.val % 817)) = true :=
            inactive_col_is_inactive ⟨k.val % 817,Nat.mod_lt _ (by decide)⟩
          rw [if_pos hb,if_pos hin,one_mul,if_pos hrange]
        · have hnr : ¬(817 * b.val ≤ k.val ∧ k.val < 817 * (b.val + 1)) := by omega
          rw [if_neg hb,zero_mul,if_neg hnr]
      · have hcol : (spareCol k).val = 2048 + (Concrete.spareIndex ⟨k.val - 1634,by omega⟩).val := by
          simp only [spareCol,dif_neg hlt1634]
        have hlt2 : (Concrete.spareIndex ⟨k.val - 1634,by omega⟩).val < 1024 :=
          (Concrete.spareIndex _).isLt
        have hdiv : (spareCol k).val / 1024 = 2 := by rw [hcol]; omega
        have hne : b.val ≠ (spareCol k).val / 1024 := by rw [hdiv]; omega
        have hnr : ¬(817 * b.val ≤ k.val ∧ k.val < 817 * (b.val + 1)) := by omega
        rw [if_neg hne,zero_mul,if_neg hnr]
    simp_rw [split1]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk => (⟨k.val - 817 * b.val,by
        have h := (Finset.mem_filter.mp hk).2; omega⟩ : Fin 817))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ eq
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      have hv : k₁.val - 817 * b.val = k₂.val - 817 * b.val := congrArg Fin.val eq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨817 * b.val + j.val,by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨by dsimp; omega,by dsimp; omega⟩⟩,?_⟩
      apply Fin.ext; simp only; omega
    · intro k hk
      have h1 := (Finset.mem_filter.mp hk).2
      exact congrArg u.val.1 (Fin.ext (by simp only; omega))
  rw [hspare] at hbal
  exact hbal

theorem fullTrace_openedAt_base (p : Points) (fix : Trial.Fixed)
    (u : (Concrete.blocks p).balanced Concrete.balance)
    (x : Payment.Point) (b : Fin 4) (c : Fin 27) :
    Payment.openedAt (fullTrace p fix u) x b (IOP.baseCol c) =
      Payment.openedAt fix.t x b (IOP.baseCol c) := by
  simp only [Payment.openedAt]
  apply Finset.sum_congr rfl
  intro j _
  have hlt : (IOP.baseCol c).val < 27 := c.isLt
  simp only [fullTrace,if_pos hlt]

theorem fullTrace_openedAt_helper (p : Points) (fix : Trial.Fixed)
    (u : (Concrete.blocks p).balanced Concrete.balance)
    (x : Payment.Point) (b : Fin 2) :
    Payment.openedAt (fullTrace p fix u) x 0 (if b = 0 then 27 else 28) =
      Payment.openedAt fix.t x 0 (if b = 0 then 27 else 28) +
        (if b = 0 then (Trial.variationAt p u x).1 else (Trial.variationAt p u x).2) := by
  have hcol : ∀ r, fullTrace p fix u (if b = 0 then 27 else 28) r =
      fix.t (if b = 0 then 27 else 28) r +
      ∑ j : Fin 817,
        if (Payment.number r).val = Concrete.column Concrete.inactive j.val then
          u.val.1 ⟨817 * b.val + j.val,by omega⟩
        else 0 := by
    intro r
    by_cases hb : b = 0
    · subst b
      simp only [if_true,fullTrace,show (27 : IOP.Col).val = 27 from rfl,
        show ¬(27 < 27) by decide,if_false,Fin.val_zero,mul_zero,zero_add]
    · have hb1 : b = 1 := Fin.ext (by have := b.isLt; have : b.val ≠ 0 := fun h => hb (Fin.ext h); omega)
      subst b
      simp only [show (1 : Fin 2) ≠ 0 by decide,if_false,fullTrace,
        show (28 : IOP.Col).val = 28 from rfl,show ¬(28 < 27) by decide,
        show (28 : ℕ) ≠ 27 by decide,if_true,Fin.val_one,mul_one]
  simp only [Payment.openedAt,hcol,add_mul,Finset.sum_add_distrib]
  refine congrArg (Payment.openedAt fix.t x 0 (if b = 0 then 27 else 28) + ·) ?_
  have hvar : (if b = 0 then (Trial.variationAt p u x).1 else (Trial.variationAt p u x).2) =
      ∑ j : Fin 817, Concrete.weights (Payment.pts x) 0 (Concrete.column Concrete.inactive j.val) *
        u.val.1 ⟨817 * b.val + j.val,by omega⟩ := by
    by_cases hb : b = 0
    · subst b
      simp only [if_true,Trial.variationAt,Trial.padding,LinearMap.pi_apply,LinearMap.prod_apply,
        Function.prod_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
        LinearMap.proj_apply,LinearMap.fst_apply,Submodule.subtype_apply,smul_eq_mul,
        Fin.val_zero,mul_zero,zero_add]
    · have hb1 : b = 1 := Fin.ext (by have := b.isLt; have : b.val ≠ 0 := fun h => hb (Fin.ext h); omega)
      subst b
      simp only [show (1 : Fin 2) ≠ 0 by decide,if_false,Trial.variationAt,Trial.padding,
        LinearMap.pi_apply,LinearMap.prod_apply,Function.prod_apply,LinearMap.sum_apply,
        LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.fst_apply,
        Submodule.subtype_apply,smul_eq_mul,Fin.val_one,mul_one]
  rw [hvar]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let r₀ : IOP.Row := Payment.number.symm ⟨Concrete.column Concrete.inactive j.val,
    (Concrete.column_spec _ _).1⟩
  rw [Finset.sum_eq_single r₀]
  · have hr₀ : (Payment.number r₀).val = Concrete.column Concrete.inactive j.val := by
      simp [r₀]
    rw [if_pos hr₀,hr₀,mul_comm]
    rfl
  · intro r _ hne
    have hnr : (Payment.number r).val ≠ Concrete.column Concrete.inactive j.val := by
      intro eq
      apply hne
      apply Payment.number.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext eq
    rw [if_neg hnr,zero_mul]
  · simp

theorem fullTrace_openedAt_mask (p : Points) (fix : Trial.Fixed)
    (u : (Concrete.blocks p).balanced Concrete.balance) (x : Payment.Point) :
    Payment.openedAt (fullTrace p fix u) x 3 29 = Payment.maskFunction u.val.2 x := by
  rw [Payment.maskValue]
  have hcol : ∀ i : Fin 10, ∀ j : Fin 28,
      fullTrace p fix u 29 (Payment.number.symm (Payment.wrap (Concrete.maskIndex i.val j.val))) =
        if h : j.val = 0 then u.val.2 ⟨270 + i.val,by omega⟩
        else u.val.2 ⟨27 * i.val + (j.val - 1),by omega⟩ := by
    intro i j
    have hlt : Concrete.maskIndex i.val j.val < 1024 := (Concrete.position i j).2
    have hwrap : (Payment.wrap (Concrete.maskIndex i.val j.val)).val = Concrete.maskIndex i.val j.val :=
      Nat.mod_eq_of_lt hlt
    simp only [fullTrace,show (29 : IOP.Col).val = 29 from rfl,
      show ¬(29 < 27) by decide,show (29 : ℕ) ≠ 27 by decide,show (29 : ℕ) ≠ 28 by decide,
      if_false,Equiv.apply_symm_apply,maskCoeffVec,hwrap]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro j' _ hne
        rw [if_neg (fun eq => hne (Concrete.unique i i j j' eq).2.symm)]
      · simp
    · intro i' _ hne
      apply Finset.sum_eq_zero; intro j' _
      rw [if_neg (fun eq => hne (Concrete.unique i i' j j' eq).1.symm)]
    · simp
  simp_rw [hcol]
  have hsplit : ∀ i : Fin 10,
      (∑ j : Fin 28, (if h : j.val = 0 then u.val.2 ⟨270 + i.val,by omega⟩
        else u.val.2 ⟨27 * i.val + (j.val - 1),by omega⟩) * x i ^ j.val) =
      u.val.2 ⟨270 + i.val,by omega⟩ +
      ∑ k : Fin 27, u.val.2 ⟨27 * i.val + k.val,by omega⟩ * x i ^ (k.val + 1) := by
    intro i
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,dite_true,pow_zero,mul_one,Fin.val_succ,Nat.add_eq_zero_iff,
      one_ne_zero,and_false,dite_false,Nat.add_sub_cancel]
  simp_rw [hsplit,Finset.sum_add_distrib]
  simp only [Payment.maskFunction,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Payment.mono]
  refine congrArg ((∑ i : Fin 10, u.val.2 ⟨270 + i.val,by omega⟩) + ·) ?_
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 10) (n := 27)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  have heq : (finProdFinEquiv (i,k)).val = 27 * i.val + k.val := by
    simp [finProdFinEquiv]; omega
  have hr : Payment.roundAt (finProdFinEquiv (i,k)) = i := by
    apply Fin.ext; simp only [Payment.roundAt,heq]; omega
  have hm : (finProdFinEquiv (i,k)).val % 27 = k.val := by rw [heq]; omega
  rw [hr,hm]
  exact congrArg (· * x i ^ (k.val + 1)) (congrArg u.val.2 (Fin.ext heq.symm))

theorem terminalAt_vary_eq_summand (s : Payment.Statement) (p : Points)
    (fix : Trial.Fixed) (ht29 : ∀ r, fix.t 29 r = 0)
    (u : (Concrete.blocks p).balanced Concrete.balance) (η : F) (x : Payment.Point) :
    Payment.terminalAt s fix.z fix.theta fix.y fix.mu η x (Trial.vary p fix u x) =
      Payment.summand s (fullTrace p fix u) fix.z fix.theta fix.y fix.mu η x := by
  have h29 : Payment.openedAt fix.t x 3 29 = 0 := by
    simp only [Payment.openedAt,ht29,zero_mul,Finset.sum_const_zero]
  have ha3 : Trial.vary p fix u x 3 29 = Payment.openedAt (fullTrace p fix u) x 3 29 := by
    rw [fullTrace_openedAt_mask p fix u x]
    simp only [Trial.vary,show (3 : Fin 4) ≠ 0 by decide,false_and,if_false,and_self,if_true,h29,zero_add]
  have ha27 : Trial.vary p fix u x 0 27 = Payment.openedAt (fullTrace p fix u) x 0 27 := by
    have h := fullTrace_openedAt_helper p fix u x 0
    simp only [if_true] at h
    rw [h]
    simp only [Trial.vary,and_self,if_true]
  have ha28 : Trial.vary p fix u x 0 28 = Payment.openedAt (fullTrace p fix u) x 0 28 := by
    have h := fullTrace_openedAt_helper p fix u x 1
    simp only [show (1 : Fin 2) ≠ 0 by decide,if_false] at h
    rw [h]
    simp only [Trial.vary,show (28 : IOP.Col) ≠ 27 by decide,and_false,if_false,and_self,if_true]
  have hbase : ∀ b (c : Fin 27), Trial.vary p fix u x b (IOP.baseCol c) =
      Payment.openedAt (fullTrace p fix u) x b (IOP.baseCol c) := by
    intro b c
    rw [fullTrace_openedAt_base p fix u x b c]
    have hne (k : IOP.Col) (hk : 27 ≤ k.val) : IOP.baseCol c ≠ k :=
      fun he => (show c.val ≠ k.val by omega) (congrArg Fin.val he)
    simp only [Trial.vary,hne 27 (by decide),hne 28 (by decide),hne 29 (by decide),
      and_false,if_false,add_zero]
  have hat : Payment.atPoint s fix.z x (Trial.vary p fix u x) =
      Payment.atPoint s fix.z x (Payment.openedAt (fullTrace p fix u) x) := by
    funext j
    unfold Payment.atPoint Payment.helperAt Payment.atSlot
    simp only [hbase,ha27,ha28]
  unfold Payment.summand Payment.terminalAt
  rw [ha3,ha27,ha28,hat]

theorem fullTrace_rows_zero (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (hv : ValidPayment a t actOf) (e : Fin orderF ≃ F) (p : Points)
    (x : V M 8250) (raw : Prefix) (u : (Concrete.blocks p).balanced Concrete.balance)
    (r : IOP.Row) (j : Fin 33) :
    let act := actOf x (copyCh e raw)
    let fix := realFixed e t x raw act
    Payment.rows a.statement fix.z (fullTrace p fix u) r j = 0 := by
  intro act fix
  have hbase : Payment.base (fullTrace p fix u) = Payment.base fix.t := by
    funext c r'
    simp only [Payment.base,fullTrace,if_pos (show (IOP.baseCol c).val < 27 from c.isLt)]
  have hact_eq : Concrete.inactive (Payment.number r).val = false →
      fullTrace p fix u 27 r = fix.t 27 r ∧ fullTrace p fix u 28 r = fix.t 28 r := by
    intro ha
    have hzero : ∀ b : Fin 2, (∑ k : Fin 817,
        if (Payment.number r).val = Concrete.column Concrete.inactive k.val then
          u.val.1 ⟨817 * b.val + k.val,by omega⟩
        else 0) = 0 := by
      intro b
      apply Finset.sum_eq_zero; intro k _
      rw [if_neg]
      intro eq
      have hi := inactive_col_is_inactive k
      rw [← eq,ha] at hi
      contradiction
    constructor
    · simp only [fullTrace,show (27 : IOP.Col).val = 27 from rfl,
        show ¬(27 < 27) by decide,if_false,if_true]
      simpa only [Fin.val_zero,mul_zero,zero_add,add_zero] using congrArg (fix.t 27 r + ·) (hzero 0)
    · simp only [fullTrace,show (28 : IOP.Col).val = 28 from rfl,
        show ¬(28 < 27) by decide,show (28 : ℕ) ≠ 27 by decide,if_false,if_true]
      simpa only [Fin.val_one,mul_one,add_zero] using congrArg (fix.t 28 r + ·) (hzero 1)
  have eq : Payment.rows a.statement fix.z (fullTrace p fix u) r j =
      Payment.rows a.statement fix.z fix.t r j := by
    unfold Payment.rows
    by_cases h1 : j.val < 31
    · rw [dif_pos h1,dif_pos h1,hbase]
    · rw [dif_neg h1,dif_neg h1]
      by_cases h2 : Concrete.inactive (Payment.number r).val = true
      · rw [if_pos h2,if_pos h2]
      · have hf : Concrete.inactive (Payment.number r).val = false :=
          Bool.eq_false_iff.mpr h2
        rw [if_neg h2,if_neg h2,hbase,(hact_eq hf).1,(hact_eq hf).2]
  rw [eq]
  exact (hv x (copyCh e raw)).1 r j

theorem fullTrace_sums_zero (a : Online.Input) (t : IOP.Witness M) (actOf : ActiveFn)
    (hv : ValidPayment a t actOf) (e : Fin orderF ≃ F) (p : Points)
    (x : V M 8250) (raw : Prefix) (u : (Concrete.blocks p).balanced Concrete.balance)
    (j : Fin 4) :
    let act := actOf x (copyCh e raw)
    let fix := realFixed e t x raw act
    Payment.sums (fullTrace p fix u) j = 0 := by
  intro act fix
  let b : Fin 2 := if j.val < 2 then 0 else 1
  have hex : ∀ r, fullTrace p fix u (if j.val < 2 then 27 else 28) r =
      fix.t (if j.val < 2 then 27 else 28) r +
      ∑ k : Fin 817,
        if (Payment.number r).val = Concrete.column Concrete.inactive k.val then
          u.val.1 ⟨817 * b.val + k.val,by omega⟩
        else 0 := by
    intro r
    by_cases hj : j.val < 2
    · have hb : b = 0 := if_pos hj
      simp only [hj,if_true,hb,fullTrace,show (27 : IOP.Col).val = 27 from rfl,
        show ¬(27 < 27) by decide,if_false,Fin.val_zero,mul_zero,zero_add]
    · have hb : b = 1 := if_neg hj
      simp only [hj,if_false,hb,fullTrace,show (28 : IOP.Col).val = 28 from rfl,
        show ¬(28 < 27) by decide,show (28 : ℕ) ≠ 27 by decide,if_true,Fin.val_one,mul_one]
  unfold Payment.sums
  have splitSum : (∑ i : IOP.Row,
      if j.val % 2 = 0 ∨ Concrete.inactive (Payment.number i).val = true then
        fullTrace p fix u (if j.val < 2 then 27 else 28) i
      else 0) =
      Payment.sums fix.t j +
      ∑ i : IOP.Row,
        if j.val % 2 = 0 ∨ Concrete.inactive (Payment.number i).val = true then
          ∑ k : Fin 817,
            if (Payment.number i).val = Concrete.column Concrete.inactive k.val then
              u.val.1 ⟨817 * b.val + k.val,by omega⟩
            else 0
        else 0 := by
    unfold Payment.sums
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    by_cases hc : j.val % 2 = 0 ∨ Concrete.inactive (Payment.number i).val = true
    · rw [if_pos hc,if_pos hc,if_pos hc,hex]
    · rw [if_neg hc,if_neg hc,if_neg hc,add_zero]
  rw [splitSum]
  have hst : Payment.sums fix.t j = 0 := (hv x (copyCh e raw)).2 j
  rw [hst,zero_add]
  have hdrop : ∀ i : IOP.Row,
      (if j.val % 2 = 0 ∨ Concrete.inactive (Payment.number i).val = true then
        ∑ k : Fin 817,
          if (Payment.number i).val = Concrete.column Concrete.inactive k.val then
            u.val.1 ⟨817 * b.val + k.val,by omega⟩
          else 0
      else 0) =
      ∑ k : Fin 817,
        if (Payment.number i).val = Concrete.column Concrete.inactive k.val then
          u.val.1 ⟨817 * b.val + k.val,by omega⟩
        else 0 := by
    intro i
    split_ifs with hc
    · rfl
    · symm; apply Finset.sum_eq_zero; intro k _
      rw [if_neg]
      intro eq
      apply hc; right
      rw [eq]; exact inactive_col_is_inactive k
  simp_rw [hdrop]
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin 817,
      (∑ i : IOP.Row,
        if (Payment.number i).val = Concrete.column Concrete.inactive k.val then
          u.val.1 ⟨817 * b.val + k.val,by omega⟩
        else 0) = u.val.1 ⟨817 * b.val + k.val,by omega⟩ := by
    intro k
    let r₀ : IOP.Row := Payment.number.symm ⟨Concrete.column Concrete.inactive k.val,
      (Concrete.column_spec _ _).1⟩
    rw [Finset.sum_eq_single r₀]
    · rw [if_pos (by simp [r₀])]
    · intro i _ hne
      rw [if_neg]
      intro eq
      apply hne
      apply Payment.number.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext eq
    · simp
  simp_rw [hinner]
  exact balance_helper_sum p u b

/-- At row 16 (`slot 49`), `backward p y2 last 10` equals the mask sum over the boolean
hypercube, completely independent of `p` and `raw` (including `η` at `slot 50`). -/
theorem backward10_indep (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) (hv : ValidPayment a t actOf)
    (d : Observer.Expansion) (raw : Prefix) :
    let z := challenges raw
    let p := points e z
    let act := actOf (X d) (copyCh e raw)
    let u := Concrete.corrected p (PrivateDraws.take (Ydraw e d))
    let fix := realFixed e t (X d) raw act
    let y2 := Trial.message p a.statement fix (Honest.value e 21 z.2) u
    let last := Payment.terminalAt a.statement fix.z fix.theta fix.y fix.mu
      (Honest.value e 21 z.2) p.x (Trial.vary p fix u p.x)
    backward p y2 last 10 =
      ∑ b : IOP.Bits, Payment.maskFunction (balCoins e d).2 (Payment.bitPoint b) := by
  intro z p act u fix y2 last
  have ht29 : ∀ r, fix.t 29 r = 0 := by
    intro r
    simp only [fix,realFixed,realTrace,show (29 : IOP.Col).val = 29 from rfl,
      show ¬(29 < 27) by decide,show (29 : ℕ) ≠ 27 by decide,show (29 : ℕ) ≠ 28 by decide,
      dite_false,if_false]
  let f := Payment.summand a.statement (fullTrace p fix u) fix.z fix.theta fix.y fix.mu
    (Honest.value e 21 z.2)
  have hf_eq : (fun pt => Payment.terminalAt a.statement fix.z fix.theta fix.y fix.mu
      (Honest.value e 21 z.2) pt (Trial.vary p fix u pt)) = f :=
    funext (terminalAt_vary_eq_summand a.statement p fix ht29 u _)
  have hy2 : y2 = Payment.coefficients p.x f := by
    change Payment.coefficients p.x _ = _; rw [hf_eq]
  have hlast : last = f p.x := congrFun hf_eq p.x
  rw [hy2,hlast]
  have hrec := (recoverRounds p (Payment.individual a.statement (fullTrace p fix u)
    fix.z fix.theta fix.y fix.mu (Honest.value e 21 z.2)) 0).1
  rw [hrec]
  have hsum : (∑ b : IOP.Bits, f (Payment.bitPoint b)) =
      (∑ b : IOP.Bits, Payment.openedAt (fullTrace p fix u) (Payment.bitPoint b) 3 29) +
      Honest.value e 21 z.2 *
        ((∑ b : IOP.Bits, Payment.rowTerm a.statement (fullTrace p fix u)
            fix.z fix.theta fix.y (Payment.bitPoint b)) +
         (∑ b : IOP.Bits, Payment.helperTerm (fullTrace p fix u) fix.mu (Payment.bitPoint b))) := by
    change ∑ b, (Payment.openedAt (fullTrace p fix u) (Payment.bitPoint b) 3 29 +
      Honest.value e 21 z.2 *
        (Payment.rowTerm a.statement (fullTrace p fix u) fix.z fix.theta fix.y (Payment.bitPoint b) +
         Payment.helperTerm (fullTrace p fix u) fix.mu (Payment.bitPoint b))) = _
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [hsum]
  have hrow0 : ∑ b : IOP.Bits,
      Payment.rowTerm a.statement (fullTrace p fix u) fix.z fix.theta fix.y (Payment.bitPoint b) = 0 := by
    rw [← Equiv.sum_comp Payment.bitOrder]
    apply Finset.sum_eq_zero; intro r _
    change Payment.rowTerm a.statement (fullTrace p fix u) fix.z fix.theta fix.y (Payment.cubePt r) = 0
    rw [Payment.rowTerm,funext (Payment.rowIdentity a.statement (fullTrace p fix u) r fix.z)]
    have hz : Payment.rows a.statement fix.z (fullTrace p fix u) (Payment.rowOrder r) = 0 :=
      funext (fullTrace_rows_zero a t actOf hv e p (X d) raw u (Payment.rowOrder r))
    rw [hz]
    have hpoly : Polynomial.ofFn 33 (0 : Fin 33 → F) = 0 := by
      rw [Polynomial.ofFn_eq_sum_monomial]; simp
    rw [hpoly,Polynomial.eval_zero,mul_zero]
  have hhelp0 : ∑ b : IOP.Bits, Payment.helperTerm (fullTrace p fix u) fix.mu (Payment.bitPoint b) = 0 := by
    rw [Payment.helperSum]
    have hsj : ∀ j : Fin 4, Payment.sums (fullTrace p fix u) j = 0 :=
      fullTrace_sums_zero a t actOf hv e p (X d) raw u
    simp only [hsj,zero_mul,add_zero]
  rw [hrow0,hhelp0,add_zero,mul_zero,add_zero]
  apply Finset.sum_congr rfl; intro b _
  rw [fullTrace_openedAt_mask p fix u (Payment.bitPoint b),balCoinsEq e p d]

/-! #### 2. Causality of `realArith.second`, `realArith.folded`, and `realArith.body` -/

theorem copyCh_eq (e : Fin orderF ≃ F) {r₁ r₂ : Prefix}
    (h : agreeTo r₁ r₂ 13) : copyCh e r₁ = copyCh e r₂ := by
  have hs (k : ℕ) (hk : k < 13) : scalar e r₁ k = scalar e r₂ k := by
    unfold scalar
    have heq : (Fin.ofNat 245 k).val = k := Nat.mod_eq_of_lt (by omega)
    rw [h (Fin.ofNat 245 k) (by omega)]
  unfold copyCh
  rw [hs 2 (by omega),hs 5 (by omega),hs 8 (by omega),hs 11 (by omega)]

theorem realArith_second_causal (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) (d : Observer.Expansion) {r₁ r₂ : Prefix}
    (h : agreeTo r₁ r₂ 13) :
    (realArith e a t actOf).second d r₁ = (realArith e a t actOf).second d r₂ := by
  funext c
  simp only [realArith,copyCh_eq e h]

theorem mixers_eq (e : Fin orderF ≃ F) {r₁ r₂ : Prefix}
    (h : ∀ k : Fin 245, 134 ≤ k.val → k.val ≤ 185 → r₁ k = r₂ k) :
    mixers e r₁ = mixers e r₂ := by
  funext j
  unfold mixers
  split_ifs with h0
  · rfl
  · have hs (m : ℕ) (h1 : 134 ≤ m) (h2 : m ≤ 185) : scalar e r₁ m = scalar e r₂ m := by
      unfold scalar
      rw [h (Fin.ofNat 245 m) (by change 134 ≤ m % 245; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by change m % 245 ≤ 185; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    rw [hs (132 + 2 * j.val) (by omega) (by omega),hs (133 + 2 * j.val) (by omega) (by omega)]

theorem points_component_eq (e : Fin orderF ≃ F) {r₁ r₂ : Prefix} (k : Fin 21)
    (h : r₁ (Schedule.ordinary k.castSucc) = r₂ (Schedule.ordinary k.castSucc)) :
    Trial.component e (Trial.remaining (challenges r₁)) k =
      Trial.component e (Trial.remaining (challenges r₂)) k :=
  congrArg (reduce e) h

theorem points_pairAt_eq (e : Fin orderF ≃ F) {r₁ r₂ : Prefix} (j : Fin 10)
    (h1 : r₁ (Schedule.ordinary ⟨2 * j.val + 1,by omega⟩) =
      r₂ (Schedule.ordinary ⟨2 * j.val + 1,by omega⟩))
    (h2 : r₁ (Schedule.ordinary ⟨2 * j.val + 2,by omega⟩) =
      r₂ (Schedule.ordinary ⟨2 * j.val + 2,by omega⟩)) :
    Trial.pairAt e (Trial.remaining (challenges r₁)) j =
      Trial.pairAt e (Trial.remaining (challenges r₂)) j := by
  unfold Trial.pairAt
  dsimp only
  rw [points_component_eq e ⟨2 * j.val + 1,by omega⟩ h1,
    points_component_eq e ⟨2 * j.val + 2,by omega⟩ h2]

theorem points_x_eq (e : Fin orderF ≃ F) {r₁ r₂ : Prefix} (i : Fin 10)
    (h : r₁ (Schedule.ordinary ⟨i.val,by omega⟩) = r₂ (Schedule.ordinary ⟨i.val,by omega⟩)) :
    (points e (challenges r₁)).x i = (points e (challenges r₂)).x i :=
  points_component_eq e ⟨i.val,by omega⟩ h

theorem points_g_eq (e : Fin orderF ≃ F) {r₁ r₂ : Prefix}
    (h : ∀ k : Fin 245, 186 ≤ k.val → k.val ≤ 191 → r₁ k = r₂ k) :
    (points e (challenges r₁)).g = (points e (challenges r₂)).g := by
  funext i
  apply points_pairAt_eq e ⟨7 + i.val,by omega⟩
  · apply h <;> (simp only [Schedule.ordinary]; split_ifs <;> omega)
  · apply h <;> (simp only [Schedule.ordinary]; split_ifs <;> omega)

theorem points_kappa_eq (e : Fin orderF ≃ F) {r₁ r₂ : Prefix}
    (h : r₁ ⟨194,by decide⟩ = r₂ ⟨194,by decide⟩) :
    (points e (challenges r₁)).kappa = (points e (challenges r₂)).kappa :=
  points_component_eq e 10 h

theorem points_alpha_eq (e : Fin orderF ≃ F) {r₁ r₂ : Prefix}
    (h1 : r₁ ⟨197,by decide⟩ = r₂ ⟨197,by decide⟩)
    (h2 : r₁ ⟨198,by decide⟩ = r₂ ⟨198,by decide⟩) :
    (points e (challenges r₁)).alpha = (points e (challenges r₂)).alpha :=
  points_pairAt_eq e 5 h1 h2

theorem points_beta_eq (e : Fin orderF ≃ F) {r₁ r₂ : Prefix}
    (h1 : r₁ ⟨201,by decide⟩ = r₂ ⟨201,by decide⟩)
    (h2 : r₁ ⟨202,by decide⟩ = r₂ ⟨202,by decide⟩) :
    (points e (challenges r₁)).beta = (points e (challenges r₂)).beta :=
  points_pairAt_eq e 6 h1 h2

theorem realArith_folded_causal (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) (d : Observer.Expansion) {r₁ r₂ : Prefix}
    (h : agreeTo r₁ r₂ 200) :
    (realArith e a t actOf).folded d r₁ = (realArith e a t actOf).folded d r₂ := by
  have hcopy : copyCh e r₁ = copyCh e r₂ := copyCh_eq e (fun k hk => h k (by omega))
  have hmix : mixers e r₁ = mixers e r₂ := mixers_eq e (fun k _ h2 => h k (by omega))
  have hg : (points e (challenges r₁)).g = (points e (challenges r₂)).g :=
    points_g_eq e (fun k _ h2 => h k (by omega))
  have halpha : (points e (challenges r₁)).alpha = (points e (challenges r₂)).alpha :=
    points_alpha_eq e (h ⟨197,by decide⟩ (by decide)) (h ⟨198,by decide⟩ (by decide))
  funext c k
  simp only [realArith,hcopy,hmix]
  apply congrArg (limb c.val)
  unfold reduced batchRest
  rw [halpha,hg]

/-- Sequence stability: `Trial.Lines.sequence` depends only on the scan blocks up to `stops.scan`. -/
theorem pick_firstDifference {I : Type} [Inhabited I] (n k : ℕ) (x y : Fin n → I) (s : Finset I)
    (hsk : s.card + k = 21) (okx : (RO.collect n x s).card = 21)
    (ne : Trial.Lines.pick n k s x ≠ Trial.Lines.pick n k s y) :
    ∃ j, x j ≠ y j ∧ ∃ t : Finset I, t.card < 21 ∧ s ⊆ t ∧ ∀ m < j, x m ∈ t := by
  induction n generalizing k s with
  | zero => exact False.elim (ne rfl)
  | succ n ih =>
    cases k with
    | zero => exact False.elim (ne rfl)
    | succ k =>
      have hcard : s.card ≠ 21 := by omega
      rw [RO.collect,if_neg hcard] at okx
      by_cases eq : x 0 = y 0
      · rw [Trial.Lines.pick,Trial.Lines.pick,← eq] at ne
        by_cases hm : n ≠ k ∧ x 0 ∈ s
        · rw [if_pos hm,if_pos hm] at ne
          rw [Finset.insert_eq_of_mem hm.2] at okx
          obtain ⟨j,hj,t,ht,sub,prev⟩ := ih (k + 1) (Fin.tail x) (Fin.tail y) s hsk okx ne
          refine ⟨j.succ,hj,t,ht,sub,?_⟩
          intro m
          cases m using Fin.cases with
          | zero => exact fun _ => sub hm.2
          | succ m => exact fun h => prev m (Fin.succ_lt_succ_iff.mp h)
        · rw [if_neg hm,if_neg hm] at ne
          have hnot : x 0 ∉ s := by
            intro mem
            have b := Trial.Lines.space n (Fin.tail x) s
            rw [Finset.insert_eq_of_mem mem] at okx
            exact hm ⟨by omega,mem⟩
          have ne_tail : Trial.Lines.pick n k (insert (x 0) s) (Fin.tail x) ≠
              Trial.Lines.pick n k (insert (x 0) s) (Fin.tail y) := by
            intro eq_t; apply ne; rw [eq_t]
          obtain ⟨j,hj,t,ht,sub,prev⟩ := ih k (Fin.tail x) (Fin.tail y) (insert (x 0) s)
            (by rw [Finset.card_insert_of_notMem hnot]; omega) okx ne_tail
          refine ⟨j.succ,hj,t,ht,(Finset.subset_insert _ _).trans sub,?_⟩
          intro m
          cases m using Fin.cases with
          | zero => exact fun _ => sub (Finset.mem_insert_self _ _)
          | succ m => exact fun h => prev m (Fin.succ_lt_succ_iff.mp h)
      · exact ⟨0,eq,s,by omega,fun _ h => h,fun m h => False.elim (Fin.not_lt_zero m h)⟩

theorem sequenceStable (e : Fin orderF ≃ F) (x y : Prefix)
    (okx : chooseSet (challenges x).1.2 ≠ none)
    (same : ∀ k : Fin 8, k ≤ (stops e x).scan →
      x (Schedule.number (.inr (.inl k))) = y (Schedule.number (.inr (.inl k)))) :
    Trial.Lines.sequence (challenges x) = Trial.Lines.sequence (challenges y) := by
  cases hq : chooseSet (challenges x).1.2 with
  | none => exact False.elim (okx hq)
  | some q =>
    have hcard : (RO.collect 64 (challenges x).1.2 ∅).card = 21 := by
      have he := (scan_event (challenges x).1.2 q).mp hq
      rw [he]
      exact Trial.Lines.count q
    by_contra ne
    obtain ⟨j,hn,t,ht,_,sub⟩ := pick_firstDifference 64 21 _ _ ∅ (by simp) hcard ne
    have lt : (stops e x).scan < block j := lt_of_not_ge fun h => hn (wordEq x y j (same _ h))
    let good := fun k : Fin 8 =>
      21 ≤ ((Finset.univ.filter (fun i : Fin 64 => i.val < 8 * k.val + 7)).image
        (challenges x).1.2).card
    have hit : good (stops e x).scan := stoppedEarly good _ lt
    apply not_lt.mpr hit
    apply lt_of_le_of_lt _ ht
    apply Finset.card_le_card
    intro v hv
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    have a := (Finset.mem_filter.mp hk).2
    apply sub
    change (stops e x).scan.val < j.val / 8 at lt
    omega

theorem W_small_eq {p₁ p₂ : Points} (r j : ℕ) (hr : r < 8)
    (hx : r < 5 → p₁.x = p₂.x) (ht : 5 ≤ r → p₁.t = p₂.t) :
    W p₁ r j = W p₂ r j := by
  unfold W
  by_cases h0 : r = 0
  · rw [if_pos h0,if_pos h0]
  · rw [if_neg h0,if_neg h0,if_pos hr,if_pos hr]
    unfold Concrete.weights
    by_cases h1 : r - 1 < 3
    · rw [if_pos h1,if_pos h1]
      have hx' := hx (by omega)
      apply Finset.prod_congr rfl; intro i _
      simp only [Concrete.shifted,hx']
    · rw [if_neg h1,if_neg h1]
      by_cases h2 : r - 1 = 3
      · rw [if_pos h2,if_pos h2]
        have hx' := hx (by omega)
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro k _
        rw [hx']
      · rw [if_neg h2,if_neg h2]
        have ht' := ht (by omega)
        exact congrArg (fun t : F =>
          let a := (1 - t ^ 2) / (1 + t ^ 2)
          let b := 2 * t / (1 + t ^ 2)
          Concrete.line a (j / 2) 9 * (if j % 2 = 0 then 1 else b)) (congrFun ht' _)

theorem dualWeight_eq {p₁ p₂ : Points} (hx : p₁.x = p₂.x) (ht : p₁.t = p₂.t)
    (hk : p₁.kappa = p₂.kappa) (j : ℕ) :
    Concrete.dualWeight p₁ j = Concrete.dualWeight p₂ j := by
  unfold Concrete.dualWeight
  apply congrArg (algebraMap F G)
  apply Finset.sum_congr rfl; intro k hk'
  rw [hk,W_small_eq k j (Finset.mem_range.mp hk') (fun _ => hx) (fun _ => ht)]

theorem dual_eq {p₁ p₂ : Points} (hx : p₁.x = p₂.x) (ht : p₁.t = p₂.t)
    (hk : p₁.kappa = p₂.kappa) (ha : p₁.alpha = p₂.alpha) (i : ℕ) :
    Concrete.dual p₁ i = Concrete.dual p₂ i := by
  unfold Concrete.dual
  refine congrArg (· / 4) ?_
  apply Finset.sum_congr rfl; intro h _
  rw [dualWeight_eq hx ht hk,ha]

theorem partialPoly_congr {f₁ f₂ : Payment.Point → F} (h1 : Payment.Individual f₁)
    (h2 : Payment.Individual f₂) (hf : f₁ = f₂) (i : Fin 10) (pt₁ pt₂ : Payment.Point)
    (hpre : ∀ j : Fin 10, j < i → pt₁ j = pt₂ j) :
    (Payment.partialPoly h1 i (prefixAt i pt₁)).val =
      (Payment.partialPoly h2 i (prefixAt i pt₂)).val := by
  subst hf
  have hp : prefixAt i pt₁ = prefixAt i pt₂ := by
    funext j
    unfold prefixAt Sound.earlier
    split_ifs with hj
    · exact hpre j hj
    · rfl
  rw [hp]

theorem baseWeight_eq (p₁ p₂ : Points) (v : IOP.Witness M) (c : Fin 27) (i : Fin 92)
    (hlo : i.val ≠ 0) (hhi : i.val < 8) (hw : ∀ j, W p₁ i.val j = W p₂ i.val j) :
    baseWeight (Concrete.full p₁ v) c i = baseWeight (Concrete.full p₂ v) c i := by
  unfold baseWeight
  rw [if_neg hlo,if_neg hlo,dif_pos hhi,dif_pos hhi]
  apply Finset.sum_congr rfl; intro k _
  rw [byComponent p₁ v c i hlo hhi k,byComponent p₂ v c i hlo hhi k]
  unfold weighted
  simp_rw [hw]

/-- Main causality theorem for `realArith.body`: for any row `r` absorbed at slot `m`
(`m = locateRow r`), if `r₁` agrees with `r₂` on all open slots `< m` (and `r₂` has
valid circles when `m ≥ 131` and valid scan when `m ≥ 221`), then
`realArith.body d r₁ r k = realArith.body d r₂ r k` for every word `k < n / 4`. -/
theorem realArith_body_causal (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFn) (hv : ValidPayment a t actOf) (d : Observer.Expansion)
    {r₁ r₂ : Prefix} {m : Fin 245} {r : ℕ} {tag : Bytes} {n : ℕ}
    (hshape : Exchange.shape r = some (tag,n))
    (hloc : m.val = locateRow r ∧ r ≤ 55)
    (hr_body : r ≠ 4 ∧ r ≠ 31)
    (hagree : ∀ k : Fin 245, k.val < m.val → TrialHash.openSlot e r₁ k.val → r₁ k = r₂ k)
    (hcirc : 131 ≤ m.val → circles e (challenges r₂).1.1 ≠ none)
    (hscan : 221 ≤ m.val → chooseSet (challenges r₂).1.2 ≠ none)
    (k : ℕ) (hk : k < if r = 33 then 60 else n / 4) :
    (realArith e a t actOf).body d r₁ r k = (realArith e a t actOf).body d r₂ r k := by
  have hopen : ∀ j : Fin 245, j.val < m.val →
      (j.val < 83 ∨ (132 ≤ j.val ∧ j.val < 205) ∨ 221 ≤ j.val) → r₁ j = r₂ j := by
    intro j hlt hrange
    apply hagree j hlt
    exact alwaysOpen (stops e r₁) j.val (by omega) (by omega)
  have hs : ∀ j : ℕ, j < m.val →
      (j < 83 ∨ (132 ≤ j ∧ j < 205) ∨ 221 ≤ j) → scalar e r₁ j = scalar e r₂ j := by
    intro j hj hr
    unfold scalar
    have hval : (Fin.ofNat 245 j).val = j := Nat.mod_eq_of_lt (by omega)
    rw [hopen (Fin.ofNat 245 j) (by omega) (by rw [hval]; exact hr)]
  have hn_pos : r = 33 ∨ 4 ≤ n := by
    by_cases h33 : r = 33
    · exact Or.inl h33
    · right; rw [if_neg h33] at hk; omega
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
        · rw [TrialHash.openSlot,(squeezeSlots _ i j 0).1,if_pos (Fin.le_def.mp le)]
          exact nofun
    unfold circles
    exact TrialHash.tripleCongr _ _ _ hblocks
  have hx_all : 82 ≤ m.val → (points e (challenges r₁)).x = (points e (challenges r₂)).x := by
    intro hm82
    funext i
    apply points_x_eq
    apply hopen
    · simp only [Schedule.ordinary,if_pos i.isLt]; omega
    · left; simp only [Schedule.ordinary,if_pos i.isLt]; omega
  have ht_all : 131 ≤ m.val → (points e (challenges r₁)).t = (points e (challenges r₂)).t := by
    intro hm131
    funext i
    change ((circles e (challenges r₁).1.1).map (fun t => (t i).val)).getD 0 =
      ((circles e (challenges r₂).1.1).map (fun t => (t i).val)).getD 0
    rw [haligned_circ hm131]
  rcases hcases with rfl | ⟨h17,h26⟩ | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h50,h55⟩
  · -- r = 16 (m = 49)
    simp only [realArith,show (16 : ℕ) ≤ 30 by decide,if_true]
    rw [backward10_indep e a t actOf hv d r₁,backward10_indep e a t actOf hv d r₂]
  · -- 17 ≤ r ≤ 26 (m = 1 + 3 * r = 52 + 3 * (r - 17))
    have hm : m.val = 1 + 3 * r := by rw [hloc.1]; unfold locateRow; rw [if_pos (by omega)]
    have hlow : agreeTo r₁ r₂ 51 := fun j hj => hopen j (by omega) (Or.inl (by omega))
    have hcopy : copyCh e r₁ = copyCh e r₂ := copyCh_eq e (fun j hj => hlow j (by omega))
    have heta : Honest.value e 21 (challenges r₁).2 = Honest.value e 21 (challenges r₂).2 := by
      change reduce e (r₁ ⟨50,by decide⟩) = reduce e (r₂ ⟨50,by decide⟩)
      rw [hlow ⟨50,by decide⟩ (by decide)]
    have hbase_fix : ∀ q : Points,
        let f₁ := Payment.summand a.statement (fullTrace q (realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁)))
            (Concrete.corrected q (PrivateDraws.take (Ydraw e d))))
            (realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁))).z
            (realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁))).theta
            (realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁))).y
            (realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁))).mu
            (Honest.value e 21 (challenges r₁).2)
        let f₂ := Payment.summand a.statement (fullTrace (points e (challenges r₂))
            (realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂)))
            (Concrete.corrected (points e (challenges r₂)) (PrivateDraws.take (Ydraw e d))))
            (realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂))).z
            (realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂))).theta
            (realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂))).y
            (realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂))).mu
            (Honest.value e 21 (challenges r₂).2)
        f₁ = f₂ := by
      intro q
      have hu : (Concrete.corrected q (PrivateDraws.take (Ydraw e d))).val =
          (Concrete.corrected (points e (challenges r₂)) (PrivateDraws.take (Ydraw e d))).val := by
        rw [balCoinsEq e q d,balCoinsEq e _ d]
      have ht_eq : fullTrace q (realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁)))
            (Concrete.corrected q (PrivateDraws.take (Ydraw e d))) =
          fullTrace (points e (challenges r₂)) (realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂)))
            (Concrete.corrected (points e (challenges r₂)) (PrivateDraws.take (Ydraw e d))) := by
        funext c row
        simp only [fullTrace,realFixed,hcopy,hu]
      have hth : (realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁))).theta =
          (realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂))).theta :=
        hs 14 (by omega) (Or.inl (by omega))
      have hmu : (realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁))).mu =
          (realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂))).mu :=
        hs 47 (by omega) (Or.inl (by omega))
      have hy : (realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁))).y =
          (realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂))).y := by
        funext i; exact hs (17 + 3 * i.val) (by omega) (Or.inl (by omega))
      have hz : (realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁))).z =
          (realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂))).z := hcopy
      dsimp only
      rw [ht_eq,hz,hth,hy,hmu,heta]
    simp only [realArith,show r ≤ 30 by omega,if_true,show r ≠ 16 by omega,if_false,
      show r < 27 by omega]
    apply congrArg (Base.proj (Fin.ofNat 5 k))
    let p₁ := points e (challenges r₁)
    let p₂ := points e (challenges r₂)
    let fix₁ := realFixed e t (X d) r₁ (actOf (X d) (copyCh e r₁))
    let fix₂ := realFixed e t (X d) r₂ (actOf (X d) (copyCh e r₂))
    let u₁ := Concrete.corrected p₁ (PrivateDraws.take (Ydraw e d))
    let u₂ := Concrete.corrected p₂ (PrivateDraws.take (Ydraw e d))
    let f₁ := Payment.summand a.statement (fullTrace p₁ fix₁ u₁) fix₁.z fix₁.theta fix₁.y fix₁.mu
      (Honest.value e 21 (challenges r₁).2)
    let f₂ := Payment.summand a.statement (fullTrace p₂ fix₂ u₂) fix₂.z fix₂.theta fix₂.y fix₂.mu
      (Honest.value e 21 (challenges r₂).2)
    have ht29₁ : ∀ row, fix₁.t 29 row = 0 := by
      intro row; simp only [fix₁,realFixed,realTrace,show (29 : IOP.Col).val = 29 from rfl,
        show ¬(29 < 27) by decide,show (29 : ℕ) ≠ 27 by decide,show (29 : ℕ) ≠ 28 by decide,
        dite_false,if_false]
    have ht29₂ : ∀ row, fix₂.t 29 row = 0 := by
      intro row; simp only [fix₂,realFixed,realTrace,show (29 : IOP.Col).val = 29 from rfl,
        show ¬(29 < 27) by decide,show (29 : ℕ) ≠ 27 by decide,show (29 : ℕ) ≠ 28 by decide,
        dite_false,if_false]
    have hfeq₁ : (fun pt => Payment.terminalAt a.statement fix₁.z fix₁.theta fix₁.y fix₁.mu
        (Honest.value e 21 (challenges r₁).2) pt (Trial.vary p₁ fix₁ u₁ pt)) = f₁ :=
      funext (terminalAt_vary_eq_summand a.statement p₁ fix₁ ht29₁ u₁ _)
    have hfeq₂ : (fun pt => Payment.terminalAt a.statement fix₂.z fix₂.theta fix₂.y fix₂.mu
        (Honest.value e 21 (challenges r₂).2) pt (Trial.vary p₂ fix₂ u₂ pt)) = f₂ :=
      funext (terminalAt_vary_eq_summand a.statement p₂ fix₂ ht29₂ u₂ _)
    have hind₁ := Payment.individual a.statement (fullTrace p₁ fix₁ u₁)
      fix₁.z fix₁.theta fix₁.y fix₁.mu (Honest.value e 21 (challenges r₁).2)
    have hind₂ := Payment.individual a.statement (fullTrace p₂ fix₂ u₂)
      fix₂.z fix₂.theta fix₂.y fix₂.mu (Honest.value e 21 (challenges r₂).2)
    have hpre : ∀ j : Fin 10, j < Fin.ofNat 10 (r - 17) → p₁.x j = p₂.x j := by
      intro j hj
      have hjv : j.val < r - 17 := by
        change j.val < (r - 17) % 10 at hj
        rw [Nat.mod_eq_of_lt (by omega)] at hj; exact hj
      apply points_x_eq
      apply hopen
      · simp only [Schedule.ordinary,if_pos j.isLt]; omega
      · left; simp only [Schedule.ordinary,if_pos j.isLt]; omega
    have hpoly := partialPoly_congr hind₁ hind₂ (hbase_fix p₁) (Fin.ofNat 10 (r - 17)) p₁.x p₂.x hpre
    have hmess₁ : Trial.message p₁ a.statement fix₁ (Honest.value e 21 (challenges r₁).2) u₁ =
        Payment.coefficients p₁.x f₁ := by
      unfold Trial.message; rw [hfeq₁]
    have hmess₂ : Trial.message p₂ a.statement fix₂ (Honest.value e 21 (challenges r₂).2) u₂ =
        Payment.coefficients p₂.x f₂ := by
      unfold Trial.message; rw [hfeq₂]
    have hlast₁ : Payment.terminalAt a.statement fix₁.z fix₁.theta fix₁.y fix₁.mu
        (Honest.value e 21 (challenges r₁).2) p₁.x (Trial.vary p₁ fix₁ u₁ p₁.x) = f₁ p₁.x :=
      congrFun hfeq₁ p₁.x
    have hlast₂ : Payment.terminalAt a.statement fix₂.z fix₂.theta fix₂.y fix₂.mu
        (Honest.value e 21 (challenges r₂).2) p₂.x (Trial.vary p₂ fix₂ u₂ p₂.x) = f₂ p₂.x :=
      congrFun hfeq₂ p₂.x
    change sentAt p₁ (Trial.message p₁ a.statement fix₁ (Honest.value e 21 (challenges r₁).2) u₁) _
        (Fin.ofNat 10 (r - 17)) (Fin.ofNat 27 (k / 5)) =
      sentAt p₂ (Trial.message p₂ a.statement fix₂ (Honest.value e 21 (challenges r₂).2) u₂) _
        (Fin.ofNat 10 (r - 17)) (Fin.ofNat 27 (k / 5))
    rw [hmess₁,hmess₂,hlast₁,hlast₂]
    unfold sentAt
    by_cases hk0 : (Fin.ofNat 27 (k / 5)).val = 0
    · rw [if_pos hk0,if_pos hk0,
        (recoverRounds p₁ hind₁ _).2,(recoverRounds p₂ hind₂ _).2,hpoly]
    · rw [if_neg hk0,if_neg hk0]
      let idx : Fin 270 := ⟨27 * (Fin.ofNat 10 (r - 17)).val + (Fin.ofNat 27 (k / 5)).val,by omega⟩
      have hidx_r : Payment.roundAt idx = Fin.ofNat 10 (r - 17) := by
        apply Fin.ext; simp only [Payment.roundAt,idx]; omega
      have hidx_m : idx.val % 27 = (Fin.ofNat 27 (k / 5)).val := by
        simp only [idx]; omega
      have hr1 := Payment.recovers p₁.x hind₁ idx
      have hr2 := Payment.recovers p₂.x hind₂ idx
      rw [hidx_r,hidx_m] at hr1 hr2
      change Payment.coefficients p₁.x f₁ idx = Payment.coefficients p₂.x f₂ idx
      rw [hr1,hr2,hpoly]
  · -- r = 27 (m = 82)
    have hm : m.val = 82 := by rw [hloc.1]; decide
    have hn : n = 2400 := by unfold Exchange.shape at hshape; simp at hshape; exact hshape.2.symm
    have hk' : k < 600 := by rw [if_neg (by decide : (27 : ℕ) ≠ 33),hn] at hk; omega
    have hcopy : copyCh e r₁ = copyCh e r₂ := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have hx := hx_all (by omega)
    simp only [realArith,show (27 : ℕ) ≤ 30 by decide,if_true,show (27 : ℕ) ≠ 16 by decide,
      show ¬(27 < 27) by decide,show (27 : ℕ) ≠ 30 by decide,if_false,zero_add]
    apply congrArg (Base.proj (Fin.ofNat 5 k))
    have hrow_lt : k / 5 / 30 < 4 := by omega
    unfold answerAt
    by_cases hc : (Fin.ofNat 30 (k / 5)).val < 27
    · rw [dif_pos hc,dif_pos hc]
      have hlt : (Fin.ofNat 92 (k / 5 / 30 + 1)).val = k / 5 / 30 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      exact baseWeight_eq _ _ _ _ _ (by omega) (by omega) (fun j => by
        rw [hlt]; exact W_small_eq _ j (by omega) (fun _ => hx) (fun h => by omega))
    · rw [dif_neg hc,dif_neg hc,hcopy]
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl; intro j _
      have hr : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + k / 5 / 30 + 1)).val =
          92 * ((Fin.ofNat 30 (k / 5)).val - 27) + k / 5 / 30 + 1 :=
        Nat.mod_eq_of_lt (by have := (Fin.ofNat 30 (k / 5)).isLt; omega)
      have h276 : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + k / 5 / 30 + 1)).val < 276 := by
        rw [hr]; have := (Fin.ofNat 30 (k / 5)).isLt; omega
      have hmod : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + k / 5 / 30 + 1)).val % 92 =
          k / 5 / 30 + 1 := by rw [hr]; omega
      simp only [jointMatrix,if_pos h276,hmod]
      rw [W_small_eq _ _ (by omega) (fun _ => hx) (fun h => by omega)]
  · -- r = 30 (m = 133)
    have hm : m.val = 133 := by rw [hloc.1]; decide
    have hn : n = 1800 := by unfold Exchange.shape at hshape; simp at hshape; exact hshape.2.symm
    have hk' : k < 450 := by rw [if_neg (by decide : (30 : ℕ) ≠ 33),hn] at hk; omega
    have hcopy : copyCh e r₁ = copyCh e r₂ := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have ht := ht_all (by omega)
    simp only [realArith,show (30 : ℕ) ≤ 30 by decide,if_true,show (30 : ℕ) ≠ 16 by decide,
      show ¬(30 < 27) by decide,if_false]
    apply congrArg (Base.proj (Fin.ofNat 5 k))
    have hrow_lt : k / 5 / 30 < 3 := by omega
    unfold answerAt
    by_cases hc : (Fin.ofNat 30 (k / 5)).val < 27
    · rw [dif_pos hc,dif_pos hc]
      have hlt : (Fin.ofNat 92 (4 + k / 5 / 30 + 1)).val = 5 + k / 5 / 30 :=
        (Nat.mod_eq_of_lt (by omega)).trans (by omega)
      exact baseWeight_eq _ _ _ _ _ (by omega) (by omega) (fun j => by
        rw [hlt]; exact W_small_eq _ j (by omega) (fun h => by omega) (fun _ => ht))
    · rw [dif_neg hc,dif_neg hc,hcopy]
      simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl; intro j _
      have hr : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + (4 + k / 5 / 30) + 1)).val =
          92 * ((Fin.ofNat 30 (k / 5)).val - 27) + 5 + k / 5 / 30 :=
        (Nat.mod_eq_of_lt (by have := (Fin.ofNat 30 (k / 5)).isLt; omega)).trans (by omega)
      have h276 : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + (4 + k / 5 / 30) + 1)).val < 276 := by
        rw [hr]; have := (Fin.ofNat 30 (k / 5)).isLt; omega
      have hmod : (Fin.ofNat 600 (92 * ((Fin.ofNat 30 (k / 5)).val - 27) + (4 + k / 5 / 30) + 1)).val % 92 =
          5 + k / 5 / 30 := by rw [hr]; omega
      simp only [jointMatrix,if_pos h276,hmod]
      rw [W_small_eq _ _ (by omega) (fun h => by omega) (fun _ => ht)]
  · -- r = 32 (m = 196)
    have hm : m.val = 196 := by rw [hloc.1]; decide
    have hn : n = 240 := by unfold Exchange.shape at hshape; simp at hshape; exact hshape.2.symm
    have hk' : k < 60 := by rw [if_neg (by decide : (32 : ℕ) ≠ 33),hn] at hk; omega
    have hcopy := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have hmix := mixers_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hx := hx_all (by omega)
    have ht := ht_all (by omega)
    have hg := points_g_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hkap := points_kappa_eq e (hopen ⟨194,by decide⟩ (by change 194 < m.val; omega)
      (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    simp only [realArith,show ¬(32 ≤ 30) by decide,if_false,wide,if_true,hcopy,hmix]
    apply congrArg (limb k)
    have hdeg : degree (k / 10) < 7 := by unfold degree; split_ifs <;> omega
    have hC_lt : Dependence.C (degree (k / 10)) < 254 := by unfold Dependence.C; omega
    have hC_ge : 92 ≤ Dependence.C (degree (k / 10)) := by unfold Dependence.C; omega
    have hC_ge2 : 148 ≤ Dependence.C (degree (k / 10)) - 92 := by unfold Dependence.C; omega
    have hC_even : (Dependence.C (degree (k / 10)) - 92) % 2 = 0 := by unfold Dependence.C; omega
    have hq_eq : batchRest (points e (challenges r₁)) (jointVec e d (actOf (X d) (copyCh e r₂))) =
        batchRest (points e (challenges r₂)) (jointVec e d (actOf (X d) (copyCh e r₂))) := by
      unfold batchRest; rw [hg]
    rw [hq_eq]
    simp only [Concrete.Dependence.read,LinearMap.proj_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct,Nat.mod_eq_of_lt hC_lt]
    apply Finset.sum_congr rfl; intro j _
    refine congrArg (· * _) ?_
    simp only [Concrete.unrestricted,if_neg (show ¬Dependence.C (degree (k / 10)) < 92 by omega),
      Concrete.L,if_neg (show ¬Dependence.C (degree (k / 10)) - 92 < 64 by omega),
      if_neg (show ¬Dependence.C (degree (k / 10)) - 92 < 148 by omega),if_pos hC_even]
    split_ifs
    · rw [dualWeight_eq hx ht hkap]
    · rfl
  · -- r = 33 (m = 200)
    have hm : m.val = 200 := by rw [hloc.1]; decide
    have hk' : k < 60 := by rw [if_pos rfl] at hk; exact hk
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
    simp only [realArith,show ¬(33 ≤ 30) by decide,show (33 : ℕ) ≠ 32 by decide,if_false,wide,
      if_true,hcopy,hmix]
    apply congrArg (limb k)
    have hdeg : degree (k / 10) < 7 := by unfold degree; split_ifs <;> omega
    have hE_lt : Dependence.E (degree (k / 10)) < 254 := by unfold Dependence.E; omega
    have hE_ge2 : 148 ≤ Dependence.E (degree (k / 10)) - 92 := by unfold Dependence.E; omega
    have hE_odd : (Dependence.E (degree (k / 10)) - 92) % 2 ≠ 0 := by unfold Dependence.E; omega
    have hq_eq : batchRest (points e (challenges r₁)) (jointVec e d (actOf (X d) (copyCh e r₂))) =
        batchRest (points e (challenges r₂)) (jointVec e d (actOf (X d) (copyCh e r₂))) := by
      unfold batchRest; rw [hg]
    rw [hq_eq]
    simp only [Concrete.Dependence.read,LinearMap.proj_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct,Nat.mod_eq_of_lt hE_lt]
    apply Finset.sum_congr rfl; intro j _
    refine congrArg (· * _) ?_
    simp only [Concrete.unrestricted,if_neg (show ¬Dependence.E (degree (k / 10)) < 92 by unfold Dependence.E; omega),
      Concrete.L,if_neg (show ¬Dependence.E (degree (k / 10)) - 92 < 64 by omega),
      if_neg (show ¬Dependence.E (degree (k / 10)) - 92 < 148 by omega),if_neg hE_odd]
    split_ifs
    · rw [halpha,dual_eq hx ht hkap halpha]
    · rfl
  · -- r = 34 (m = 204)
    have hm : m.val = 204 := by rw [hloc.1]; decide
    have hn : n = 2560 := by unfold Exchange.shape at hshape; simp at hshape; exact hshape.2.symm
    have hk' : k < 640 := by rw [if_neg (by decide : (34 : ℕ) ≠ 33),hn] at hk; omega
    have hcopy := copyCh_eq e (fun j hj => hopen j (by omega) (Or.inl (by omega)))
    have hmix := mixers_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have hg := points_g_eq e (fun j h1 h2 => hopen j (by omega) (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    have halpha := points_alpha_eq e
      (hopen ⟨197,by decide⟩ (by change 197 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
      (hopen ⟨198,by decide⟩ (by change 198 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    have hbeta := points_beta_eq e
      (hopen ⟨201,by decide⟩ (by change 201 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
      (hopen ⟨202,by decide⟩ (by change 202 < m.val; omega) (Or.inr (Or.inl ⟨by decide,by decide⟩)))
    simp only [realArith,show ¬(34 ≤ 30) by decide,show (34 : ℕ) ≠ 32 by decide,
      show (34 : ℕ) ≠ 33 by decide,if_false,wide,if_true,hcopy,hmix]
    apply congrArg (limb k)
    have hq_eq : batchRest (points e (challenges r₁)) (jointVec e d (actOf (X d) (copyCh e r₂))) =
        batchRest (points e (challenges r₂)) (jointVec e d (actOf (X d) (copyCh e r₂))) := by
      unfold batchRest; rw [hg]
    rw [hq_eq]
    have hlt : 92 + k / 10 < 254 := by omega
    have h64 : k / 10 < 64 := by omega
    simp only [foldedMessage,Concrete.Dependence.read,LinearMap.proj_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct,Nat.mod_eq_of_lt hlt]
    apply Finset.sum_congr rfl; intro j _
    refine congrArg (· * _) ?_
    simp only [Concrete.unrestricted,if_neg (show ¬92 + k / 10 < 92 by omega),
      Nat.add_sub_cancel_left,Concrete.L,if_pos h64,halpha,hbeta]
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
      rw [TrialHash.openSlot,(squeezeSlots _ 0 0 j).2,if_pos (Fin.le_def.mp hj)]
      exact nofun
    have hseq : Trial.Lines.sequence (challenges r₁) = Trial.Lines.sequence (challenges r₂) := by
      apply sequenceStable e r₁ r₂ (by rw [hscan_eq]; exact hscan (by omega))
      intro j hj
      apply hagree (Schedule.number (.inr (.inl j))) (by simp only [Schedule.number]; omega)
      rw [TrialHash.openSlot,(squeezeSlots _ 0 0 j).2,if_pos (Fin.le_def.mp hj)]
      exact nofun
    have h222 : scalar e r₁ 222 = scalar e r₂ 222 := hs 222 (by omega) (Or.inr (Or.inr (by omega)))
    simp only [realArith,show ¬(49 ≤ 30) by decide,show (49 : ℕ) ≠ 32 by decide,
      show (49 : ℕ) ≠ 33 by decide,show (49 : ℕ) ≠ 34 by decide,if_false,wide,if_true,hcopy,hmix]
    apply congrArg (limb k)
    have hq_eq : batchRest (points e (challenges r₁)) (jointVec e d (actOf (X d) (copyCh e r₂))) =
        batchRest (points e (challenges r₂)) (jointVec e d (actOf (X d) (copyCh e r₂))) := by
      unfold batchRest; rw [hg]
    rw [hq_eq]
    unfold claims dot64
    apply Finset.sum_congr rfl; intro j hj
    have hj64 : j < 64 := Finset.mem_range.mp hj
    let qv := batchRest (points e (challenges r₂)) (jointVec e d (actOf (X d) (copyCh e r₂))) +
      batchBase (mixers e r₂) (freeMap (X d) + t)
    have hfm : foldedMessage ((unrestricted (points e (challenges r₁))).mulVecLin qv) j =
        foldedMessage ((unrestricted (points e (challenges r₂))).mulVecLin qv) j := by
      simp only [foldedMessage,Concrete.Dependence.read,LinearMap.proj_apply,Matrix.mulVecLin_apply,
        Matrix.mulVec,dotProduct,Nat.mod_eq_of_lt (show 92 + j < 254 by omega)]
      apply Finset.sum_congr rfl; intro i _
      refine congrArg (· * _) ?_
      simp only [Concrete.unrestricted,if_neg (show ¬92 + j < 92 by omega),
        Nat.add_sub_cancel_left,Concrete.L,if_pos hj64,halpha,hbeta]
    rw [show batchRest (points e (challenges r₂)) (jointVec e d (actOf (X d) (copyCh e r₂))) +
      batchBase (mixers e r₂) (freeMap (X d) + t) = qv from rfl,hfm]
    refine congrArg (_ * ·) ?_
    split_ifs
    · unfold relationWeight
      refine congrArg (· / 16) ?_
      apply Finset.sum_congr rfl; intro s _
      rw [dualWeight_eq hx ht hkap,halpha,hbeta]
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
      rw [TrialHash.openSlot,(squeezeSlots _ 0 0 j).2,if_pos (Fin.le_def.mp hj)]
      exact nofun
    have hseq : Trial.Lines.sequence (challenges r₁) = Trial.Lines.sequence (challenges r₂) := by
      apply sequenceStable e r₁ r₂ (by rw [hscan_eq]; exact hscan (by omega))
      intro j hj
      apply hagree (Schedule.number (.inr (.inl j))) (by simp only [Schedule.number]; omega)
      rw [TrialHash.openSlot,(squeezeSlots _ 0 0 j).2,if_pos (Fin.le_def.mp hj)]
      exact nofun
    have h222 : scalar e r₁ 222 = scalar e r₂ 222 := hs 222 (by omega) (Or.inr (Or.inr (by omega)))
    have h225 : scalar e r₁ 225 = scalar e r₂ 225 := hs 225 (by omega) (Or.inr (Or.inr (by omega)))
    simp only [realArith,show ¬(r ≤ 30) by omega,show r ≠ 32 by omega,show r ≠ 33 by omega,
      show r ≠ 34 by omega,show r ≠ 49 by omega,if_false,wide,hcopy,hmix]
    apply congrArg (limb k)
    have hq_eq : batchRest (points e (challenges r₁)) (jointVec e d (actOf (X d) (copyCh e r₂))) =
        batchRest (points e (challenges r₂)) (jointVec e d (actOf (X d) (copyCh e r₂))) := by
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
        have hsc : scalar e r₁ (228 + 3 * s) = scalar e r₂ (228 + 3 * s) :=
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
    let qv := batchRest (points e (challenges r₂)) (jointVec e d (actOf (X d) (copyCh e r₂))) +
      batchBase (mixers e r₂) (freeMap (X d) + t)
    have hfm_eq : ∀ j, j < 64 →
        foldedMessage ((unrestricted (points e (challenges r₁))).mulVecLin qv) j =
        foldedMessage ((unrestricted (points e (challenges r₂))).mulVecLin qv) j := by
      intro j hj64
      simp only [foldedMessage,Concrete.Dependence.read,LinearMap.proj_apply,Matrix.mulVecLin_apply,
        Matrix.mulVec,dotProduct,Nat.mod_eq_of_lt (show 92 + j < 254 by omega)]
      apply Finset.sum_congr rfl; intro i _
      refine congrArg (· * _) ?_
      simp only [Concrete.unrestricted,if_neg (show ¬92 + j < 92 by omega),
        Nat.add_sub_cancel_left,Concrete.L,if_pos hj64,halpha,hbeta]
    have hdv_eq : ∀ j, j < 64 →
        dualVector (points e (challenges r₁)) (challenges r₁) e r₁ j =
        dualVector (points e (challenges r₂)) (challenges r₂) e r₂ j := by
      intro j _
      unfold dualVector relationWeight queryWeight
      rw [h225,h222,hseq]
      refine congrArg (· + _) ?_
      refine congrArg (· / 16) ?_
      apply Finset.sum_congr rfl; intro s _
      rw [dualWeight_eq hx ht hkap,halpha,hbeta]
    unfold certificateAt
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

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
