import nkwallet.mask.B12P14AttemptedNK
import B12P14Causal

/-!
# NK Full Trace Lifting and Sumcheck / Helper Causality (`B12P14CausalNK`)

Ports the layout-dependent core of `B12P14Causal.lean` to the `V2-PIN-8` / `NKSPLIT` layout
(`809` inactive rows, `215` active rows, `139` copy links, `2,362` spare columns, `430` active
helper columns, `rowsNK`, `sumsNK`, `terminalAtNK`).

Provides:
1. `fullTraceNK`: lifts `(fix : FixedNK, u : BalancedNK p)` to a full `IOP.Trace F` with `809`
   inactive helper entries in columns `27, 28` and the `280` selected mask coordinates in column `29`.
2. `inactive_col_is_inactive_nk` and `balance_helper_sum_nk`: proves that the `809` inactive
   helper entries in each column sum to `0` for every `u : BalancedNK p`.
3. `fullTraceNK_openedAt_base`, `fullTraceNK_openedAt_helper`, `fullTraceNK_openedAt_mask`:
   exact opening identities connecting `fullTraceNK` to `varyNK p fix u x`.
4. `terminalAtNK_varyNK_eq`: identifies the 139-link `terminalAtNK` evaluation on `varyNK` with
   the evaluation on `openedAt (fullTraceNK p fix u) x`.
5. `ValidPaymentRowsNK`, `fullTraceNK_rows_zero`, and `fullTraceNK_sums_zero`: proves that adding
   balanced inactive helpers over the `809` inactive rows preserves all `33` NK row equations
   (`rowsNK`) and all `4` helper column sum equations (`sumsNK`).
-/

noncomputable section
namespace V2.NKWallet.Mask.CausalNK

open Finset LinearMap
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO
open V2.ZK5 V2.ZK5.Concrete
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.AttemptedNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

attribute [local irreducible] column blocksNK correctedNK V2.ZK5.Concrete.full W_NK L_NK

/-! ## 1. NK full-trace lifting (`fullTraceNK`) and `809`-entry helper balance -/

/-- Lift `(fix : FixedNK, u : BalancedNK p)` to a full coefficient-order trace over `F`:
columns `0..26` match `fix.t`, columns `27..28` add the `809` inactive helper entries from
`u.val.1`, and column `29` places the `280` selected mask entries `u.val.2`. -/
def fullTraceNK (p : Points) (fix : FixedNK) (u : BalancedNK p) : IOP.Trace F := fun c r =>
  if c.val < 27 then fix.t c r
  else if c.val = 27 then
    fix.t 27 r + ∑ j : Fin 809,
      if (Payment.number r).val = column inactiveBoolNK j.val then
        u.val.1 ⟨j.val, by omega⟩
      else 0
  else if c.val = 28 then
    fix.t 28 r + ∑ j : Fin 809,
      if (Payment.number r).val = column inactiveBoolNK j.val then
        u.val.1 ⟨809 + j.val, by omega⟩
      else 0
  else V2.ZK3.Campaign.Seeded.Online.Wire.Joint.maskCoeffVec u.val.2 (Payment.number r)

theorem inactive_col_is_inactive_nk (j : Fin 809) :
    inactiveBoolNK (column inactiveBoolNK j.val) = true := by
  have h := (column_spec inactiveBoolNK j.val).2
  rcases h with h0 | h1
  · exfalso
    have hj : j.val < ((List.range 1024).filter inactiveBoolNK).length := by
      rw [inactiveCountNK]; exact j.isLt
    have hget : column inactiveBoolNK j.val =
        ((List.range 1024).filter inactiveBoolNK)[j.val]'hj := by
      unfold column; rw [List.getElem?_eq_getElem hj]; rfl
    have hmem := (List.mem_filter.mp (List.getElem_mem hj)).2
    rw [← hget, h0] at hmem
    exact absurd hmem (by decide)
  · exact h1

/-- Every `u : BalancedNK p` has zero sum over each block of `809` inactive helper entries. -/
theorem balance_helper_sum_nk (p : Points) (u : BalancedNK p) (b : Fin 2) :
    ∑ j : Fin 809, u.val.1 ⟨809 * b.val + j.val, by omega⟩ = 0 := by
  have hbal : balance ((blocksNK p).random u.val) ⟨b.val, by omega⟩ = 0 :=
    congrFun u.property ⟨b.val, by omega⟩
  have ev : balance ((blocksNK p).random u.val) ⟨b.val, by omega⟩ =
      (∑ k : Fin 2362, jointMatrixNK p ⟨92 * b.val, by omega⟩ (spareColNK k) * u.val.1 k) +
      (∑ k : Fin 280, jointMatrixNK p ⟨92 * b.val, by omega⟩ (maskCol k) * u.val.2 k) := by
    simp only [balance, LinearMap.pi_apply, LinearMap.proj_apply, BlocksNK.random,
      LinearMap.coprod_apply, blocksNK, Pi.add_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, restrictColsNK]
  rw [ev] at hbal
  have hmask : ∑ k : Fin 280, jointMatrixNK p ⟨92 * b.val, by omega⟩ (maskCol k) * u.val.2 k = 0 := by
    apply Finset.sum_eq_zero; intro k _
    have hge : 2048 ≤ (maskCol k).val := Nat.le_add_right 2048 _
    have hlt : (maskCol k).val < 3072 := (maskCol k).isLt
    have hdiv : (maskCol k).val / 1024 = 2 := by omega
    have hne : (92 * b.val) / 92 ≠ (maskCol k).val / 1024 := by omega
    simp only [jointMatrixNK, ite_eq_left (show 92 * b.val < 276 by omega), ite_eq_right hne, zero_mul]
  rw [hmask, add_zero] at hbal
  have hspare : (∑ k : Fin 2362, jointMatrixNK p ⟨92 * b.val, by omega⟩ (spareColNK k) * u.val.1 k) =
      ∑ j : Fin 809, u.val.1 ⟨809 * b.val + j.val, by omega⟩ := by
    have split1 : ∀ k : Fin 2362,
        jointMatrixNK p ⟨92 * b.val, by omega⟩ (spareColNK k) * u.val.1 k =
        if 809 * b.val ≤ k.val ∧ k.val < 809 * (b.val + 1) then u.val.1 k else 0 := by
      intro k
      simp only [jointMatrixNK, ite_eq_left (show 92 * b.val < 276 by omega),
        show (92 * b.val) / 92 = b.val by omega, show (92 * b.val) % 92 = 0 by omega]
      by_cases hlt1618 : k.val < 1618
      · have hcol : (spareColNK k).val = 1024 * (k.val / 809) + column inactiveBoolNK (k.val % 809) := by
          simp only [spareColNK, dite_eq_left hlt1618]
        have hltc : column inactiveBoolNK (k.val % 809) < 1024 := (column_spec _ _).1
        have hdiv : (spareColNK k).val / 1024 = k.val / 809 := by rw [hcol]; omega
        have hmod : (spareColNK k).val % 1024 = column inactiveBoolNK (k.val % 809) := by rw [hcol]; omega
        rw [hdiv, hmod]
        by_cases hb : b.val = k.val / 809
        · have hrange : 809 * b.val ≤ k.val ∧ k.val < 809 * (b.val + 1) := by omega
          have hin : inactiveBoolNK (column inactiveBoolNK (k.val % 809)) = true :=
            inactive_col_is_inactive_nk ⟨k.val % 809, Nat.mod_lt _ (by decide)⟩
          simp only [ite_eq_left hb, W_NK, ite_true, hin, one_mul, ite_eq_left hrange]
        · have hnr : ¬ (809 * b.val ≤ k.val ∧ k.val < 809 * (b.val + 1)) := by omega
          simp only [ite_eq_right hb, zero_mul, ite_eq_right hnr]
      · have hcol : (spareColNK k).val = 2048 + (spareIndex ⟨k.val - 1618, by omega⟩).val := by
          simp only [spareColNK, dite_eq_right hlt1618]
        have hlt2 : (spareIndex ⟨k.val - 1618, by omega⟩).val < 1024 := (spareIndex _).isLt
        have hdiv : (spareColNK k).val / 1024 = 2 := by rw [hcol]; omega
        have hne : b.val ≠ (spareColNK k).val / 1024 := by rw [hdiv]; omega
        have hnr : ¬ (809 * b.val ≤ k.val ∧ k.val < 809 * (b.val + 1)) := by omega
        simp only [ite_eq_right hne, zero_mul, ite_eq_right hnr]
    simp_rw [split1]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk => (⟨k.val - 809 * b.val, by
        have h := (Finset.mem_filter.mp hk).2; omega⟩ : Fin 809))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ eq
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      have hv : k₁.val - 809 * b.val = k₂.val - 809 * b.val := congrArg Fin.val eq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨809 * b.val + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, by dsimp; omega⟩⟩, ?_⟩
      apply Fin.ext; simp only; omega
    · intro k hk
      have h1 := (Finset.mem_filter.mp hk).2
      exact congrArg u.val.1 (Fin.ext (by simp only; omega))
  rw [hspare] at hbal
  exact hbal

/-! ## 2. Opening identities connecting `fullTraceNK` and `varyNK` -/

theorem fullTraceNK_openedAt_base (p : Points) (fix : FixedNK) (u : BalancedNK p)
    (x : Point) (b : Fin 4) (c : Fin 27) :
    openedAt (fullTraceNK p fix u) x b (baseCol c) = openedAt fix.t x b (baseCol c) := by
  simp only [openedAt]
  apply Finset.sum_congr rfl
  intro j _
  have hlt : (baseCol c).val < 27 := c.isLt
  simp only [fullTraceNK, ite_eq_left hlt]

theorem fullTraceNK_openedAt_helper (p : Points) (fix : FixedNK) (u : BalancedNK p)
    (x : Point) (b : Fin 2) :
    openedAt (fullTraceNK p fix u) x 0 (if b = 0 then 27 else 28) =
      openedAt fix.t x 0 (if b = 0 then 27 else 28) + paddingNK p x b u := by
  have hcol : ∀ r, fullTraceNK p fix u (if b = 0 then 27 else 28) r =
      fix.t (if b = 0 then 27 else 28) r +
      ∑ j : Fin 809,
        if (Payment.number r).val = column inactiveBoolNK j.val then
          u.val.1 ⟨809 * b.val + j.val, by omega⟩
        else 0 := by
    intro r
    by_cases hb : b = 0
    · subst b
      simp only [ite_true, fullTraceNK, show (27 : Col).val = 27 from rfl,
        show ¬ (27 < 27) by decide, ite_false, Fin.val_zero, mul_zero, zero_add]
    · have hb1 : b = 1 := Fin.ext (by have := b.isLt; have : b.val ≠ 0 := fun h => hb (Fin.ext h); omega)
      subst b
      simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, fullTraceNK,
        show (28 : Col).val = 28 from rfl, show ¬ (28 < 27) by decide,
        show (28 : ℕ) ≠ 27 by decide, ite_true, Fin.val_one, mul_one]
  simp only [openedAt, hcol, add_mul, Finset.sum_add_distrib]
  refine congrArg (openedAt fix.t x 0 (if b = 0 then 27 else 28) + ·) ?_
  have hvar : paddingNK p x b u =
      ∑ j : Fin 809, weights (pts5 x) 0 (column inactiveBoolNK j.val) *
        u.val.1 ⟨809 * b.val + j.val, by omega⟩ := by
    simp only [paddingNK, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.fst_apply, Submodule.coe_subtype, smul_eq_mul]
  rw [hvar]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let r₀ : Row := Payment.number.symm ⟨column inactiveBoolNK j.val, (column_spec _ _).1⟩
  rw [Finset.sum_eq_single r₀]
  · have hr₀ : (Payment.number r₀).val = column inactiveBoolNK j.val := by simp [r₀]
    rw [ite_eq_left hr₀, hr₀, mul_comm]
    rfl
  · intro r _ hne
    have hnr : (Payment.number r).val ≠ column inactiveBoolNK j.val := by
      intro eq
      apply hne
      apply Payment.number.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext eq
    rw [ite_eq_right hnr, zero_mul]
  · simp

theorem fullTraceNK_openedAt_mask (p : Points) (fix : FixedNK) (u : BalancedNK p) (x : Point) :
    openedAt (fullTraceNK p fix u) x 3 29 = maskEvalNK p x u := by
  rw [Payment.maskValue]
  have hcol : ∀ i : Fin 10, ∀ j : Fin 28,
      fullTraceNK p fix u 29 (Payment.number.symm (Payment.wrap (V2.ZK.Concrete.maskIndex i.val j.val))) =
        if j.val = 0 then u.val.2 ⟨270 + i.val, by omega⟩
        else u.val.2 ⟨27 * i.val + (j.val - 1), by omega⟩ := by
    intro i j
    have hidx : V2.ZK.Concrete.maskIndex i.val j.val = maskIndex i.val j.val := rfl
    rw [hidx]
    have hlt : maskIndex i.val j.val < 1024 := (V2.ZK5.Concrete.position i j).2
    have hwrap : (Payment.wrap (maskIndex i.val j.val)).val = maskIndex i.val j.val :=
      Nat.mod_eq_of_lt hlt
    simp only [fullTraceNK, show (29 : Col).val = 29 from rfl,
      show ¬ (29 < 27) by decide, show (29 : ℕ) ≠ 27 by decide, show (29 : ℕ) ≠ 28 by decide,
      ite_false, Equiv.apply_symm_apply, V2.ZK3.Campaign.Seeded.Online.Wire.Joint.maskCoeffVec,
      hwrap]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [show V2.ZK3.Concrete.maskIndex i.val j.val = maskIndex i.val j.val from rfl,
          ite_true]
        split_ifs <;> rfl
      · intro j' _ hne
        have heq : maskIndex i.val j.val ≠ V2.ZK3.Concrete.maskIndex i.val j'.val := fun eq =>
          hne (V2.ZK5.Concrete.unique i i j j' eq).2.symm
        rw [ite_eq_right heq]
      · simp
    · intro i' _ hne
      apply Finset.sum_eq_zero; intro j' _
      have heq : maskIndex i.val j.val ≠ V2.ZK3.Concrete.maskIndex i'.val j'.val := fun eq =>
        hne (V2.ZK5.Concrete.unique i i' j j' eq).1.symm
      rw [ite_eq_right heq]
    · simp
  simp_rw [hcol]
  rfl

theorem terminalAtNK_varyNK_eq (s : Statement) (p : Points) (fix : FixedNK)
    (ht29 : ∀ r, fix.t 29 r = 0) (u : BalancedNK p) (η : F) (x : Point) :
    terminalAtNK s fix.z fix.theta fix.y fix.mu η x (varyNK p fix u x) =
      terminalAtNK s fix.z fix.theta fix.y fix.mu η x (openedAt (fullTraceNK p fix u) x) := by
  have h29 : openedAt fix.t x 3 29 = 0 := by
    simp only [openedAt, ht29, zero_mul, Finset.sum_const_zero]
  have ha3 : varyNK p fix u x 3 29 = openedAt (fullTraceNK p fix u) x 3 29 := by
    rw [fullTraceNK_openedAt_mask p fix u x]
    simp only [varyNK, show (3 : Fin 4) ≠ 0 by decide, false_and, ite_false, and_self, ite_true,
      h29, zero_add]
  have ha27 : varyNK p fix u x 0 27 = openedAt (fullTraceNK p fix u) x 0 27 := by
    have h := fullTraceNK_openedAt_helper p fix u x 0
    simp only [ite_true] at h
    rw [h]
    simp only [varyNK, and_self, ite_true]
  have ha28 : varyNK p fix u x 0 28 = openedAt (fullTraceNK p fix u) x 0 28 := by
    have h := fullTraceNK_openedAt_helper p fix u x 1
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
    rw [h]
    simp only [varyNK, show (28 : Col) ≠ 27 by decide, and_false, ite_false, and_self, ite_true]
  have hbase : ∀ b (c : Fin 27), varyNK p fix u x b (baseCol c) =
      openedAt (fullTraceNK p fix u) x b (baseCol c) := by
    intro b c
    rw [fullTraceNK_openedAt_base p fix u x b c]
    have hne (k : Col) (hk : 27 ≤ k.val) : baseCol c ≠ k :=
      fun he => (show c.val ≠ k.val by omega) (congrArg Fin.val he)
    simp only [varyNK, hne 27 (by decide), hne 28 (by decide), hne 29 (by decide),
      and_false, ite_false]
  have hat : atPointNK s fix.z x (varyNK p fix u x) =
      atPointNK s fix.z x (openedAt (fullTraceNK p fix u) x) := by
    funext j
    unfold atPointNK helperAtNK atSlotNK
    simp only [hbase, ha27, ha28]
  unfold terminalAtNK
  rw [ha3, ha27, ha28, hat]

/-! ## 3. Preservation of all `33` NK row equations and `4` helper sum equations (`fullTraceNK_rows_zero`, `fullTraceNK_sums_zero`) -/

/-- Valid 139-link NK row-and-sum payment predicate (mirroring `B12P14Causal.ValidPayment`). -/
def ValidPaymentRowsNK (s : Statement) (t : IOP.Witness M) (actOf : ActiveFnNK) : Prop :=
  ∀ (x : V M 8246) (z : IOP.Challenges F),
    (∀ r : Row, ∀ j : Fin 33, rowsNK s z (realTraceNK t x (actOf x z)) r j = 0) ∧
    (∀ j : Fin 4, sumsNK (realTraceNK t x (actOf x z)) j = 0)

theorem inactiveNK_eq_inactiveBoolNK (j : Fin 1024) :
    inactiveNK j = inactiveBoolNK j.val := by
  fin_cases j <;> decide

theorem fullTraceNK_rows_zero (s : Statement) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK s t actOf) (e : Fin orderF ≃ F) (p : Points)
    (x : V M 8246) (raw : Fin 245 → V2.Sound.RO.Digest) (u : BalancedNK p)
    (r : Row) (j : Fin 33) :
    let act := actOf x (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.copyCh e raw)
    let fix := realFixedNK e t x raw act
    rowsNK s fix.z (fullTraceNK p fix u) r j = 0 := by
  intro act fix
  have hbase : Payment.base (fullTraceNK p fix u) = Payment.base fix.t := by
    funext c r'
    simp only [Payment.base, fullTraceNK, ite_eq_left (show (baseCol c).val < 27 from c.isLt)]
  have hact_eq : inactiveNK (Payment.number r) = false →
      fullTraceNK p fix u 27 r = fix.t 27 r ∧ fullTraceNK p fix u 28 r = fix.t 28 r := by
    intro ha
    rw [inactiveNK_eq_inactiveBoolNK] at ha
    have hzero : ∀ b : Fin 2, (∑ k : Fin 809,
        if (Payment.number r).val = column inactiveBoolNK k.val then
          u.val.1 ⟨809 * b.val + k.val, by omega⟩
        else 0) = 0 := by
      intro b
      apply Finset.sum_eq_zero; intro k _
      rw [ite_eq_right]
      intro eq
      have hi := inactive_col_is_inactive_nk k
      rw [← eq, ha] at hi
      contradiction
    constructor
    · simp only [fullTraceNK, show (27 : Col).val = 27 from rfl,
        show ¬ (27 < 27) by decide, ite_false, ite_true]
      simpa only [Fin.val_zero, mul_zero, zero_add, add_zero] using congrArg (fix.t 27 r + ·) (hzero 0)
    · simp only [fullTraceNK, show (28 : Col).val = 28 from rfl,
        show ¬ (28 < 27) by decide, show (28 : ℕ) ≠ 27 by decide, ite_false, ite_true]
      simpa only [Fin.val_one, mul_one, add_zero] using congrArg (fix.t 28 r + ·) (hzero 1)
  have eq : rowsNK s fix.z (fullTraceNK p fix u) r j = rowsNK s fix.z fix.t r j := by
    unfold rowsNK
    by_cases h1 : j.val < 31
    · rw [dite_eq_left h1, dite_eq_left h1, hbase]
    · rw [dite_eq_right h1, dite_eq_right h1]
      by_cases h2 : inactiveNK (Payment.number r) = true
      · rw [ite_eq_left h2, ite_eq_left h2]
      · have hf : inactiveNK (Payment.number r) = false := Bool.eq_false_iff.mpr h2
        obtain ⟨h27, h28⟩ := hact_eq hf
        rw [ite_eq_right h2, ite_eq_right h2, hbase]
        split_ifs
        · rw [h27]
        · rw [h28]
  rw [eq]
  exact (hv x fix.z).1 r j

theorem fullTraceNK_sums_zero (s : Statement) (t : IOP.Witness M) (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK s t actOf) (e : Fin orderF ≃ F) (p : Points)
    (x : V M 8246) (raw : Fin 245 → V2.Sound.RO.Digest) (u : BalancedNK p)
    (j : Fin 4) :
    let act := actOf x (V2.ZK3.Campaign.Seeded.Online.Wire.Joint.copyCh e raw)
    let fix := realFixedNK e t x raw act
    sumsNK (fullTraceNK p fix u) j = 0 := by
  intro act fix
  have hcol (b : Fin 2) :
      (∑ r : Row, fullTraceNK p fix u (if b = 0 then 27 else 28) r) =
      (∑ r : Row, fix.t (if b = 0 then 27 else 28) r) := by
    have hrow : ∀ r : Row, fullTraceNK p fix u (if b = 0 then 27 else 28) r =
        fix.t (if b = 0 then 27 else 28) r +
        ∑ k : Fin 809,
          if (Payment.number r).val = column inactiveBoolNK k.val then
            u.val.1 ⟨809 * b.val + k.val, by omega⟩
          else 0 := by
      intro r
      by_cases hb : b = 0
      · subst b
        simp only [ite_true, fullTraceNK, show (27 : Col).val = 27 from rfl,
          show ¬ (27 < 27) by decide, ite_false, Fin.val_zero, mul_zero, zero_add]
      · have hb1 : b = 1 := Fin.ext (by have := b.isLt; have : b.val ≠ 0 := fun h => hb (Fin.ext h); omega)
        subst b
        simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, fullTraceNK,
          show (28 : Col).val = 28 from rfl, show ¬ (28 < 27) by decide,
          show (28 : ℕ) ≠ 27 by decide, ite_true, Fin.val_one, mul_one]
    simp_rw [hrow, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    have hzero : (∑ k : Fin 809, ∑ r : Row,
        if (Payment.number r).val = column inactiveBoolNK k.val then
          u.val.1 ⟨809 * b.val + k.val, by omega⟩
        else 0) = 0 := by
      have heach (k : Fin 809) : (∑ r : Row,
          if (Payment.number r).val = column inactiveBoolNK k.val then
            u.val.1 ⟨809 * b.val + k.val, by omega⟩
          else 0) = u.val.1 ⟨809 * b.val + k.val, by omega⟩ := by
        let r₀ : Row := Payment.number.symm ⟨column inactiveBoolNK k.val, (column_spec _ _).1⟩
        rw [Finset.sum_eq_single r₀]
        · simp [r₀]
        · intro r _ hne
          rw [ite_eq_right]
          intro eq; apply hne; apply Payment.number.injective
          rw [Equiv.apply_symm_apply]; exact Fin.ext eq
        · simp
      simp_rw [heach]
      exact balance_helper_sum_nk p u b
    rw [hzero, add_zero]
  have hinact (b : Fin 2) :
      (∑ r : Row, if inactiveNK (Payment.number r) then fullTraceNK p fix u (if b = 0 then 27 else 28) r else 0) =
      (∑ r : Row, if inactiveNK (Payment.number r) then fix.t (if b = 0 then 27 else 28) r else 0) := by
    have hrow : ∀ r : Row, (if inactiveNK (Payment.number r) then fullTraceNK p fix u (if b = 0 then 27 else 28) r else 0) =
        (if inactiveNK (Payment.number r) then fix.t (if b = 0 then 27 else 28) r else 0) +
        (if inactiveNK (Payment.number r) then
          ∑ k : Fin 809,
            if (Payment.number r).val = column inactiveBoolNK k.val then
              u.val.1 ⟨809 * b.val + k.val, by omega⟩
            else 0
        else 0) := by
      intro r
      by_cases hr : inactiveNK (Payment.number r) = true
      · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hr]
        by_cases hb : b = 0
        · subst b
          simp only [ite_true, fullTraceNK, show (27 : Col).val = 27 from rfl,
            show ¬ (27 < 27) by decide, ite_false, Fin.val_zero, mul_zero, zero_add]
        · have hb1 : b = 1 := Fin.ext (by have := b.isLt; have : b.val ≠ 0 := fun h => hb (Fin.ext h); omega)
          subst b
          simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, fullTraceNK,
            show (28 : Col).val = 28 from rfl, show ¬ (28 < 27) by decide,
            show (28 : ℕ) ≠ 27 by decide, ite_true, Fin.val_one, mul_one]
      · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr, add_zero]
    simp_rw [hrow, Finset.sum_add_distrib]
    have hzero : (∑ r : Row, if inactiveNK (Payment.number r) then
        ∑ k : Fin 809,
          if (Payment.number r).val = column inactiveBoolNK k.val then
            u.val.1 ⟨809 * b.val + k.val, by omega⟩
          else 0
        else 0) = 0 := by
      have hdrop : ∀ r : Row, (if inactiveNK (Payment.number r) then
          ∑ k : Fin 809,
            if (Payment.number r).val = column inactiveBoolNK k.val then
              u.val.1 ⟨809 * b.val + k.val, by omega⟩
            else 0
          else 0) =
          ∑ k : Fin 809,
            if (Payment.number r).val = column inactiveBoolNK k.val then
              u.val.1 ⟨809 * b.val + k.val, by omega⟩
            else 0 := by
        intro r
        split_ifs with hr
        · rfl
        · symm; apply Finset.sum_eq_zero; intro k _
          rw [ite_eq_right]; intro eq
          have hi := inactive_col_is_inactive_nk k
          rw [← eq, ← inactiveNK_eq_inactiveBoolNK] at hi
          exact hr hi
      simp_rw [hdrop]
      rw [Finset.sum_comm]
      have heach (k : Fin 809) : (∑ r : Row,
          if (Payment.number r).val = column inactiveBoolNK k.val then
            u.val.1 ⟨809 * b.val + k.val, by omega⟩
          else 0) = u.val.1 ⟨809 * b.val + k.val, by omega⟩ := by
        let r₀ : Row := Payment.number.symm ⟨column inactiveBoolNK k.val, (column_spec _ _).1⟩
        rw [Finset.sum_eq_single r₀]
        · simp [r₀]
        · intro r _ hne
          rw [ite_eq_right]
          intro eq; apply hne; apply Payment.number.injective
          rw [Equiv.apply_symm_apply]; exact Fin.ext eq
        · simp
      simp_rw [heach]
      exact balance_helper_sum_nk p u b
    rw [hzero, add_zero]
  have eq : sumsNK (fullTraceNK p fix u) j = sumsNK fix.t j := by
    unfold sumsNK
    fin_cases j
    · simpa only [Fin.isValue, Fin.val_zero, Nat.zero_mod, true_or, ite_true,
        show (0 : ℕ) < 2 by decide] using hcol 0
    · simpa only [Fin.isValue, Fin.val_one, show (1 : ℕ) % 2 ≠ 0 by decide, false_or,
        show (1 : ℕ) < 2 by decide, ite_true] using hinact 0
    · simpa only [Fin.isValue, Fin.val_two, show (2 : ℕ) % 2 = 0 by decide, true_or,
        ite_true, show ¬ (2 : ℕ) < 2 by decide, ite_false,
        show (1 : Fin 2) ≠ 0 by decide] using hcol 1
    · simpa only [Fin.isValue, show (3 : Fin 4).val = 3 from rfl,
        show (3 : ℕ) % 2 ≠ 0 by decide, false_or, show ¬ (3 : ℕ) < 2 by decide, ite_false,
        show (1 : Fin 2) ≠ 0 by decide] using hinact 1
  rw [eq]
  exact (hv x fix.z).2 j

#print axioms inactive_col_is_inactive_nk
#print axioms balance_helper_sum_nk
#print axioms fullTraceNK_openedAt_base
#print axioms fullTraceNK_openedAt_helper
#print axioms fullTraceNK_openedAt_mask
#print axioms terminalAtNK_varyNK_eq
#print axioms fullTraceNK_rows_zero
#print axioms fullTraceNK_sums_zero

end V2.NKWallet.Mask.CausalNK
