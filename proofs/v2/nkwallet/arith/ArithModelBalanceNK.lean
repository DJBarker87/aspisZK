import nkwallet.arith.ArithBalancedNK
import ArithModelBalance

/-!
# V2-PIN-8 Balanced Masking Model Bridge (`ArithModelBalanceNK`)

Ports `ArithModelBalance.lean` to the V2-PIN-8 (`NKSPLIT`) layout (`215` active rows,
`809` inactive rows, `2,362 = 2 × 809 + 744` spare columns, `280` selected mask columns,
`430 = 2 × 215` active columns, `D` balancing at logical row `960` = coefficient index `1`,
`H1`/`H2` balancing at logical row `1023` = coefficient index `1023`):

1. `d_coeffs_maskEval_eq_fullTrace_nk`: `derive_balanced_d_exact_nk` (balancing at row `960`)
   leaves all `280` selected `maskSlot` positions (`≥ 64`) untouched, so `maskEval` agrees
   identically with `Payment.openedAt (fullTrace pts fix u) q 3 29`.
2. `spareColNK_inj`, `separate_nk`, `active_ne_spare_nk`, `active_ne_mask_nk`, and `lastSlotNK`:
   exact disjointness and balancing-slot indexing for `V2Model.NK.Rank.{spareColNK, activeColNK}`
   and `V2.ZK5.Concrete.maskCol`.
3. `balanceNK_eq_inactSum`, `correctedNK_spare_eq`, `correctedNK_balanced`:
   exact identity between row `92 * b` of `V2Model.NK.Rank.blocksNK` and the `809`-row
   Rust inactive sum (`!isActiveMask24NK`), together with the coordinate-wise formula and
   zero-balance property of `correctedNK`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open Aeneas Aeneas.Std V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Concrete V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open V2.Coupling.Fifteen.Arith
open AspisV2Prover.aspis_core.field.quintic AspisV2Prover.f5w24_prover
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace
open V2Model.NK.Rank
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => Cost2.v2EquivF_comp

attribute [local irreducible] V2.ZK3.Concrete.column drawAt

/-! ## 1. `maskEval` invariance under D balancing at logical row `960` -/

private theorem maskSlot_ge_64 (i j : ℕ) (hi : i < 10) : 64 ≤ maskSlot i j := by
  unfold maskSlot; split_ifs <;> omega

private theorem swap_960_nk : Payment.swapDigits (960 : Fin 1024) = 15 := by decide
private theorem swap_15_nk : Payment.swapDigits (15 : Fin 1024) = 960 := by decide

private theorem logical_block_nk (b : Fin 3) (j : Fin 1024) :
    logical ⟨1024 * b.val + j.val, by omega⟩ =
      ⟨1024 * b.val + (Payment.swapDigits j).val, by omega⟩ := by
  apply Fin.ext
  unfold logical
  have hdiv : (1024 * b.val + j.val) / 1024 = b.val := by omega
  have hmod : (1024 * b.val + j.val) % 1024 = j.val := by omega
  dsimp only
  rw [hdiv]
  congr 1
  have hfin : (⟨(1024 * b.val + j.val) % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) = j :=
    Fin.ext hmod
  rw [hfin]

private theorem raw_mask_eq_nk (H : MultiRho3.Hash) (p : Forest.Derivation.Public)
    (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layout (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (k : Fin 280) :
    let raw := fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j)
    (PrivateDraws.take (Ydraw e₀ (layout raw))).2 k =
      (drawAt H p s i (logical (V2.ZK3.Concrete.maskCol k))).get
        (allRows H p s i ok _) := by
  intro raw
  have hs := selectedValue H p s i ok k
  exact Option.some.inj (hs.symm.trans (Option.some_get (allRows H p s i ok _)).symm)

/-- Under `R3.FieldOrder.layout`, the balanced `D` coefficients produced by
`AspisV2ProverPin8`'s `derive_balanced_d` (balancing at logical row `960`, coefficient index `1`)
satisfy the exact `maskEval` equality required by `HonestSum6.SumAt.of_valid_trace`
for every `q : Payment.Point`. -/
theorem d_coeffs_maskEval_eq_fullTrace_nk
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layout (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (d_rows d_coeffs : Array Quintic 1024#usize)
    (hd_exact : ∀ r : Fin 1024,
      absF (d_rows.val[r.val]'(by rw [d_rows.property]; exact r.isLt)) =
        if r.val = 960 then
          (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRows H p s i ok _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24NK t.val),
              (drawAt H p s i ⟨2048 + t.val, by omega⟩).get (allRows H p s i ok _)
        else (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRows H p s i ok _))
    (hd_coeff : ∀ j : Fin 1024,
      d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt) =
        d_rows.val[(Payment.swapDigits j).val]'(by rw [d_rows.property]; exact (Payment.swapDigits j).isLt))
    (pts : V2.ZK3.Concrete.Points) (fix : V2.ZK3.Honest.Trial.Fixed) (q : Payment.Point) :
    let raw := fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j)
    let u := V2.ZK3.Concrete.corrected pts (PrivateDraws.take (Ydraw e₀ (layout raw)))
    maskEval (fun j => absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))) q =
      Payment.openedAt (fullTrace pts fix u) q 3 29 := by
  intro raw u
  rw [fullTrace_openedAt_mask]
  have hslot_val : ∀ (a : Fin 10) (b : Fin 28),
      let k : Fin 280 := if h : b.val = 0 then ⟨270 + a.val, by omega⟩ else ⟨27 * a.val + (b.val - 1), by omega⟩
      absF (d_coeffs.val[maskSlot a.val b.val]'(by rw [d_coeffs.property]; exact maskSlot_lt a.val b.val a.isLt b.isLt)) =
        u.val.2 k := by
    intro a b k
    have hu2 : u.val.2 k = (PrivateDraws.take (Ydraw e₀ (layout raw))).2 k := by
      simp only [u, V2.ZK3.Concrete.selectedUnchanged]
    rw [hu2, raw_mask_eq_nk H p s i ok k]
    let j : Fin 1024 := ⟨maskSlot a.val b.val, maskSlot_lt a.val b.val a.isLt b.isLt⟩
    have hj_ne960 : (Payment.swapDigits j).val ≠ 960 := by
      intro hz
      have h960 : Payment.swapDigits j = (960 : Fin 1024) := Fin.ext hz
      have hinv := congrArg Payment.swapDigits h960
      rw [Payment.involution, swap_960_nk] at hinv
      have hge := maskSlot_ge_64 a.val b.val a.isLt
      have hval : maskSlot a.val b.val = 15 := congrArg Fin.val hinv
      omega
    have hcoeff := hd_coeff j
    have hrow := hd_exact (Payment.swapDigits j)
    rw [ite_eq_right hj_ne960] at hrow
    have hmcol : V2.ZK3.Concrete.maskCol k = ⟨2048 + j.val, by omega⟩ := by
      apply Fin.ext
      change 2048 + V2.ZK3.Concrete.maskIndex _ _ = 2048 + maskSlot a.val b.val
      congr 1
      rw [maskSlot_eq_maskIndex a.val b.val a.isLt]
      by_cases hb0 : b.val = 0
      · simp only [k, dite_eq_left hb0]
        have h1 : ¬ (270 + a.val < 270) := by omega
        have h2 : 270 + a.val - 270 = a.val := by omega
        simp only [h1, ite_false, h2, hb0]
      · simp only [k, dite_eq_right hb0]
        have h1 : 27 * a.val + (b.val - 1) < 270 := by omega
        have h2 : (27 * a.val + (b.val - 1)) / 27 = a.val := by omega
        have h3 : (27 * a.val + (b.val - 1)) % 27 + 1 = b.val := by omega
        simp only [h1, ite_true, h2, h3]
    have hlog : logical (V2.ZK3.Concrete.maskCol k) =
        ⟨2048 + (Payment.swapDigits j).val, by omega⟩ := by
      rw [hmcol]
      exact logical_block_nk 2 j
    change absF (d_coeffs.val[j.val]'_) = _
    rw [hcoeff, hrow]
    simp only [hlog]
  unfold maskEval Payment.maskFunction
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Payment.mono, Payment.roundAt]
  conv_lhs =>
    arg 2; ext r
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one]
  rw [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    have h0 := hslot_val r 0
    simp only [Fin.val_zero] at h0
    exact h0
  · rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => (⟨27 * p.1.val + p.2.val, by omega⟩ : Fin 270)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 _ p2 _ heq
      have h := congrArg Fin.val heq
      dsimp only at h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro m _
      refine ⟨(⟨m.val / 27, by omega⟩, ⟨m.val % 27, by omega⟩), Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro p _
      have hk := hslot_val p.1 p.2.succ
      simp only [Fin.val_succ, dite_eq_right (Nat.succ_ne_zero p.2.val), Nat.add_sub_cancel] at hk
      simp only [Fin.val_succ]
      rw [hk]
      have hq : q p.1 = q ⟨(27 * p.1.val + p.2.val) / 27, by omega⟩ :=
        congrArg q (Fin.ext (by dsimp only; omega))
      have he : p.2.val + 1 = (27 * p.1.val + p.2.val) % 27 + 1 := by omega
      rw [hq, he]

/-! ## 2. Disjointness, partition, and balancing slots for `RankNK` (`2362 / 280 / 430`) -/

private theorem column_getElem_eq (p : ℕ → Bool) {n : ℕ}
    (hlen : ((List.range 1024).filter p).length = n) (k : Fin n) :
    V2.ZK5.Concrete.column p k.val = ((List.range 1024).filter p)[k.val]'(by omega) := by
  unfold V2.ZK5.Concrete.column
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

private theorem column_spec_sym (p : ℕ → Bool) {n : ℕ}
    (hlen : ((List.range 1024).filter p).length = n) (k : Fin n) :
    V2.ZK5.Concrete.column p k.val < 1024 ∧ p (V2.ZK5.Concrete.column p k.val) = true := by
  rw [column_getElem_eq p hlen k]
  have hmem := List.mem_filter.mp (List.getElem_mem (by omega : k.val < ((List.range 1024).filter p).length))
  exact ⟨List.mem_range.mp hmem.1, hmem.2⟩

private theorem column_inj_sym (p : ℕ → Bool) {n : ℕ}
    (hlen : ((List.range 1024).filter p).length = n) :
    Function.Injective (fun k : Fin n => V2.ZK5.Concrete.column p k.val) := by
  intro a b hab
  dsimp only at hab
  rw [column_getElem_eq p hlen a, column_getElem_eq p hlen b] at hab
  have hnd : ((List.range 1024).filter p).Nodup := List.Nodup.filter p List.nodup_range
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)

private theorem column_mem_sym (p : ℕ → Bool) {n : ℕ}
    (hlen : ((List.range 1024).filter p).length = n) (j : Fin 1024) (hj : p j.val = true) :
    ∃ idx : Fin n, V2.ZK5.Concrete.column p idx.val = j.val := by
  have hmem : j.val ∈ (List.range 1024).filter p :=
    List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt, hj⟩
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  refine ⟨⟨i, by omega⟩, ?_⟩
  rw [column_getElem_eq p hlen ⟨i, by omega⟩]
  exact heq

private theorem inactiveColNK_spec (k : Fin 809) :
    V2.ZK5.Concrete.column inactiveBoolNK k.val < 1024 ∧
    inactiveBoolNK (V2.ZK5.Concrete.column inactiveBoolNK k.val) = true :=
  column_spec_sym inactiveBoolNK inactiveCountNK k

private theorem inactiveColNK_inj :
    Function.Injective (fun k : Fin 809 => V2.ZK5.Concrete.column inactiveBoolNK k.val) :=
  column_inj_sym inactiveBoolNK inactiveCountNK

private theorem spareIndex5_spec (k : Fin 744) :
    (V2.ZK5.Concrete.spareIndex k).val < 1024 ∧
    V2.ZK5.Concrete.selected (V2.ZK5.Concrete.spareIndex k).val = false := by
  have hs := column_spec_sym (fun j => !V2.ZK5.Concrete.selected j) spareCountNK k
  unfold V2.ZK5.Concrete.spareIndex
  dsimp only
  exact ⟨hs.1, by simpa using hs.2⟩

private theorem spareIndex5_inj : Function.Injective V2.ZK5.Concrete.spareIndex := by
  intro a b hab
  exact column_inj_sym (fun j => !V2.ZK5.Concrete.selected j) spareCountNK (congrArg Fin.val hab)

private theorem maskIndex5_lt (i h : ℕ) (hi : i < 10) (hh : h < 28) :
    V2.ZK5.Concrete.maskIndex i h < 1024 := by
  unfold V2.ZK5.Concrete.maskIndex; split_ifs <;> omega

private theorem maskIndex5_selected (i h : ℕ) (hi : i < 10) (hh : h < 28) :
    V2.ZK5.Concrete.selected (V2.ZK5.Concrete.maskIndex i h) = true := by
  unfold V2.ZK5.Concrete.selected V2.ZK5.Concrete.maskIndex
  split_ifs <;> simp <;> omega

private theorem maskIndex5_inj {i₁ h₁ i₂ h₂ : ℕ} (hi₁ : i₁ < 10) (hh₁ : h₁ < 28)
    (hi₂ : i₂ < 10) (hh₂ : h₂ < 28)
    (heq : V2.ZK5.Concrete.maskIndex i₁ h₁ = V2.ZK5.Concrete.maskIndex i₂ h₂) :
    i₁ = i₂ ∧ h₁ = h₂ := by
  unfold V2.ZK5.Concrete.maskIndex at heq
  split_ifs at heq <;> omega

theorem maskCol5_inj : Function.Injective V2.ZK5.Concrete.maskCol := by
  intro a b hab
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hv := congrArg Fin.val hab
  by_cases ha : a.val < 270 <;> by_cases hb : b.val < 270
  · simp only [V2.ZK5.Concrete.maskCol, ha, hb, ↓reduceIte] at hv
    have hpair := maskIndex5_inj (i₁ := a.val / 27) (h₁ := a.val % 27 + 1)
      (i₂ := b.val / 27) (h₂ := b.val % 27 + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact Fin.ext (by omega)
  · simp only [V2.ZK5.Concrete.maskCol, ha, hb, ↓reduceIte] at hv
    have hpair := maskIndex5_inj (i₁ := a.val / 27) (h₁ := a.val % 27 + 1)
      (i₂ := b.val - 270) (h₂ := 0) (by omega) (by omega) (by omega) (by decide) (by omega)
    omega
  · simp only [V2.ZK5.Concrete.maskCol, ha, hb, ↓reduceIte] at hv
    have hpair := maskIndex5_inj (i₁ := a.val - 270) (h₁ := 0)
      (i₂ := b.val / 27) (h₂ := b.val % 27 + 1) (by omega) (by decide) (by omega) (by omega) (by omega)
    omega
  · simp only [V2.ZK5.Concrete.maskCol, ha, hb, ↓reduceIte] at hv
    have hpair := maskIndex5_inj (i₁ := a.val - 270) (h₁ := 0)
      (i₂ := b.val - 270) (h₂ := 0) (by omega) (by decide) (by omega) (by decide) (by omega)
    exact Fin.ext (by omega)

private theorem maskCol5_selected (k : Fin 280) :
    (V2.ZK5.Concrete.maskCol k).val / 1024 = 2 ∧
    V2.ZK5.Concrete.selected ((V2.ZK5.Concrete.maskCol k).val % 1024) = true := by
  have hk_lt := k.isLt
  by_cases hk : k.val < 270
  · have hlt := maskIndex5_lt (k.val / 27) (k.val % 27 + 1) (by omega) (by omega)
    have hsel := maskIndex5_selected (k.val / 27) (k.val % 27 + 1) (by omega) (by omega)
    have hv : (V2.ZK5.Concrete.maskCol k).val = 2048 + V2.ZK5.Concrete.maskIndex (k.val / 27) (k.val % 27 + 1) := by
      simp [V2.ZK5.Concrete.maskCol, hk]
    rw [hv]
    exact ⟨by omega, by simpa [show (2048 + V2.ZK5.Concrete.maskIndex (k.val / 27) (k.val % 27 + 1)) % 1024 =
      V2.ZK5.Concrete.maskIndex (k.val / 27) (k.val % 27 + 1) by omega] using hsel⟩
  · have hlt := maskIndex5_lt (k.val - 270) 0 (by omega) (by decide)
    have hsel := maskIndex5_selected (k.val - 270) 0 (by omega) (by decide)
    have hv : (V2.ZK5.Concrete.maskCol k).val = 2048 + V2.ZK5.Concrete.maskIndex (k.val - 270) 0 := by
      simp [V2.ZK5.Concrete.maskCol, hk]
    rw [hv]
    exact ⟨by omega, by simpa [show (2048 + V2.ZK5.Concrete.maskIndex (k.val - 270) 0) % 1024 =
      V2.ZK5.Concrete.maskIndex (k.val - 270) 0 by omega] using hsel⟩

theorem spareColNK_inj : Function.Injective spareColNK := by
  intro a b hab
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hv := congrArg Fin.val hab
  by_cases ha : a.val < 1618 <;> by_cases hb : b.val < 1618
  · simp only [spareColNK, dite_eq_left ha, dite_eq_left hb] at hv
    have hltA : V2.ZK5.Concrete.column inactiveBoolNK (a.val % 809) < 1024 :=
      (inactiveColNK_spec ⟨a.val % 809, Nat.mod_lt _ (by decide)⟩).1
    have hltB : V2.ZK5.Concrete.column inactiveBoolNK (b.val % 809) < 1024 :=
      (inactiveColNK_spec ⟨b.val % 809, Nat.mod_lt _ (by decide)⟩).1
    have hq : a.val / 809 = b.val / 809 := by omega
    have hcol : V2.ZK5.Concrete.column inactiveBoolNK (⟨a.val % 809, Nat.mod_lt _ (by decide)⟩ : Fin 809).val =
        V2.ZK5.Concrete.column inactiveBoolNK (⟨b.val % 809, Nat.mod_lt _ (by decide)⟩ : Fin 809).val := by
      dsimp only; omega
    have hr := congrArg Fin.val (inactiveColNK_inj hcol)
    dsimp only at hr
    exact Fin.ext (by omega)
  · simp only [spareColNK, dite_eq_left ha, dite_eq_right hb] at hv
    have hltA : V2.ZK5.Concrete.column inactiveBoolNK (a.val % 809) < 1024 :=
      (inactiveColNK_spec ⟨a.val % 809, Nat.mod_lt _ (by decide)⟩).1
    have hqA : a.val / 809 < 2 := by omega
    have hsp := (spareIndex5_spec ⟨b.val - 1618, by omega⟩).1
    omega
  · simp only [spareColNK, dite_eq_right ha, dite_eq_left hb] at hv
    have hltB : V2.ZK5.Concrete.column inactiveBoolNK (b.val % 809) < 1024 :=
      (inactiveColNK_spec ⟨b.val % 809, Nat.mod_lt _ (by decide)⟩).1
    have hqB : b.val / 809 < 2 := by omega
    have hsp := (spareIndex5_spec ⟨a.val - 1618, by omega⟩).1
    omega
  · simp only [spareColNK, dite_eq_right ha, dite_eq_right hb] at hv
    have hsp : V2.ZK5.Concrete.spareIndex ⟨a.val - 1618, by omega⟩ =
        V2.ZK5.Concrete.spareIndex ⟨b.val - 1618, by omega⟩ := Fin.ext (by omega)
    have hr := congrArg Fin.val (spareIndex5_inj hsp)
    dsimp only at hr
    exact Fin.ext (by omega)

theorem separate_nk (k1 : Fin 2362) (k2 : Fin 280) :
    spareColNK k1 ≠ V2.ZK5.Concrete.maskCol k2 := by
  intro h
  have hk1_lt := k1.isLt
  have hv := congrArg Fin.val h
  have hm := maskCol5_selected k2
  by_cases h1 : k1.val < 1618
  · simp only [spareColNK, dite_eq_left h1] at hv
    have hlt : V2.ZK5.Concrete.column inactiveBoolNK (k1.val % 809) < 1024 :=
      (inactiveColNK_spec ⟨k1.val % 809, Nat.mod_lt _ (by decide)⟩).1
    have hq : k1.val / 809 < 2 := by omega
    have hdiv : (V2.ZK5.Concrete.maskCol k2).val / 1024 = 2 := hm.1
    omega
  · simp only [spareColNK, dite_eq_right h1] at hv
    let idx : Fin 744 := ⟨k1.val - 1618, by omega⟩
    have hsp := spareIndex5_spec idx
    have hmod : (V2.ZK5.Concrete.maskCol k2).val % 1024 = (V2.ZK5.Concrete.spareIndex idx).val := by
      have : (2048 + (V2.ZK5.Concrete.spareIndex idx).val) % 1024 = (V2.ZK5.Concrete.spareIndex idx).val := by
        have := hsp.1; omega
      rw [← hv, this]
    rw [hmod, hsp.2] at hm
    cases hm.2

private theorem inactive_mem_nk (j : Fin 1024) (hj : inactiveBoolNK j.val = true) :
    ∃ idx : Fin 809, V2.ZK5.Concrete.column inactiveBoolNK idx.val = j.val :=
  column_mem_sym inactiveBoolNK inactiveCountNK j hj

private theorem selected_mem_maskCol5 (j : Fin 1024) (hj : V2.ZK5.Concrete.selected j.val = true) :
    ∃ k : Fin 280, (V2.ZK5.Concrete.maskCol k).val = 2048 + j.val := by
  have hj' : (((64 ≤ j.val ∧ j.val < 320) ∨ 960 ≤ j.val) ∧ j.val % 16 < 14) := by
    simpa [V2.ZK5.Concrete.selected] using hj
  have hj_lt := j.isLt
  let i : ℕ := if j.val < 320 then (j.val - 64) / 32 else 8 + (j.val - 960) / 32
  let r : ℕ := if j.val < 320 then (j.val - 64) % 32 else (j.val - 960) % 32
  let h : ℕ := if r < 14 then r else r - 2
  have hi_lt : i < 10 := by dsimp [i]; split_ifs <;> omega
  have hr_range : r < 14 ∨ (16 ≤ r ∧ r < 30) := by dsimp [r]; split_ifs <;> omega
  have hh_lt : h < 28 := by dsimp [h]; split_ifs <;> omega
  have hmi : V2.ZK5.Concrete.maskIndex i h = j.val := by
    unfold V2.ZK5.Concrete.maskIndex; dsimp [i, h, r]; split_ifs <;> omega
  let k : Fin 280 := if hh0 : h = 0 then ⟨270 + i, by omega⟩ else ⟨27 * i + (h - 1), by omega⟩
  refine ⟨k, ?_⟩
  change 2048 + V2.ZK5.Concrete.maskIndex _ _ = 2048 + j.val
  congr 1
  by_cases hh0 : h = 0
  · simp only [k, dite_eq_left hh0, show ¬ (270 + i < 270) by omega, ite_false,
      show 270 + i - 270 = i by omega, ← hh0]; exact hmi
  · simp only [k, dite_eq_right hh0, show 27 * i + (h - 1) < 270 by omega, ite_true,
      show (27 * i + (h - 1)) / 27 = i by omega, show (27 * i + (h - 1)) % 27 + 1 = h by omega]; exact hmi

private theorem unselected_mem_spareIndex5 (j : Fin 1024) (hj : V2.ZK5.Concrete.selected j.val = false) :
    ∃ idx : Fin 744, (V2.ZK5.Concrete.spareIndex idx).val = j.val := by
  have hnot : (!V2.ZK5.Concrete.selected j.val) = true := by simp [hj]
  exact column_mem_sym (fun t => !V2.ZK5.Concrete.selected t) spareCountNK j hnot

/-- Coefficient-order balancing row for each block in V2-PIN-8:
`1023` (logical row `1023`) for `H1` (`b = 0`) and `H2` (`b = 1`),
`15` (logical row `960`, `swapDigits 15 = 960`) for `D` (`b = 2`). -/
def correctionRowNK (b : Fin 3) : ℕ :=
  if b.val < 2 then 1023 else 15

/-- Spare-column index in `Fin 2362` hitting `1024 * b + correctionRowNK b`. -/
def lastSlotNK (b : Fin 3) : Fin 2362 :=
  match b with
  | ⟨0, _⟩ => ⟨808, by decide⟩
  | ⟨1, _⟩ => ⟨1617, by decide⟩
  | ⟨2, _⟩ => ⟨1633, by decide⟩

theorem lastSlotNK_site (b : Fin 3) :
    (spareColNK (lastSlotNK b)).val = 1024 * b.val + correctionRowNK b := by
  fin_cases b <;> decide

theorem correctionRowNK_inactive (b : Fin 3) :
    inactiveBoolNK (correctionRowNK b) = true := by
  fin_cases b <;> decide

theorem correctionRowNK_logical (b : Fin 3) :
    (Payment.swapDigits ⟨correctionRowNK b, by fin_cases b <;> decide⟩).val =
      if b.val < 2 then 1023 else 960 := by
  fin_cases b <;> decide

/-! ## 3. Exact `balanceNK` and `correctedNK` formulas on `V2Model.NK.Rank.blocksNK` -/

/-- Row `92 * b` of `V2Model.NK.Rank.blocksNK pts` (the `809`-row inactive sum on block `b`). -/
def balanceNK (pts : V2.ZK5.Concrete.Points)
    (v : (Fin 2362 → F) × (Fin 280 → F)) (b : Fin 3) : F :=
  (blocksNK pts).random v ⟨92 * b.val, by omega⟩

/-- Balancing correction subtracting `balanceNK pts v m` at `lastSlotNK m` for each `m : Fin 3`. -/
def correctedNK (pts : V2.ZK5.Concrete.Points)
    (v : (Fin 2362 → F) × (Fin 280 → F)) : (Fin 2362 → F) × (Fin 280 → F) :=
  ⟨fun k => v.1 k - ∑ m : Fin 3, if k = lastSlotNK m then balanceNK pts v m else 0, v.2⟩

/-- On every block `b : Fin 3`, `balanceNK pts` applied to any physical-order table `g : Fin 3072 → F`
equals the exact `809`-row Rust inactive sum over block `b`. -/
theorem balanceNK_eq_inactSum (pts : V2.ZK5.Concrete.Points) (g : Fin 3072 → F) (b : Fin 3) :
    let v : (Fin 2362 → F) × (Fin 280 → F) :=
      (fun k => g (logical (spareColNK k)), fun k => g (logical (V2.ZK5.Concrete.maskCol k)))
    balanceNK pts v b =
      ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24NK r.val),
        g ⟨1024 * b.val + r.val, by omega⟩ := by
  intro v
  have hev : balanceNK pts v b =
      (∑ k : Fin 2362, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK k) * v.1 k) +
      (∑ k : Fin 280, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (V2.ZK5.Concrete.maskCol k) * v.2 k) := by
    simp only [balanceNK, BlocksNK.random, LinearMap.coprod_apply, blocksNK, Pi.add_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, restrictColsNK]
  rw [hev]
  have hrhs : (∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24NK r.val),
        g ⟨1024 * b.val + r.val, by omega⟩) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 1024 => inactiveBoolNK j.val),
        g (logical ⟨1024 * b.val + j.val, by omega⟩) := by
    refine Finset.sum_bij (fun r _ => Payment.swapDigits r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hm := inactiveBoolNK_iff_mask_nk (Payment.swapDigits r)
      have hswap : (Payment.swapDigits (Payment.swapDigits r)).val = r.val :=
        congrArg Fin.val (Payment.involution r)
      change inactiveBoolNK (Payment.swapDigits r).val = true
      rw [hm, hswap]; exact hr
    · intro r1 _ r2 _ h; exact Payment.involution.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨Payment.swapDigits j, ?_, Payment.involution j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hm := inactiveBoolNK_iff_mask_nk j
      rw [← hm]; exact hj
    · intro r _
      have hidx : logical ⟨1024 * b.val + (Payment.swapDigits r).val, by omega⟩ =
          ⟨1024 * b.val + r.val, by omega⟩ := by
        rw [logical_block_nk]
        apply Fin.ext; dsimp only; rw [Payment.involution r]
      rw [hidx]
  rw [hrhs]
  have hjm (col : Fin 3072) :
      jointMatrixNK pts ⟨92 * b.val, by omega⟩ col =
        if col.val / 1024 = b.val ∧ inactiveBoolNK (col.val % 1024) = true then 1 else 0 := by
    simp only [jointMatrixNK, show 92 * b.val < 276 by omega, ite_true,
      show 92 * b.val / 92 = b.val by omega, show 92 * b.val % 92 = 0 by omega, W_NK]
    by_cases h1 : col.val / 1024 = b.val
    · by_cases h2 : inactiveBoolNK (col.val % 1024) = true
      · simp only [h1, h2, and_self, ite_true]
      · simp only [h1, h2, Bool.false_eq_true, and_false, ite_false, ite_true]
    · have h1' : ¬ (b.val = col.val / 1024) := fun h => h1 h.symm
      simp only [h1, h1', false_and, ite_false]
  have hpartition : ∀ j : Fin 1024, inactiveBoolNK j.val = true →
      (∃ k : Fin 2362, spareColNK k = ⟨1024 * b.val + j.val, by omega⟩) ∨
      (∃ k : Fin 280, V2.ZK5.Concrete.maskCol k = ⟨1024 * b.val + j.val, by omega⟩) := by
    intro j hj
    by_cases hb2 : b.val < 2
    · left
      obtain ⟨idx, hidx⟩ := inactive_mem_nk j hj
      refine ⟨⟨809 * b.val + idx.val, by omega⟩, Fin.ext ?_⟩
      simp only [spareColNK, dite_eq_left (show 809 * b.val + idx.val < 1618 by omega),
        show (809 * b.val + idx.val) / 809 = b.val by omega,
        show (809 * b.val + idx.val) % 809 = idx.val by omega, hidx]
    · have hb_eq : b.val = 2 := by omega
      cases hsel : V2.ZK5.Concrete.selected j.val with
      | true =>
        right
        obtain ⟨k, hk⟩ := selected_mem_maskCol5 j hsel
        exact ⟨k, Fin.ext (by dsimp only; omega)⟩
      | false =>
        left
        obtain ⟨idx, hidx⟩ := unselected_mem_spareIndex5 j hsel
        refine ⟨⟨1618 + idx.val, by omega⟩, Fin.ext ?_⟩
        simp only [spareColNK, dite_eq_right (show ¬ (1618 + idx.val < 1618) by omega),
          Nat.add_sub_cancel_left, hidx, hb_eq]
  let f (j : Fin 1024) : F := g (logical ⟨1024 * b.val + j.val, by omega⟩)
  let S1 := Finset.univ.filter (fun j : Fin 1024 =>
    inactiveBoolNK j.val = true ∧ ∃ k : Fin 2362, spareColNK k = ⟨1024 * b.val + j.val, by omega⟩)
  let S2 := Finset.univ.filter (fun j : Fin 1024 =>
    inactiveBoolNK j.val = true ∧ ∃ k : Fin 280, V2.ZK5.Concrete.maskCol k = ⟨1024 * b.val + j.val, by omega⟩)
  have hsum1 : (∑ k : Fin 2362, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK k) * v.1 k) =
      ∑ j ∈ S1, f j := by
    have hfilt : (∑ k : Fin 2362, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK k) * v.1 k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin 2362 =>
          (spareColNK k).val / 1024 = b.val ∧ inactiveBoolNK ((spareColNK k).val % 1024) = true),
          jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK k) * v.1 k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rw [hjm (spareColNK k), ite_eq_right hnot, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => ⟨(spareColNK k).val % 1024, Nat.mod_lt _ (by decide)⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨hk.2, k, Fin.ext (by dsimp; omega)⟩
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      have hm := congrArg Fin.val heq
      exact spareColNK_inj (Fin.ext (by dsimp at hm; omega))
    · intro j hj
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨hin, k, hk⟩ := hj
      refine ⟨k, ?_, Fin.ext (by rw [hk]; dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk]
      exact ⟨by omega, by simpa [show (1024 * b.val + j.val) % 1024 = j.val by omega] using hin⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hjm (spareColNK k), ite_eq_left hk, one_mul]
      let idx : Fin 3072 := ⟨1024 * b.val + (spareColNK k).val % 1024, by omega⟩
      have hidx : spareColNK k = idx := Fin.ext (by dsimp only [idx]; omega)
      change g (logical (spareColNK k)) = g (logical idx)
      rw [hidx]
  have hsum2 : (∑ k : Fin 280, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (V2.ZK5.Concrete.maskCol k) * v.2 k) =
      ∑ j ∈ S2, f j := by
    have hfilt : (∑ k : Fin 280, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (V2.ZK5.Concrete.maskCol k) * v.2 k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin 280 =>
          (V2.ZK5.Concrete.maskCol k).val / 1024 = b.val ∧
            inactiveBoolNK ((V2.ZK5.Concrete.maskCol k).val % 1024) = true),
          jointMatrixNK pts ⟨92 * b.val, by omega⟩ (V2.ZK5.Concrete.maskCol k) * v.2 k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rw [hjm (V2.ZK5.Concrete.maskCol k), ite_eq_right hnot, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => ⟨(V2.ZK5.Concrete.maskCol k).val % 1024, Nat.mod_lt _ (by decide)⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨hk.2, k, Fin.ext (by dsimp; omega)⟩
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      have hm := congrArg Fin.val heq
      exact maskCol5_inj (Fin.ext (by dsimp at hm; omega))
    · intro j hj
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨hin, k, hk⟩ := hj
      refine ⟨k, ?_, Fin.ext (by rw [hk]; dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk]
      exact ⟨by omega, by simpa [show (1024 * b.val + j.val) % 1024 = j.val by omega] using hin⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hjm (V2.ZK5.Concrete.maskCol k), ite_eq_left hk, one_mul]
      let idx : Fin 3072 := ⟨1024 * b.val + (V2.ZK5.Concrete.maskCol k).val % 1024, by omega⟩
      have hidx : V2.ZK5.Concrete.maskCol k = idx := Fin.ext (by dsimp only [idx]; omega)
      change g (logical (V2.ZK5.Concrete.maskCol k)) = g (logical idx)
      rw [hidx]
  rw [hsum1, hsum2, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hj
      rcases hpartition j hj with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Or.inl ⟨hj, k, hk⟩
      · exact Or.inr ⟨hj, k, hk⟩
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    obtain ⟨_, k1, hk1⟩ := hj1
    obtain ⟨_, k2, hk2⟩ := hj2
    exact separate_nk k1 k2 (hk1.trans hk2.symm)

/-- Exact coordinate formula for `(correctedNK pts v).1 k`: subtracts the `809`-row Rust
inactive sum on block `b` iff `j = correctionRowNK b` (`1023` for `H1`/`H2`, `1` = logical row `960`
for `D`), and leaves every other spare coordinate unchanged. -/
theorem correctedNK_spare_eq (pts : V2.ZK5.Concrete.Points) (g : Fin 3072 → F) (k : Fin 2362) :
    let v : (Fin 2362 → F) × (Fin 280 → F) :=
      (fun k => g (logical (spareColNK k)), fun k => g (logical (V2.ZK5.Concrete.maskCol k)))
    let b : Fin 3 := ⟨(spareColNK k).val / 1024, by have := (spareColNK k).isLt; omega⟩
    let j : Fin 1024 := ⟨(spareColNK k).val % 1024, Nat.mod_lt _ (by decide)⟩
    (correctedNK pts v).1 k =
      if j.val = correctionRowNK b then
        g (logical (spareColNK k)) -
          ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24NK r.val),
            g ⟨1024 * b.val + r.val, by omega⟩
      else g (logical (spareColNK k)) := by
  intro v b j
  unfold correctedNK
  dsimp only
  have hmatch : ∀ m : Fin 3,
      (k = lastSlotNK m) ↔ (m = b ∧ j.val = correctionRowNK b) := by
    intro m
    have hsite := lastSlotNK_site m
    have hcr_lt : correctionRowNK m < 1024 := by fin_cases m <;> decide
    constructor
    · intro hkm
      have hv : (spareColNK k).val = 1024 * m.val + correctionRowNK m := by rw [hkm, hsite]
      have hmb : m = b := Fin.ext (by dsimp only [b]; omega)
      subst hmb
      exact ⟨rfl, by dsimp only [j]; omega⟩
    · rintro ⟨rfl, hj⟩
      apply spareColNK_inj
      apply Fin.ext
      rw [hsite]
      dsimp only [b, j] at hj ⊢
      omega
  by_cases hjc : j.val = correctionRowNK b
  · rw [ite_eq_left hjc, ← balanceNK_eq_inactSum pts g b]
    congr 1
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left ((hmatch b).mpr ⟨rfl, hjc⟩)]
    · intro m _ hmb
      rw [ite_eq_right (fun h => hmb ((hmatch m).mp h).1)]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [ite_eq_right hjc]
    have hzero : (∑ m : Fin 3, if k = lastSlotNK m then balanceNK pts v m else 0) = 0 := by
      apply Finset.sum_eq_zero; intro m _
      rw [ite_eq_right (fun h => hjc ((hmatch m).mp h).2)]
    rw [hzero, sub_zero]

/-- Applying `correctedNK` zeroes the `809`-row inactive sum on every block `b : Fin 3`. -/
theorem correctedNK_balanced (pts : V2.ZK5.Concrete.Points)
    (v : (Fin 2362 → F) × (Fin 280 → F)) (b : Fin 3) :
    balanceNK pts (correctedNK pts v) b = 0 := by
  have hev : ∀ u : (Fin 2362 → F) × (Fin 280 → F),
      balanceNK pts u b =
        (∑ k : Fin 2362, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK k) * u.1 k) +
        (∑ k : Fin 280, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (V2.ZK5.Concrete.maskCol k) * u.2 k) := by
    intro u
    simp only [balanceNK, BlocksNK.random, LinearMap.coprod_apply, blocksNK, Pi.add_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, restrictColsNK]
  rw [hev (correctedNK pts v)]
  have hsub : (∑ k : Fin 2362, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK k) * (correctedNK pts v).1 k) =
      (∑ k : Fin 2362, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK k) * v.1 k) -
      ∑ k : Fin 2362, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK k) *
        (∑ m : Fin 3, if k = lastSlotNK m then balanceNK pts v m else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; unfold correctedNK; dsimp only; ring
  rw [hsub]
  have hcorr : (∑ k : Fin 2362, jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK k) *
      (∑ m : Fin 3, if k = lastSlotNK m then balanceNK pts v m else 0)) = balanceNK pts v b := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single (lastSlotNK b)]
      · rw [ite_eq_left rfl]
        have hjm_one : jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK (lastSlotNK b)) = 1 := by
          have hsite := lastSlotNK_site b
          have hcr_lt : correctionRowNK b < 1024 := by fin_cases b <;> decide
          have hdiv : (spareColNK (lastSlotNK b)).val / 1024 = b.val := by rw [hsite]; omega
          have hmod : (spareColNK (lastSlotNK b)).val % 1024 = correctionRowNK b := by rw [hsite]; omega
          simp only [jointMatrixNK, show 92 * b.val < 276 by omega, ite_true,
            show 92 * b.val / 92 = b.val by omega, show 92 * b.val % 92 = 0 by omega,
            W_NK, hdiv, hmod, correctionRowNK_inactive b]
        rw [hjm_one, one_mul]
      · intro k _ hne; rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m _ hmb
      apply Finset.sum_eq_zero; intro k _
      by_cases hkm : k = lastSlotNK m
      · subst hkm
        rw [ite_eq_left rfl]
        have hsite := lastSlotNK_site m
        have hcr_lt : correctionRowNK m < 1024 := by fin_cases m <;> decide
        have hdiv : (spareColNK (lastSlotNK m)).val / 1024 = m.val := by rw [hsite]; omega
        have hne_val : b.val ≠ m.val := fun h => hmb (Fin.ext h).symm
        have hjm_zero : jointMatrixNK pts ⟨92 * b.val, by omega⟩ (spareColNK (lastSlotNK m)) = 0 := by
          simp only [jointMatrixNK, show 92 * b.val < 276 by omega, ite_true,
            show 92 * b.val / 92 = b.val by omega, hdiv, hne_val, ite_false]
        rw [hjm_zero, zero_mul]
      · rw [ite_eq_right hkm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hcorr]
  have hcur := hev v
  dsimp only [correctedNK]
  rw [hcur]
  ring

#print axioms d_coeffs_maskEval_eq_fullTrace_nk
#print axioms spareColNK_inj
#print axioms separate_nk
#print axioms lastSlotNK_site
#print axioms balanceNK_eq_inactSum
#print axioms correctedNK_spare_eq
#print axioms correctedNK_balanced

end V2.NKWallet.Arith
