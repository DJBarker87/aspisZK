import FoldedWeightMath
import RowSamples

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
local notation "m" => Record.excluded

/-! ### 1. Pure algebraic identities for `eqProd`, `digitWeight`, `dual` and `V2.ZK.Concrete.row` -/

theorem eqProd_digits_prod (rVal : ℕ → F) (t : Fin 64) :
    eqProd rVal 6 t.val =
      digitWeight rVal 0 (t.val % 4) *
      digitWeight rVal 1 ((t.val / 4) % 4) *
      digitWeight rVal 2 (t.val / 16) := by
  have hlt := t.isLt
  have hb0 : t.val.testBit 0 = (t.val % 4).testBit 0 := by
    apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hb1 : t.val.testBit 1 = (t.val % 4).testBit 1 := by
    apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb2 : t.val.testBit 2 = ((t.val / 4) % 4).testBit 0 := by
    apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hb3 : t.val.testBit 3 = ((t.val / 4) % 4).testBit 1 := by
    apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  have hb4 : t.val.testBit 4 = (t.val / 16).testBit 0 := by
    apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hb5 : t.val.testBit 5 = (t.val / 16).testBit 1 := by
    apply Bool.eq_iff_iff.mpr; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
  simp only [eqProd, digitWeight, hb0, hb1, hb2, hb3, hb4, hb5]
  ring

theorem sum_fin64_digits (f : ℕ → ℕ → ℕ → F) :
    (∑ d0 : Fin 4, ∑ d1 : Fin 4, ∑ d2 : Fin 4, f d0.val d1.val d2.val) =
      ∑ t : Fin 64, f (t.val % 4) ((t.val / 4) % 4) (t.val / 16) := by
  let e : Fin 4 × Fin 4 × Fin 4 ≃ Fin 64 :=
    { toFun := fun ⟨d0, d1, d2⟩ => ⟨d0.val + 4 * d1.val + 16 * d2.val, by omega⟩
      invFun := fun t => (⟨t.val % 4, by omega⟩, ⟨(t.val / 4) % 4, by omega⟩, ⟨t.val / 16, by omega⟩)
      left_inv := fun ⟨d0, d1, d2⟩ => by
        ext <;> dsimp only <;> omega
      right_inv := fun t => by
        apply Fin.ext; dsimp only; omega }
  rw [← Equiv.sum_comp e (fun t : Fin 64 => f (t.val % 4) ((t.val / 4) % 4) (t.val / 16))]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro d0 _
  apply Finset.sum_congr rfl; intro d1 _
  apply Finset.sum_congr rfl; intro d2 _
  have h1 : (e (d0, d1, d2)).val % 4 = d0.val := by
    change (d0.val + 4 * d1.val + 16 * d2.val) % 4 = d0.val; omega
  have h2 : ((e (d0, d1, d2)).val / 4) % 4 = d1.val := by
    change ((d0.val + 4 * d1.val + 16 * d2.val) / 4) % 4 = d1.val; omega
  have h3 : (e (d0, d1, d2)).val / 16 = d2.val := by
    change (d0.val + 4 * d1.val + 16 * d2.val) / 16 = d2.val; omega
  rw [h1, h2, h3]

theorem prod_eq_sum_eqProd : ∀ (n : ℕ) (rVal c : ℕ → F),
    (∏ i ∈ Finset.range n, ((1 - rVal i) * (1 - c i) + rVal i * c i)) =
      ∑ t : Fin (2 ^ n), eqProd rVal n t.val *
        ∏ i ∈ Finset.range n, if t.val.testBit i then c i else 1 - c i
  | 0, rVal, c => by
    simp [eqProd]
  | n + 1, rVal, c => by
    rw [Finset.prod_range_succ, prod_eq_sum_eqProd n rVal c]
    let e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
      { toFun := fun ⟨t, b⟩ => ⟨t.val + 2 ^ n * b.val, by
          have hb := b.isLt; have ht := t.isLt
          have hp : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
          nlinarith⟩
        invFun := fun t => (⟨t.val % 2 ^ n, Nat.mod_lt _ (by positivity)⟩,
          ⟨t.val / 2 ^ n, by
            have ht : t.val < 2 ^ n * 2 := by simpa [pow_succ] using t.isLt
            exact Nat.div_lt_of_lt_mul (by linarith)⟩)
        left_inv := fun ⟨t, b⟩ => by
          have hb := b.isLt; have ht := t.isLt
          ext <;> dsimp only
          · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
          · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ht, zero_add]
        right_inv := fun t => by
          apply Fin.ext; dsimp only; exact Nat.mod_add_div t.val (2 ^ n) }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fin.sum_univ_two]
    have hbit_lt : ∀ (b : Fin 2) (i : ℕ), i < n →
        (e (t, b)).val.testBit i = t.val.testBit i := by
      intro b i hi
      have heval : (e (t, b)).val = t.val + 2 ^ n * b.val := rfl
      rw [heval]
      have hdiv : (t.val + 2 ^ n * b.val) / 2 ^ i = t.val / 2 ^ i + 2 ^ (n - i) * b.val := by
        set tv := t.val
        have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hi)]
        rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
      have heven : 2 ∣ 2 ^ (n - i) := dvd_pow_self 2 (by omega)
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      obtain ⟨k, hk⟩ := heven
      rw [hk, mul_assoc, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod,
        Nat.add_mul_mod_self_left]
    have hbit_n0 : (e (t, 0)).val.testBit n = false := by
      have heval : (e (t, 0)).val = t.val := by change t.val + 2 ^ n * 0 = t.val; ring
      rw [heval]
      exact Nat.testBit_eq_false_of_lt t.isLt
    have hbit_n1 : (e (t, 1)).val.testBit n = true := by
      have heval : (e (t, 1)).val = t.val + 2 ^ n := by change t.val + 2 ^ n * 1 = t.val + 2 ^ n; ring
      rw [heval, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity),
        Nat.div_eq_of_lt t.isLt, zero_add]
      rfl
    have heq0 : eqProd rVal (n + 1) (e (t, 0)).val = eqProd rVal n t.val * (1 - rVal n) := by
      rw [eqProd, hbit_n0, ite_eq_right (by decide)]
      rw [eqProd_congr (fun _ _ => rfl) (fun k hk => hbit_lt 0 k hk)]
    have heq1 : eqProd rVal (n + 1) (e (t, 1)).val = eqProd rVal n t.val * rVal n := by
      rw [eqProd, hbit_n1, ite_eq_left rfl]
      rw [eqProd_congr (fun _ _ => rfl) (fun k hk => hbit_lt 1 k hk)]
    have hp0 : (∏ i ∈ Finset.range (n + 1), if (e (t, 0)).val.testBit i then c i else 1 - c i) =
        (∏ i ∈ Finset.range n, if t.val.testBit i then c i else 1 - c i) * (1 - c n) := by
      rw [Finset.prod_range_succ, hbit_n0, ite_eq_right (by decide)]
      congr 1
    have hp1 : (∏ i ∈ Finset.range (n + 1), if (e (t, 1)).val.testBit i then c i else 1 - c i) =
        (∏ i ∈ Finset.range n, if t.val.testBit i then c i else 1 - c i) * c n := by
      rw [Finset.prod_range_succ, hbit_n1, ite_eq_left rfl]
      congr 1; apply Finset.prod_congr rfl; intro i hi
      rw [hbit_lt 1 i (Finset.mem_range.mp hi)]
    rw [heq0, heq1, hp0, hp1]
    ring

/-- The coordinate index inside a 10-element point corresponding to tail bit `i ∈ 0..5`. -/
def tailCoord (i : ℕ) : ℕ :=
  match i with
  | 0 => 5 | 1 => 4 | 2 => 9 | 3 => 8 | 4 => 7 | _ => 6

theorem row_bits_factor (q : Fin 10 → F) (t : Fin 64) (u v : Fin 4) :
    (∏ i : Fin 10, if (V2.ZK.Concrete.row (16 * t.val + 4 * v.val + u.val)).testBit (9 - i.val)
        then q i else 1 - q i) =
      ((if u.val.testBit 0 then q 3 else 1 - q 3) * (if u.val.testBit 1 then q 2 else 1 - q 2)) *
      ((if v.val.testBit 0 then q 1 else 1 - q 1) * (if v.val.testBit 1 then q 0 else 1 - q 0)) *
      (∏ k ∈ Finset.range 6,
        let c := q ⟨tailCoord k, by unfold tailCoord; split <;> omega⟩
        if t.val.testBit k then c else 1 - c) := by
  have hbits : ∀ t : Fin 64, ∀ u v : Fin 4,
      let R := V2.ZK.Concrete.row (16 * t.val + 4 * v.val + u.val)
      R.testBit 9 = v.val.testBit 1 ∧ R.testBit 8 = v.val.testBit 0 ∧
      R.testBit 7 = u.val.testBit 1 ∧ R.testBit 6 = u.val.testBit 0 ∧
      R.testBit 5 = t.val.testBit 1 ∧ R.testBit 4 = t.val.testBit 0 ∧
      R.testBit 3 = t.val.testBit 5 ∧ R.testBit 2 = t.val.testBit 4 ∧
      R.testBit 1 = t.val.testBit 3 ∧ R.testBit 0 = t.val.testBit 2 := by
    decide
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9⟩ := hbits t u v
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_one]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, tailCoord,
    Fin.val_zero, Fin.val_succ, Nat.reduceSub, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
  change (if v.val.testBit 1 = true then q 0 else 1 - q 0) *
    ((if v.val.testBit 0 = true then q 1 else 1 - q 1) *
    ((if u.val.testBit 1 = true then q 2 else 1 - q 2) *
    ((if u.val.testBit 0 = true then q 3 else 1 - q 3) *
    ((if t.val.testBit 1 = true then q 4 else 1 - q 4) *
    ((if t.val.testBit 0 = true then q 5 else 1 - q 5) *
    ((if t.val.testBit 5 = true then q 6 else 1 - q 6) *
    ((if t.val.testBit 4 = true then q 7 else 1 - q 7) *
    ((if t.val.testBit 3 = true then q 8 else 1 - q 8) *
     (if t.val.testBit 2 = true then q 9 else 1 - q 9))))))))) =
    ((if u.val.testBit 0 = true then q 3 else 1 - q 3) * (if u.val.testBit 1 = true then q 2 else 1 - q 2)) *
    ((if v.val.testBit 0 = true then q 1 else 1 - q 1) * (if v.val.testBit 1 = true then q 0 else 1 - q 0)) *
    ((((((if t.val.testBit 0 = true then q 5 else 1 - q 5) *
          (if t.val.testBit 1 = true then q 4 else 1 - q 4)) *
          (if t.val.testBit 2 = true then q 9 else 1 - q 9)) *
          (if t.val.testBit 3 = true then q 8 else 1 - q 8)) *
          (if t.val.testBit 4 = true then q 7 else 1 - q 7)) *
          (if t.val.testBit 5 = true then q 6 else 1 - q 6))
  ring

/-! ### 2. Refining `at_table_g_loop0` (OOD points) -/

theorem at_table_g_loop0_loop0_refines (wf : alloc.vec.Vec Quintic)
    (digits : Array (Array Quintic 4#usize) 3#usize)
    (rVal : ℕ → F) (t_ood : F) (k : Fin 3) (base : Usize) (hbase : base.val = 20 * k.val)
    (hwf : ∀ d c, d < 5 → c < 4 →
      ∃ q, wf.val[20 * k.val + 4 * d + c]? = some q ∧ CanonF q ∧ absF q = oodDigitFactor t_ood d c)
    (hdig : ∀ d < 3, ∃ arr, digits.val[d]? = some arr ∧
      ∀ c < 4, ∃ q, arr.val[c]? = some q ∧ CanonF q ∧ absF q = digitWeight rVal d c) :
    let dotVal : ℕ → F := fun d => ∑ c : Fin 4, digitWeight rVal d c.val * oodDigitFactor t_ood (d + 2) c.val
    ∀ (rem : ℕ) (d : Usize) (prod_f : Quintic),
      d.val + rem = 3 → CanonF prod_f →
      (d.val > 0 → absF prod_f = ∏ j ∈ Finset.range d.val, dotVal j) →
      ∃ out, f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0 wf digits base prod_f d = Result.ok out ∧
        CanonF out ∧ absF out = dotVal 0 * dotVal 1 * dotVal 2 := by
  intro dotVal rem
  induction rem with
  | zero =>
    intro d prod_f hsum cprod vprod
    have hd3 : d = 3#usize := UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨prod_f, ?_, cprod, ?_⟩
    · unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0
      rw [loop]
      simp [f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body, hd3]
    · rw [vprod (by omega), show d.val = 3 by omega]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  | succ rem ih =>
    intro d prod_f hsum cprod vprod
    have hdlt : d.val < 3 := by omega
    have hS : 60 < UScalar.size .Usize := UScalar.hSize 60#usize
    let off := Usize.wrapping_add base (Usize.wrapping_mul 4#usize (Usize.wrapping_add d 2#usize))
    have hoff_val : off.val = 20 * k.val + 4 * (d.val + 2) := by
      simp only [off, Usize.wrapping_add_val_eq, Usize.wrapping_mul_val_eq, hbase, UScalar.ofNatCore_val_eq]
      rw [Nat.mod_eq_of_lt (by omega : d.val + 2 < UScalar.size .Usize),
          Nat.mod_eq_of_lt (by omega : 4 * (d.val + 2) < UScalar.size .Usize),
          Nat.mod_eq_of_lt (by omega)]
    have ho1 : (Usize.wrapping_add off 1#usize).val = off.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have ho2 : (Usize.wrapping_add off 2#usize).val = off.val + 2 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have ho3 : (Usize.wrapping_add off 3#usize).val = off.val + 3 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hd1 : (Usize.wrapping_add d 1#usize).val = d.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨arr, harr, hdig_c⟩ := hdig d.val hdlt
    obtain ⟨a0, ha0, ca0, va0⟩ := hdig_c 0 (by decide)
    obtain ⟨a1, ha1, ca1, va1⟩ := hdig_c 1 (by decide)
    obtain ⟨a2, ha2, ca2, va2⟩ := hdig_c 2 (by decide)
    obtain ⟨a3, ha3, ca3, va3⟩ := hdig_c 3 (by decide)
    obtain ⟨w1, hw1, cw1, vw1⟩ := hwf (d.val + 2) 1 (by omega) (by decide)
    obtain ⟨w2, hw2, cw2, vw2⟩ := hwf (d.val + 2) 2 (by omega) (by decide)
    obtain ⟨w3, hw3, cw3, vw3⟩ := hwf (d.val + 2) 3 (by omega) (by decide)
    obtain ⟨dd0, edd0, hdd0⟩ := dense_init
    obtain ⟨dd1, edd1, hdd1⟩ := dense_step hdd0 (by unfold Refine.cap; norm_num) ca1 cw1
    obtain ⟨dd2, edd2, hdd2⟩ := dense_step hdd1 (by unfold Refine.cap; norm_num) ca2 cw2
    obtain ⟨dd3, edd3, hdd3⟩ := dense_step hdd2 (by unfold Refine.cap; norm_num) ca3 cw3
    obtain ⟨q7, eq7, cq7, vq7⟩ := dense_done hdd3
    obtain ⟨dot_q, edot, cdot, vdot⟩ := f_add a0 q7 ca0 cq7
    have vdot_eq : absF dot_q = dotVal d.val := by
      rw [vdot, va0, vq7, va1, va2, va3, vw1, vw2, vw3]
      have hw0 : oodDigitFactor t_ood (d.val + 2) 0 = 1 := by simp [oodDigitFactor]
      dsimp only [dotVal]
      rw [Fin.sum_univ_four]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, hw0]
      ring
    by_cases hd0 : d = 0#usize
    · have hd0v : d.val = 0 := by rw [hd0]; rfl
      obtain ⟨out, eout, cout, vout⟩ := ih (Usize.wrapping_add d 1#usize) dot_q (by omega) cdot
        (fun _ => by rw [hd1, hd0v, vdot_eq, hd0v]; simp)
      refine ⟨out, ?_, cout, vout⟩
      have hbody : f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body wf digits base prod_f d =
          Result.ok (ControlFlow.cont (dot_q, Usize.wrapping_add d 1#usize)) := by
        dsimp only [off] at hoff_val ho1 ho2 ho3
        simp only [f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body,
          show d < 3#usize from hdlt, ↓reduceIte, bind_lift, edd0,
          array_index_of_getElem? digits d harr,
          array_index_of_getElem? arr 1#usize ha1, array_index_of_getElem? arr 2#usize ha2,
          array_index_of_getElem? arr 3#usize ha3, array_index_of_getElem? arr 0#usize ha0,
          vec_index_ok wf (Usize.wrapping_add (base.wrapping_add (Usize.wrapping_mul 4#usize (d.wrapping_add 2#usize))) 1#usize) (by rw [ho1, hoff_val]; exact hw1),
          vec_index_ok wf (Usize.wrapping_add (base.wrapping_add (Usize.wrapping_mul 4#usize (d.wrapping_add 2#usize))) 2#usize) (by rw [ho2, hoff_val]; exact hw2),
          vec_index_ok wf (Usize.wrapping_add (base.wrapping_add (Usize.wrapping_mul 4#usize (d.wrapping_add 2#usize))) 3#usize) (by rw [ho3, hoff_val]; exact hw3),
          edd1, edd2, edd3, eq7, edot, ite_eq_left hd0, bind_ok]
      unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0
      rw [loop]; simp only [hbody, bind_ok]; exact eout
    · have hdpos : 0 < d.val := by
        have : d.val ≠ 0 := fun h => hd0 (UScalar.eq_of_val_eq h); omega
      obtain ⟨prod1, eprod1, cprod1, vprod1⟩ := f_mul prod_f dot_q cprod cdot
      obtain ⟨out, eout, cout, vout⟩ := ih (Usize.wrapping_add d 1#usize) prod1 (by omega) cprod1
        (fun _ => by rw [hd1, Finset.prod_range_succ, vprod1, vprod hdpos, vdot_eq])
      refine ⟨out, ?_, cout, vout⟩
      have hbody : f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body wf digits base prod_f d =
          Result.ok (ControlFlow.cont (prod1, Usize.wrapping_add d 1#usize)) := by
        dsimp only [off] at hoff_val ho1 ho2 ho3
        simp only [f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body,
          show d < 3#usize from hdlt, ↓reduceIte, bind_lift, edd0,
          array_index_of_getElem? digits d harr,
          array_index_of_getElem? arr 1#usize ha1, array_index_of_getElem? arr 2#usize ha2,
          array_index_of_getElem? arr 3#usize ha3, array_index_of_getElem? arr 0#usize ha0,
          vec_index_ok wf (Usize.wrapping_add (base.wrapping_add (Usize.wrapping_mul 4#usize (d.wrapping_add 2#usize))) 1#usize) (by rw [ho1, hoff_val]; exact hw1),
          vec_index_ok wf (Usize.wrapping_add (base.wrapping_add (Usize.wrapping_mul 4#usize (d.wrapping_add 2#usize))) 2#usize) (by rw [ho2, hoff_val]; exact hw2),
          vec_index_ok wf (Usize.wrapping_add (base.wrapping_add (Usize.wrapping_mul 4#usize (d.wrapping_add 2#usize))) 3#usize) (by rw [ho3, hoff_val]; exact hw3),
          edd1, edd2, edd3, eq7, edot, ite_eq_right hd0, eprod1, bind_ok]
      unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0
      rw [loop]; simp only [hbody, bind_ok]; exact eout

theorem at_table_g_loop0_loop1_refines (u1 u2 u3 : Quintic) (sv : Array Quintic 4#usize)
    (cu1 : CanonF u1) (cu2 : CanonF u2) (cu3 : CanonF u3)
    (hsv : ∀ v < 4, ∃ q, sv.val[v]? = some q ∧ CanonF q) :
    let uval : Fin 4 → F := fun u => match u.val with | 0 => 1 | 1 => absF u1 | 2 => absF u2 | _ => absF u3
    let svval : Fin 4 → F := fun v => absF (sv.val[v.val]?.getD Quintic.ZERO)
    ∀ (baseV : Fin 4 → Fin 4 → F) (rem : ℕ) (v : Usize) (mat : Mat4),
      v.val + rem = 4 →
      (∀ u w : Fin 4, ∃ q, Mat4Get mat u.val w.val q ∧ CanonF q ∧
        absF q = baseV u w + if w.val < v.val then uval u * svval w else 0) →
      ∃ out, f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1 mat u1 u2 u3 sv v = Result.ok out ∧
        ∀ u w : Fin 4, ∃ q, Mat4Get out u.val w.val q ∧ CanonF q ∧
          absF q = baseV u w + uval u * svval w := by
  intro uval svval baseV rem
  induction rem with
  | zero =>
    intro v mat hsum hinv
    have hv4 : v = 4#usize := UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨mat, ?_, fun u w => ?_⟩
    · unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1
      rw [loop]; simp [f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1.body, hv4]
    · obtain ⟨q, hq, cq, vq⟩ := hinv u w
      have hv4v : v.val = 4 := by omega
      exact ⟨q, hq, cq, by rw [vq, hv4v, ite_eq_left w.isLt]⟩
  | succ rem ih =>
    intro v mat hsum hinv
    have hvlt : v.val < 4 := by omega
    have hS : 4 < UScalar.size .Usize := UScalar.hSize 4#usize
    let vf : Fin 4 := ⟨v.val, hvlt⟩
    obtain ⟨tv, htv, ctv⟩ := hsv v.val hvlt
    have vtv : absF tv = svval vf := by dsimp only [svval, vf]; rw [htv]; rfl
    obtain ⟨t1, et1, ct1, vt1⟩ := f_mul u1 tv cu1 ctv
    obtain ⟨t2, et2, ct2, vt2⟩ := f_mul u2 tv cu2 ctv
    obtain ⟨t3, et3, ct3, vt3⟩ := f_mul u3 tv cu3 ctv
    obtain ⟨o0, ho0, co0, vo0⟩ := hinv 0 vf
    obtain ⟨o1, ho1, co1, vo1⟩ := hinv 1 vf
    obtain ⟨o2, ho2, co2, vo2⟩ := hinv 2 vf
    obtain ⟨o3, ho3, co3, vo3⟩ := hinv 3 vf
    obtain ⟨r0a, r0b, bk0, rw0, n0, hr0, hv0, ea0, hm0, hu0, cn0, vn0, hm0_0, hm0_p⟩ :=
      mat4_add_ok mat 0#usize v tv (by decide) hvlt ho0 co0 ctv
    let m1 := bk0 rw0
    obtain ⟨r1a, r1b, bk1, rw1, n1, hr1, hv1, ea1, hm1, hu1, cn1, vn1, hm1_1, hm1_p⟩ :=
      mat4_add_ok m1 1#usize v t1 (by decide) hvlt ((hm0_p 1 v.val o1 (Or.inl (by decide))).mpr ho1) co1 ct1
    let m2 := bk1 rw1
    obtain ⟨r2a, r2b, bk2, rw2, n2, hr2, hv2, ea2, hm2, hu2, cn2, vn2, hm2_2, hm2_p⟩ :=
      mat4_add_ok m2 2#usize v t2 (by decide) hvlt
        ((hm1_p 2 v.val o2 (Or.inl (by decide))).mpr ((hm0_p 2 v.val o2 (Or.inl (by decide))).mpr ho2)) co2 ct2
    let m3 := bk2 rw2
    obtain ⟨r3a, r3b, bk3, rw3, n3, hr3, hv3, ea3, hm3, hu3, cn3, vn3, hm3_3, hm3_p⟩ :=
      mat4_add_ok m3 3#usize v t3 (by decide) hvlt
        ((hm2_p 3 v.val o3 (Or.inl (by decide))).mpr ((hm1_p 3 v.val o3 (Or.inl (by decide))).mpr
          ((hm0_p 3 v.val o3 (Or.inl (by decide))).mpr ho3))) co3 ct3
    let m4 := bk3 rw3
    have hv1_val : (Usize.wrapping_add v 1#usize).val = v.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hinv' : ∀ u w : Fin 4, ∃ q, Mat4Get m4 u.val w.val q ∧ CanonF q ∧
        absF q = baseV u w + if w.val < (Usize.wrapping_add v 1#usize).val then uval u * svval w else 0 := by
      intro u w
      by_cases hwv : w.val = v.val
      · have hwf : w = vf := Fin.ext hwv
        rw [hwf, hv1_val, ite_eq_left (by simp [vf])]
        fin_cases u
        · refine ⟨n0, (hm3_p 0 v.val n0 (Or.inl (by decide))).mpr ((hm2_p 0 v.val n0 (Or.inl (by decide))).mpr
            ((hm1_p 0 v.val n0 (Or.inl (by decide))).mpr hm0_0)), cn0, ?_⟩
          rw [vn0, vo0, ite_eq_right (by simp [vf]), add_zero, vtv]; simp [uval]
        · refine ⟨n1, (hm3_p 1 v.val n1 (Or.inl (by decide))).mpr ((hm2_p 1 v.val n1 (Or.inl (by decide))).mpr
            hm1_1), cn1, ?_⟩
          rw [vn1, vo1, ite_eq_right (by simp [vf]), add_zero, vt1, vtv]; rfl
        · refine ⟨n2, (hm3_p 2 v.val n2 (Or.inl (by decide))).mpr hm2_2, cn2, ?_⟩
          rw [vn2, vo2, ite_eq_right (by simp [vf]), add_zero, vt2, vtv]; rfl
        · refine ⟨n3, hm3_3, cn3, ?_⟩
          rw [vn3, vo3, ite_eq_right (by simp [vf]), add_zero, vt3, vtv]; rfl
      · obtain ⟨q, hq, cq, vq⟩ := hinv u w
        refine ⟨q, (hm3_p u.val w.val q (Or.inr hwv)).mpr ((hm2_p u.val w.val q (Or.inr hwv)).mpr
          ((hm1_p u.val w.val q (Or.inr hwv)).mpr ((hm0_p u.val w.val q (Or.inr hwv)).mpr hq))), cq, ?_⟩
        rw [vq, hv1_val]
        have hiff : (w.val < v.val + 1) ↔ (w.val < v.val) := by omega
        simp only [hiff]
    obtain ⟨out, eout, hout⟩ := ih (Usize.wrapping_add v 1#usize) m4 (by omega) hinv'
    refine ⟨out, ?_, hout⟩
    have hbody : f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1.body u1 u2 u3 sv mat v =
        Result.ok (ControlFlow.cont (m4, Usize.wrapping_add v 1#usize)) := by
      simp only [f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1.body,
        show v < 4#usize from hvlt, ↓reduceIte, array_index_of_getElem? sv v htv, bind_ok]
      dsimp only [m1, m2, m3, m4] at *
      simp only [hr0, hv0, ea0, hm0, hu0, hr1, hv1, et1, ea1, hm1, hu1,
        hr2, hv2, et2, ea2, hm2, hu2, hr3, hv3, et3, ea3, hm3, hu3,
        uncurry_pair, bind_lift, bind_ok]
    unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1
    rw [loop]; simp only [hbody, bind_ok]; exact eout

theorem at_table_g_loop0_refines (wf : alloc.vec.Vec Quintic)
    (digits : Array (Array Quintic 4#usize) 3#usize)
    (kpow : Array Quintic 8#usize) (rVal : ℕ → F) (ts : Fin 3 → F) (kap : F)
    (hwf : ∀ k : Fin 3, ∀ d c, d < 5 → c < 4 →
      ∃ q, wf.val[20 * k.val + 4 * d + c]? = some q ∧ CanonF q ∧ absF q = oodDigitFactor (ts k) d c)
    (hdig : ∀ d < 3, ∃ arr, digits.val[d]? = some arr ∧
      ∀ c < 4, ∃ q, arr.val[c]? = some q ∧ CanonF q ∧ absF q = digitWeight rVal d c)
    (hkp : ∀ j < 8, ∃ q, kpow.val[j]? = some q ∧ CanonF q ∧ absF q = kap ^ j) :
    ∀ (baseV : Fin 4 → Fin 4 → F) (rem : ℕ) (k : Usize) (mat : Mat4),
      k.val + rem = 3 →
      (∀ u v : Fin 4, ∃ q, Mat4Get mat u.val v.val q ∧ CanonF q ∧
        absF q = baseV u v + ∑ j ∈ Finset.range k.val,
          if hj : j < 3 then
            kap ^ (5 + j) * ∑ t : Fin 64, eqProd rVal 6 t.val * circleOodWeight (ts ⟨j, hj⟩) (16 * t.val + 4 * v.val + u.val)
          else 0) →
      ∃ out, f5w24_weights.PointWeightsF5W24.at_table_g_loop0 wf digits kpow mat k = Result.ok out ∧
        ∀ u v : Fin 4, ∃ q, Mat4Get out u.val v.val q ∧ CanonF q ∧
          absF q = baseV u v + ∑ j : Fin 3,
            kap ^ (5 + j.val) * ∑ t : Fin 64, eqProd rVal 6 t.val * circleOodWeight (ts j) (16 * t.val + 4 * v.val + u.val) := by
  intro baseV rem
  induction rem with
  | zero =>
    intro k mat hsum hinv
    have hk3 : k = 3#usize := UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨mat, ?_, fun u v => ?_⟩
    · unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop0
      rw [loop]; simp [f5w24_weights.PointWeightsF5W24.at_table_g_loop0.body, hk3]
    · obtain ⟨q, hq, cq, vq⟩ := hinv u v
      refine ⟨q, hq, cq, ?_⟩
      rw [vq, hk3]; simp only [UScalar.ofNatCore_val_eq, ← Fin.sum_univ_eq_sum_range, Fin.is_lt, ↓reduceDIte]
  | succ rem ih =>
    intro k mat hsum hinv
    have hklt : k.val < 3 := by omega
    have hS : 60 < UScalar.size .Usize := UScalar.hSize 60#usize
    let kf : Fin 3 := ⟨k.val, hklt⟩
    let base := Usize.wrapping_mul 20#usize k
    have hbase : base.val = 20 * k.val := by
      dsimp only [base]
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hk5_val : (Usize.wrapping_add 5#usize k).val = 5 + k.val := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hb1 : (Usize.wrapping_add base 1#usize).val = base.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hb2 : (Usize.wrapping_add base 2#usize).val = base.val + 2 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hb3 : (Usize.wrapping_add base 3#usize).val = base.val + 3 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hb5 : (Usize.wrapping_add base 5#usize).val = base.val + 5 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hb6 : (Usize.wrapping_add base 6#usize).val = base.val + 6 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hb7 : (Usize.wrapping_add base 7#usize).val = base.val + 7 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hk1_val : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨prod_f, eprod, cprod, vprod⟩ :=
      at_table_g_loop0_loop0_refines wf digits rVal (ts kf) kf base hbase (hwf kf) hdig
        3 0#usize Quintic.ONE rfl canon_quintic_one (fun h => absurd h (by decide))
    obtain ⟨qk, hqk, cqk, vqk⟩ := hkp (5 + k.val) (by omega)
    obtain ⟨sc, esc, csc, vsc⟩ := f_mul prod_f qk cprod cqk
    obtain ⟨u1, hu1, cu1, vu1⟩ := hwf kf 0 1 (by decide) (by decide)
    obtain ⟨u2, hu2, cu2, vu2⟩ := hwf kf 0 2 (by decide) (by decide)
    obtain ⟨u3, hu3, cu3, vu3⟩ := hwf kf 0 3 (by decide) (by decide)
    obtain ⟨v1, hv1, cv1, vv1⟩ := hwf kf 1 1 (by decide) (by decide)
    obtain ⟨v2, hv2, cv2, vv2⟩ := hwf kf 1 2 (by decide) (by decide)
    obtain ⟨v3, hv3, cv3, vv3⟩ := hwf kf 1 3 (by decide) (by decide)
    obtain ⟨sv1, esv1, csv1, vsv1⟩ := f_mul sc v1 csc cv1
    obtain ⟨sv2, esv2, csv2, vsv2⟩ := f_mul sc v2 csc cv2
    obtain ⟨sv3, esv3, csv3, vsv3⟩ := f_mul sc v3 csc cv3
    let sv : Array Quintic 4#usize := Array.make 4#usize [sc, sv1, sv2, sv3]
    have hsv_c : ∀ v < 4, ∃ q, sv.val[v]? = some q ∧ CanonF q := by
      intro v hv; interval_cases v
      · exact ⟨sc, rfl, csc⟩
      · exact ⟨sv1, rfl, csv1⟩
      · exact ⟨sv2, rfl, csv2⟩
      · exact ⟨sv3, rfl, csv3⟩
    let curV : Fin 4 → Fin 4 → F := fun u v =>
      baseV u v + ∑ j ∈ Finset.range k.val,
        if hj : j < 3 then
          kap ^ (5 + j) * ∑ t : Fin 64, eqProd rVal 6 t.val * circleOodWeight (ts ⟨j, hj⟩) (16 * t.val + 4 * v.val + u.val)
        else 0
    obtain ⟨m1, em1, hm1⟩ := at_table_g_loop0_loop1_refines u1 u2 u3 sv cu1 cu2 cu3 hsv_c
      curV 4 0#usize mat rfl (fun u v => by
        obtain ⟨q, hq, cq, vq⟩ := hinv u v
        exact ⟨q, hq, cq, by simp [curV, vq]⟩)
    -- Show the added term `uval u * svval v` equals the `k`-th OOD sum over `t : Fin 64`.
    have hprod_sum : absF prod_f = ∑ t : Fin 64, eqProd rVal 6 t.val *
        oodDigitFactor (ts kf) 2 (t.val % 4) * oodDigitFactor (ts kf) 3 ((t.val / 4) % 4) *
        oodDigitFactor (ts kf) 4 (t.val / 16) := by
      have hmul3 : ∀ (A B C : Fin 4 → F),
          (∑ a : Fin 4, A a) * (∑ b : Fin 4, B b) * (∑ c : Fin 4, C c) =
            ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, A a * B b * C c := fun A B C => by
        have h1 : (∑ a : Fin 4, A a) * (∑ b : Fin 4, B b) = ∑ a : Fin 4, ∑ b : Fin 4, A a * B b := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
        rw [h1, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]
      rw [vprod]; dsimp only
      simp only [Nat.reduceAdd]
      rw [hmul3, sum_fin64_digits (fun d0 d1 d2 =>
        digitWeight rVal 0 d0 * oodDigitFactor (ts kf) 2 d0 *
        (digitWeight rVal 1 d1 * oodDigitFactor (ts kf) 3 d1) *
        (digitWeight rVal 2 d2 * oodDigitFactor (ts kf) 4 d2))]
      apply Finset.sum_congr rfl; intro t _
      rw [eqProd_digits_prod rVal t]; ring
    have hinv' : ∀ u v : Fin 4, ∃ q, Mat4Get m1 u.val v.val q ∧ CanonF q ∧
        absF q = baseV u v + ∑ j ∈ Finset.range (Usize.wrapping_add k 1#usize).val,
          if hj : j < 3 then
            kap ^ (5 + j) * ∑ t : Fin 64, eqProd rVal 6 t.val * circleOodWeight (ts ⟨j, hj⟩) (16 * t.val + 4 * v.val + u.val)
          else 0 := by
      intro u v
      obtain ⟨q, hq, cq, vq⟩ := hm1 u v
      refine ⟨q, hq, cq, ?_⟩
      rw [vq, hk1_val, Finset.sum_range_succ, dite_eq_left hklt, ← add_assoc]
      dsimp only [curV]; congr 1
      have hu_eq : (match u.val with | 0 => (1 : F) | 1 => absF u1 | 2 => absF u2 | _ => absF u3) =
          oodDigitFactor (ts kf) 0 u.val := by
        fin_cases u
        · simp [oodDigitFactor]
        · exact vu1
        · exact vu2
        · exact vu3
      have hv_eq : absF (sv.val[v.val]?.getD Quintic.ZERO) = absF sc * oodDigitFactor (ts kf) 1 v.val := by
        fin_cases v
        · simp [sv, oodDigitFactor]
        · simp [sv, vsv1, vv1]
        · simp [sv, vsv2, vv2]
        · simp [sv, vsv3, vv3]
      rw [hu_eq, hv_eq, vsc, vqk, hprod_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro t _
      have ht_split : 16 * t.val + 4 * v.val + u.val =
          u.val + 4 * v.val + 16 * (t.val % 4) + 64 * ((t.val / 4) % 4) + 256 * (t.val / 16) := by
        have := t.isLt; omega
      rw [ht_split, circleOodWeight_factor (ts kf) u.val v.val (t.val % 4) ((t.val / 4) % 4) (t.val / 16)
        u.isLt v.isLt (by omega) (by omega) (by omega)]
      ring
    obtain ⟨out, eout, hout⟩ := ih (Usize.wrapping_add k 1#usize) m1 (by omega) hinv'
    refine ⟨out, ?_, hout⟩
    have hbody : f5w24_weights.PointWeightsF5W24.at_table_g_loop0.body wf digits kpow mat k =
        Result.ok (ControlFlow.cont (m1, Usize.wrapping_add k 1#usize)) := by
      simp only [f5w24_weights.PointWeightsF5W24.at_table_g_loop0.body,
        show k < 3#usize from hklt, ↓reduceIte, bind_lift]
      dsimp only [base, sv, kf] at eprod esc esv1 esv2 esv3 em1 hb1 hb2 hb3 hb5 hb6 hb7 hbase hu1 hu2 hu3 hv1 hv2 hv3 ⊢
      simp only [eprod, array_index_of_getElem? kpow (Usize.wrapping_add 5#usize k) (by rw [hk5_val]; exact hqk),
        esc,
        vec_index_ok wf (Usize.wrapping_add (Usize.wrapping_mul 20#usize k) 1#usize) (by rw [hb1, hbase]; exact hu1),
        vec_index_ok wf (Usize.wrapping_add (Usize.wrapping_mul 20#usize k) 2#usize) (by rw [hb2, hbase]; exact hu2),
        vec_index_ok wf (Usize.wrapping_add (Usize.wrapping_mul 20#usize k) 3#usize) (by rw [hb3, hbase]; exact hu3),
        vec_index_ok wf (Usize.wrapping_add (Usize.wrapping_mul 20#usize k) 5#usize) (by rw [hb5, hbase]; exact hv1),
        vec_index_ok wf (Usize.wrapping_add (Usize.wrapping_mul 20#usize k) 6#usize) (by rw [hb6, hbase]; exact hv2),
        vec_index_ok wf (Usize.wrapping_add (Usize.wrapping_mul 20#usize k) 7#usize) (by rw [hb7, hbase]; exact hv3),
        esv1, esv2, esv3, em1, bind_ok]
    unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop0
    rw [loop]; simp only [hbody, bind_ok]; exact eout

/-! ### 3. `DenseDotGF` and `at_table_g_loop1` refinement -/

def DenseGFVal (s : DenseDotGF) (n : ℕ) (v : G) : Prop :=
  ∃ vlo vhi, DenseVal s.lo n vlo ∧ DenseVal s.hi n vhi ∧
    v = algebraMap F G vlo + AdjoinRoot.root (quadratic F) * algebraMap F G vhi

theorem denseGF_init : ∃ s, DenseDotGF.new = Result.ok s ∧ DenseGFVal s 0 0 := by
  obtain ⟨d, ed, hd⟩ := dense_init
  exact ⟨⟨d, d⟩, by simp [DenseDotGF.new, ed, bind_ok], ⟨0, 0, hd, hd, by simp⟩⟩

theorem denseGF_step (s : DenseDotGF) (g : Decic) (f : Quintic) (n : ℕ) (v : G)
    (hn : (n + 1) * Refine.cap < 18446744073709551616)
    (hs : DenseGFVal s n v) (cg : CanonG g) (cf : CanonF f) :
    ∃ t, DenseDotGF.push s g f = Result.ok t ∧
      DenseGFVal t (n + 1) (v + absG g * algebraMap F G (absF f)) := by
  obtain ⟨vlo, vhi, hlo, hhi, hv⟩ := hs
  obtain ⟨dlo, edlo, hdlo⟩ := dense_step hlo hn cg.1 cf
  obtain ⟨dhi, edhi, hdhi⟩ := dense_step hhi hn cg.2 cf
  refine ⟨⟨dlo, dhi⟩, by simp [DenseDotGF.push, edlo, edhi, bind_ok],
    ⟨vlo + absF g.lo * absF f, vhi + absF g.hi * absF f, hdlo, hdhi, ?_⟩⟩
  rw [hv, absG]; simp only [map_add, map_mul]; ring

theorem denseGF_done (s : DenseDotGF) (n : ℕ) (v : G) (hs : DenseGFVal s n v) :
    ∃ d, DenseDotGF.finish s = Result.ok d ∧ CanonG d ∧ absG d = v := by
  obtain ⟨vlo, vhi, hlo, hhi, hv⟩ := hs
  obtain ⟨qlo, eqlo, cqlo, vqlo⟩ := dense_done hlo
  obtain ⟨qhi, eqhi, cqhi, vqhi⟩ := dense_done hhi
  exact ⟨⟨qlo, qhi⟩, by simp [DenseDotGF.finish, eqlo, eqhi, bind_ok], ⟨cqlo, cqhi⟩,
    by rw [absG, vqlo, vqhi, hv]⟩

theorem at_table_g_loop1_refines (mat : Mat4) (a1 a2 a3 : Decic)
    (matV : Fin 4 → Fin 4 → F)
    (hmat : ∀ u v : Fin 4, ∃ q, Mat4Get mat u.val v.val q ∧ CanonF q ∧ absF q = matV u v)
    (ca1 : CanonG a1) (ca2 : CanonG a2) (ca3 : CanonG a3) :
    ∀ (rem : ℕ) (v : Usize) (r_row : Array Decic 4#usize),
      v.val + rem = 4 →
      (∀ w : Fin 4, w.val < v.val → ∃ d, r_row.val[w.val]? = some d ∧ CanonG d ∧
        absG d = algebraMap F G (matV 0 w) + absG a1 * algebraMap F G (matV 1 w) +
          absG a2 * algebraMap F G (matV 2 w) + absG a3 * algebraMap F G (matV 3 w)) →
      ∃ out, f5w24_weights.PointWeightsF5W24.at_table_g_loop1 mat a1 a2 a3 r_row v = Result.ok out ∧
        ∀ w : Fin 4, ∃ d, out.val[w.val]? = some d ∧ CanonG d ∧
          absG d = algebraMap F G (matV 0 w) + absG a1 * algebraMap F G (matV 1 w) +
            absG a2 * algebraMap F G (matV 2 w) + absG a3 * algebraMap F G (matV 3 w) := by
  intro rem
  induction rem with
  | zero =>
    intro v r_row hsum hpre
    have hv4 : v = 4#usize := UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨r_row, ?_, fun w => hpre w (by rw [hv4]; exact w.isLt)⟩
    unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop1
    rw [loop]; simp [f5w24_weights.PointWeightsF5W24.at_table_g_loop1.body, hv4]
  | succ rem ih =>
    intro v r_row hsum hpre
    have hvlt : v.val < 4 := by omega
    have hS : 4 < UScalar.size .Usize := UScalar.hSize 4#usize
    let vf : Fin 4 := ⟨v.val, hvlt⟩
    obtain ⟨q0, ⟨rw0, hrw0, hq0⟩, cq0, vq0⟩ := hmat 0 vf
    obtain ⟨q1, ⟨rw1, hrw1, hq1⟩, cq1, vq1⟩ := hmat 1 vf
    obtain ⟨q2, ⟨rw2, hrw2, hq2⟩, cq2, vq2⟩ := hmat 2 vf
    obtain ⟨q3, ⟨rw3, hrw3, hq3⟩, cq3, vq3⟩ := hmat 3 vf
    obtain ⟨dg0, edg0, hdg0⟩ := denseGF_init
    obtain ⟨dg1, edg1, hdg1⟩ := denseGF_step dg0 a1 q1 0 0 (by unfold Refine.cap; norm_num) hdg0 ca1 cq1
    obtain ⟨dg2, edg2, hdg2⟩ := denseGF_step dg1 a2 q2 1 _ (by unfold Refine.cap; norm_num) hdg1 ca2 cq2
    obtain ⟨dg3, edg3, hdg3⟩ := denseGF_step dg2 a3 q3 2 _ (by unfold Refine.cap; norm_num) hdg2 ca3 cq3
    obtain ⟨dfin, edfin, cdfin, vdfin⟩ := denseGF_done dg3 3 _ hdg3
    obtain ⟨d1, ed1, cd1, vd1⟩ := add_f dfin q0 cdfin cq0
    obtain ⟨r_row', er_row', hr'_v, hr'_ne⟩ := array_update_ok r_row v d1 hvlt
    have hv1_val : (Usize.wrapping_add v 1#usize).val = v.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hpre' : ∀ w : Fin 4, w.val < (Usize.wrapping_add v 1#usize).val →
        ∃ d, r_row'.val[w.val]? = some d ∧ CanonG d ∧
          absG d = algebraMap F G (matV 0 w) + absG a1 * algebraMap F G (matV 1 w) +
            absG a2 * algebraMap F G (matV 2 w) + absG a3 * algebraMap F G (matV 3 w) := by
      intro w hw
      by_cases hwv : w.val = v.val
      · have hwf : w = vf := Fin.ext hwv
        rw [hwf]
        refine ⟨d1, hr'_v, cd1, ?_⟩
        rw [vd1, vdfin, vq0, vq1, vq2, vq3]; ring
      · rw [hr'_ne w.val hwv]
        exact hpre w (by omega)
    obtain ⟨out, eout, hout⟩ := ih (Usize.wrapping_add v 1#usize) r_row' (by omega) hpre'
    refine ⟨out, ?_, hout⟩
    have hbody : f5w24_weights.PointWeightsF5W24.at_table_g_loop1.body mat a1 a2 a3 r_row v =
        Result.ok (ControlFlow.cont (r_row', Usize.wrapping_add v 1#usize)) := by
      simp only [f5w24_weights.PointWeightsF5W24.at_table_g_loop1.body,
        show v < 4#usize from hvlt, ↓reduceIte, edg0,
        array_index_of_getElem? mat 0#usize hrw0, array_index_of_getElem? mat 1#usize hrw1,
        array_index_of_getElem? mat 2#usize hrw2, array_index_of_getElem? mat 3#usize hrw3,
        array_index_of_getElem? rw0 v hq0, array_index_of_getElem? rw1 v hq1,
        array_index_of_getElem? rw2 v hq2, array_index_of_getElem? rw3 v hq3,
        edg1, edg2, edg3, edfin, ed1, er_row', bind_lift, bind_ok]
    unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop1
    rw [loop]; simp only [hbody, bind_ok]; exact eout

/-! ### 4. Refining `at_table_g.closure` and `at_table_g_loop2` (the 3 semantic points) -/

theorem at_table_g_closure_refines (q : Samples10) (qv : Fin 10 → F)
    (hq : ∀ i : Fin 10, ∃ x, q.val[i.val]? = some x ∧ CanonF x ∧ absF x = qv i)
    (d : Usize) (hd : d = 0#usize ∨ d = 1#usize) (p : Array Decic 4#usize) (a : G)
    (hp : ∀ j < 4, ∃ g, p.val[j]? = some g ∧ CanonG g ∧ absG g = a ^ j) :
    let ix : Fin 10 := if d = 0#usize then 3 else 1
    let iy : Fin 10 := if d = 0#usize then 2 else 0
    ∃ out, f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call
        () (q, d, p) = Result.ok out ∧ CanonG out ∧
      absG out = ∑ c : Fin 4, a ^ ((4 - c.val) % 4) *
        algebraMap F G ((if c.val.testBit 0 then qv ix else 1 - qv ix) *
                        (if c.val.testBit 1 then qv iy else 1 - qv iy)) := by
  intro ix iy
  obtain ⟨p1, hp1, cp1, vp1⟩ := hp 1 (by decide)
  obtain ⟨p2, hp2, cp2, vp2⟩ := hp 2 (by decide)
  obtain ⟨p3, hp3, cp3, vp3⟩ := hp 3 (by decide)
  obtain ⟨qx, hqx, cqx, vqx⟩ := hq ix
  obtain ⟨qy, hqy, cqy, vqy⟩ := hq iy
  obtain ⟨d2, ed2, cd2, vd2⟩ := sub_f p3 Quintic.ONE cp3 canon_quintic_one
  obtain ⟨lo, elo, clo, vlo⟩ := g_scale_add d2 Decic.ONE qx cd2 canon_decic_one cqx
  obtain ⟨d5, ed5, cd5, vd5⟩ := g_sub p1 p2 cp1 cp2
  obtain ⟨hi, ehi, chi, vhi⟩ := g_scale_add d5 p2 qx cd5 cp2 cqx
  obtain ⟨d6, ed6, cd6, vd6⟩ := g_sub hi lo chi clo
  obtain ⟨out, eout, cout, vout⟩ := g_scale_add d6 lo qy cd6 clo cqy
  have htau : ∃ ti, Array.index_usize transport.TAU d = Result.ok ti ∧
      Usize.wrapping_sub 9#usize (Usize.wrapping_mul 2#usize ti) = (if d = 0#usize then 3#usize else 1#usize) ∧
      Usize.wrapping_sub 8#usize (Usize.wrapping_mul 2#usize ti) = (if d = 0#usize then 2#usize else 0#usize) := by
    have hS : 10 < UScalar.size .Usize := UScalar.hSize 10#usize
    rcases hd with rfl | rfl
    · refine ⟨3#usize, by simp [Array.index_usize, transport.TAU], ?_, ?_⟩
      · simp only [↓reduceIte]
        apply UScalar.eq_of_val_eq
        rw [Usize.wrapping_sub_val_eq, Usize.wrapping_mul_val_eq]
        simp only [UScalar.ofNatCore_val_eq]
        rw [Nat.mod_eq_of_lt (by omega : 2 * 3 < UScalar.size .Usize),
            show 9 + (UScalar.size .Usize - 6) = 3 + UScalar.size .Usize by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [↓reduceIte]
        apply UScalar.eq_of_val_eq
        rw [Usize.wrapping_sub_val_eq, Usize.wrapping_mul_val_eq]
        simp only [UScalar.ofNatCore_val_eq]
        rw [Nat.mod_eq_of_lt (by omega : 2 * 3 < UScalar.size .Usize),
            show 8 + (UScalar.size .Usize - 6) = 2 + UScalar.size .Usize by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨4#usize, by simp [Array.index_usize, transport.TAU], ?_, ?_⟩
      · simp only [show (1#usize : Usize) ≠ 0#usize by decide, ↓reduceIte]
        apply UScalar.eq_of_val_eq
        rw [Usize.wrapping_sub_val_eq, Usize.wrapping_mul_val_eq]
        simp only [UScalar.ofNatCore_val_eq]
        rw [Nat.mod_eq_of_lt (by omega : 2 * 4 < UScalar.size .Usize),
            show 9 + (UScalar.size .Usize - 8) = 1 + UScalar.size .Usize by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [show (1#usize : Usize) ≠ 0#usize by decide, ↓reduceIte]
        apply UScalar.eq_of_val_eq
        rw [Usize.wrapping_sub_val_eq, Usize.wrapping_mul_val_eq]
        simp only [UScalar.ofNatCore_val_eq]
        rw [Nat.mod_eq_of_lt (by omega : 2 * 4 < UScalar.size .Usize),
            show 8 + (UScalar.size .Usize - 8) = 0 + UScalar.size .Usize by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨ti, hti, hix, hiy⟩ := htau
  have hqx_idx : Array.index_usize q (if d = 0#usize then 3#usize else 1#usize) = Result.ok qx := by
    rcases hd with rfl | rfl
    · exact array_index_of_getElem? q _ (by simpa [ix] using hqx)
    · exact array_index_of_getElem? q _ (by simpa [ix, show (1#usize : Usize) ≠ 0#usize by decide] using hqx)
  have hqy_idx : Array.index_usize q (if d = 0#usize then 2#usize else 0#usize) = Result.ok qy := by
    rcases hd with rfl | rfl
    · exact array_index_of_getElem? q _ (by simpa [iy] using hqy)
    · exact array_index_of_getElem? q _ (by simpa [iy, show (1#usize : Usize) ≠ 0#usize by decide] using hqy)
  refine ⟨out, ?_, cout, ?_⟩
  · simp only [f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call,
      uncurry_pair, hti, bind_ok, bind_lift, hix, hiy, hqx_idx, hqy_idx,
      array_index_of_getElem? p 1#usize hp1, array_index_of_getElem? p 2#usize hp2,
      array_index_of_getElem? p 3#usize hp3, ed2, elo, ed5, ehi, ed6, eout]
  · rw [vout, vd6, vhi, vd5, vlo, vd2, vp1, vp2, vp3, vqx, vqy, absG_one, absF_one]
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      show Nat.testBit 0 0 = false by decide, show Nat.testBit 0 1 = false by decide,
      show Nat.testBit 1 0 = true by decide, show Nat.testBit 1 1 = false by decide,
      show Nat.testBit 2 0 = false by decide, show Nat.testBit 2 1 = true by decide,
      show Nat.testBit 3 0 = true by decide, show Nat.testBit 3 1 = true by decide,
      Bool.false_eq_true, ↓reduceIte, Nat.reduceSub, Nat.reduceMod, map_mul, map_sub, map_one]
    ring

theorem tau_tail_idx (i : Usize) (hi : i.val < 6) :
    ∃ r_div r_mod ti,
      i / 2#usize = Result.ok r_div ∧
      i % 2#usize = Result.ok r_mod ∧
      Array.index_usize transport.TAU (Usize.wrapping_add 2#usize r_div) = Result.ok ti ∧
      (Usize.wrapping_sub (Usize.wrapping_sub 9#usize (Usize.wrapping_mul 2#usize ti)) r_mod).val =
        tailCoord i.val := by
  have hS : 10 < UScalar.size .Usize := UScalar.hSize 10#usize
  obtain ⟨r_div, hdiv, hrd⟩ := usize_div_ok i 2#usize (by simp only [UScalar.ofNatCore_val_eq]; decide)
  obtain ⟨r_mod, hmod, hrm⟩ := usize_mod_ok i 2#usize (by simp only [UScalar.ofNatCore_val_eq]; decide)
  simp only [UScalar.ofNatCore_val_eq] at hrd hrm
  have h2r : (Usize.wrapping_add 2#usize r_div).val = 2 + i.val / 2 := by
    rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, hrd, Nat.mod_eq_of_lt (by omega)]
  have hsub_val : ∀ (a b : Usize), b.val ≤ a.val → a.val < 10 →
      (Usize.wrapping_sub a b).val = a.val - b.val := by
    intro a b hle ha
    rw [Usize.wrapping_sub_val_eq,
      show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have htau_cases : ∀ (j : Usize), j.val = 2 + i.val / 2 →
      ∃ ti, Array.index_usize transport.TAU j = Result.ok ti ∧
        ti.val = match i.val / 2 with | 0 => 2 | 1 => 0 | _ => 1 := by
    intro j hj
    have hdiv_lt : i.val / 2 < 3 := by omega
    have hj_eq : (j = 2#usize ∧ i.val / 2 = 0) ∨ (j = 3#usize ∧ i.val / 2 = 1) ∨
        (j = 4#usize ∧ i.val / 2 = 2) := by
      have : i.val / 2 = 0 ∨ i.val / 2 = 1 ∨ i.val / 2 = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl ⟨UScalar.eq_of_val_eq (by rw [hj, h]; rfl), h⟩
      · exact Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by rw [hj, h]; rfl), h⟩)
      · exact Or.inr (Or.inr ⟨UScalar.eq_of_val_eq (by rw [hj, h]; rfl), h⟩)
    rcases hj_eq with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨2#usize, by simp [Array.index_usize, transport.TAU], by rw [h]; rfl⟩
    · exact ⟨0#usize, by simp [Array.index_usize, transport.TAU], by rw [h]; rfl⟩
    · exact ⟨1#usize, by simp [Array.index_usize, transport.TAU], by rw [h]; rfl⟩
  obtain ⟨ti, hti, hti_val⟩ := htau_cases (Usize.wrapping_add 2#usize r_div) h2r
  refine ⟨r_div, r_mod, ti, hdiv, hmod, hti, ?_⟩
  have hm2 : (Usize.wrapping_mul 2#usize ti).val = 2 * ti.val := by
    rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq]
    have : ti.val ≤ 2 := by rw [hti_val]; split <;> omega
    exact Nat.mod_eq_of_lt (by omega)
  have hs1 : (Usize.wrapping_sub 9#usize (Usize.wrapping_mul 2#usize ti)).val = 9 - 2 * ti.val := by
    have : ti.val ≤ 2 := by rw [hti_val]; split <;> omega
    rw [hsub_val 9#usize _ (by rw [hm2]; simp only [UScalar.ofNatCore_val_eq]; omega) (by simp only [UScalar.ofNatCore_val_eq]; omega),
      hm2]; rfl
  have hs2 : (Usize.wrapping_sub (Usize.wrapping_sub 9#usize (Usize.wrapping_mul 2#usize ti)) r_mod).val =
      9 - 2 * ti.val - r_mod.val := by
    have : ti.val ≤ 2 := by rw [hti_val]; split <;> omega
    rw [hsub_val _ r_mod (by rw [hs1, hrm]; omega) (by rw [hs1]; omega), hs1]
  rw [hs2, hti_val, hrm]
  have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
  rcases hv with h | h | h | h | h | h <;> rw [h] <;> decide

theorem at_table_g_loop2_loop0_refines (r factors : Array Quintic 6#usize)
    (k : Usize) (q : Samples10) (rVal : ℕ → F) (qv : Fin 10 → F)
    (hr : ∀ i < 6, ∃ x, r.val[i]? = some x ∧ CanonF x ∧ absF x = rVal i)
    (hfac : ∀ i < 6, ∃ x, factors.val[i]? = some x ∧ CanonF x ∧ absF x = 2 * rVal i - 1)
    (hq : ∀ i : Fin 10, ∃ x, q.val[i.val]? = some x ∧ CanonF x ∧ absF x = qv i) :
    let wTerm : ℕ → F := fun i =>
      let c := qv ⟨tailCoord i, by unfold tailCoord; split <;> omega⟩
      (1 - rVal i) * (1 - c) + rVal i * c
    let wFlip : ℕ → F := fun i =>
      let c := qv ⟨tailCoord i, by unfold tailCoord; split <;> omega⟩
      let c' := if i < 4 then c else 1 - c
      (1 - rVal i) * (1 - c') + rVal i * c'
    ∀ (rem : ℕ) (i : Usize) (pf ff : Quintic),
      i.val + rem = 6 → CanonF pf → CanonF ff →
      (0 < i.val → absF pf = ∏ j ∈ Finset.range i.val, wTerm j) →
      (k = 0#usize → 4 < i.val → absF ff = ∏ j ∈ Finset.range i.val, wFlip j) →
      ∃ pf' ff', f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0 r factors k q pf ff i =
          Result.ok (pf', ff') ∧
        CanonF pf' ∧ CanonF ff' ∧
        absF pf' = ∏ j ∈ Finset.range 6, wTerm j ∧
        (k = 0#usize → absF ff' = ∏ j ∈ Finset.range 6, wFlip j) := by
  intro wTerm wFlip rem
  induction rem with
  | zero =>
    intro i pf ff hsum cpf cff vpf vff
    have hi6 : i = 6#usize := UScalar.eq_of_val_eq (by simp only [UScalar.ofNatCore_val_eq]; omega)
    refine ⟨pf, ff, ?_, cpf, cff, ?_, ?_⟩
    · unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0
      rw [loop]; simp [f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0.body, hi6]
    · rw [vpf (by omega), show i.val = 6 by omega]
    · intro hk0; rw [vff hk0 (by omega), show i.val = 6 by omega]
  | succ rem ih =>
    intro i pf ff hsum cpf cff vpf vff
    have hilt : i.val < 6 := by omega
    have hS : 10 < UScalar.size .Usize := UScalar.hSize 10#usize
    obtain ⟨r_div, r_mod, ti, hdiv, hmod, htau, hidx_val⟩ := tau_tail_idx i hilt
    have htc_lt : tailCoord i.val < 10 := by unfold tailCoord; split <;> omega
    obtain ⟨qx, hqx, cqx, vqx⟩ := hq ⟨tailCoord i.val, htc_lt⟩
    obtain ⟨qr, hqr, cqr, vqr⟩ := hr i.val hilt
    obtain ⟨qfac, hqfac, cqfac, vqfac⟩ := hfac i.val hilt
    obtain ⟨q2, eq2, cq2, vq2⟩ := f_sub Quintic.ONE qr canon_quintic_one cqr
    obtain ⟨q4, eq4, cq4, vq4⟩ := f_mul qx qfac cqx cqfac
    obtain ⟨wt, ewt, cwt, vwt⟩ := f_add q2 q4 cq2 cq4
    have vwt_eq : absF wt = wTerm i.val := by
      rw [vwt, vq2, vq4, vqr, vqx, vqfac, absF_one]
      dsimp only [wTerm]; ring
    have h1wt : 1 - absF wt = wFlip i.val → True := fun _ => trivial
    have hvflip_ge : 4 ≤ i.val → 1 - absF wt = wFlip i.val := by
      intro hge; rw [vwt_eq]; dsimp only [wTerm, wFlip]
      rw [ite_eq_right (by omega : ¬ (i.val < 4))]; ring
    have hi1_val : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    -- Compute `flipped_f1` and `product_f1`.
    have hflip_step : ∃ ff1,
        (if k = 0#usize then
          if i >= 4#usize then do
            let flipped_f2 ← if i = 4#usize then Result.ok pf else Result.ok ff
            let q5 ← Quintic.sub Quintic.ONE wt
            Quintic.mul flipped_f2 q5
          else Result.ok ff
        else Result.ok ff) = Result.ok ff1 ∧
        CanonF ff1 ∧
        (k = 0#usize → 4 < (Usize.wrapping_add i 1#usize).val →
          absF ff1 = ∏ j ∈ Finset.range (Usize.wrapping_add i 1#usize).val, wFlip j) := by
      by_cases hk0 : k = 0#usize
      · by_cases hi4 : 4 ≤ i.val
        · have hi4u : i ≥ 4#usize := hi4
          obtain ⟨q5, eq5, cq5, vq5⟩ := f_sub Quintic.ONE wt canon_quintic_one cwt
          by_cases hie4 : i = 4#usize
          · obtain ⟨ff1, eff1, cff1, vff1⟩ := f_mul pf q5 cpf cq5
            refine ⟨ff1, ?_, cff1, ?_⟩
            · rw [ite_eq_left hk0, ite_eq_left hi4u, ite_eq_left hie4]
              simp only [bind_ok, eq5, eff1]
            · intro _ _
              have hi4v : i.val = 4 := by rw [hie4]; rfl
              rw [hi1_val, Finset.prod_range_succ, vff1, vq5, absF_one, hvflip_ge hi4, vpf (by omega)]
              congr 1; apply Finset.prod_congr rfl; intro j hj
              have hj4 : j < 4 := by have := Finset.mem_range.mp hj; omega
              dsimp only [wTerm, wFlip]; rw [ite_eq_left hj4]
          · obtain ⟨ff1, eff1, cff1, vff1⟩ := f_mul ff q5 cff cq5
            refine ⟨ff1, ?_, cff1, ?_⟩
            · rw [ite_eq_left hk0, ite_eq_left hi4u, ite_eq_right hie4]
              simp only [bind_ok, eq5, eff1]
            · intro _ _
              have hgt4 : 4 < i.val := by
                have : i.val ≠ 4 := fun h => hie4 (UScalar.eq_of_val_eq h); omega
              rw [hi1_val, Finset.prod_range_succ, vff1, vq5, absF_one, hvflip_ge hi4, vff hk0 hgt4]
        · have hi4u : ¬ (i ≥ 4#usize) := hi4
          refine ⟨ff, by simp [hk0, hi4u], cff, fun _ hgt => by rw [hi1_val] at hgt; omega⟩
      · refine ⟨ff, by simp [hk0], cff, fun h => absurd h hk0⟩
    obtain ⟨ff1, eff1, cff1, vff1⟩ := hflip_step
    have hprod_step : ∃ pf1,
        (if i = 0#usize then Result.ok wt else Quintic.mul pf wt) = Result.ok pf1 ∧
        CanonF pf1 ∧
        (0 < (Usize.wrapping_add i 1#usize).val →
          absF pf1 = ∏ j ∈ Finset.range (Usize.wrapping_add i 1#usize).val, wTerm j) := by
      by_cases hi0 : i = 0#usize
      · have hi0v : i.val = 0 := by rw [hi0]; rfl
        refine ⟨wt, by rw [ite_eq_left hi0], cwt, fun _ => by rw [hi1_val, hi0v, vwt_eq, hi0v]; simp⟩
      · have hipos : 0 < i.val := by
          have : i.val ≠ 0 := fun h => hi0 (UScalar.eq_of_val_eq h); omega
        obtain ⟨pf1, epf1, cpf1, vpf1⟩ := f_mul pf wt cpf cwt
        refine ⟨pf1, by simp [hi0, epf1], cpf1, fun _ => by
          rw [hi1_val, Finset.prod_range_succ, vpf1, vpf hipos, vwt_eq]⟩
    obtain ⟨pf1, epf1, cpf1, vpf1⟩ := hprod_step
    obtain ⟨pf', ff', eout, cpf', cff', vpf', vff'⟩ :=
      ih (Usize.wrapping_add i 1#usize) pf1 ff1 (by omega) cpf1 cff1 vpf1 vff1
    refine ⟨pf', ff', ?_, cpf', cff', vpf', vff'⟩
    have hbody : f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0.body r factors k q pf ff i =
        Result.ok (ControlFlow.cont (pf1, ff1, Usize.wrapping_add i 1#usize)) := by
      simp only [f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0.body,
        show i < 6#usize from hilt, ↓reduceIte, hdiv, bind_ok, bind_lift, htau, hmod,
        array_index_of_getElem? q _ (by rw [hidx_val]; exact hqx),
        array_index_of_getElem? r i hqr, eq2, array_index_of_getElem? factors i hqfac,
        eq4, ewt, eff1, epf1]
    unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0
    rw [loop]; simp only [hbody, bind_ok]; exact eout

/-- Single semantic point contribution (`r ∈ {0, 1, 2}`) contracted over `u, v, t`. -/
def semPointContrib (pts : V2.ZK.Concrete.Points) (rVal : ℕ → F) (a0 a1 : G) (r : ℕ) : G :=
  ∑ t : Fin 64, algebraMap F G (eqProd rVal 6 t.val) *
    ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
      ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
        algebraMap F G (V2.ZK.Concrete.weights pts r (16 * t.val + 4 * v.val + u.val))

theorem semPoint_factored (pts : V2.ZK.Concrete.Points) (rVal : ℕ → F) (a0 a1 : G)
    (r : ℕ) (hr : r < 3) :
    let qv : Fin 10 → F := V2.ZK.Concrete.shifted pts r
    let s0 : G := ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
      algebraMap F G ((if u.val.testBit 0 then qv 3 else 1 - qv 3) *
                      (if u.val.testBit 1 then qv 2 else 1 - qv 2))
    let s1 : G := ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
      algebraMap F G ((if v.val.testBit 0 then qv 1 else 1 - qv 1) *
                      (if v.val.testBit 1 then qv 0 else 1 - qv 0))
    let pf : F := ∏ i ∈ Finset.range 6,
      let c := qv ⟨tailCoord i, by unfold tailCoord; split <;> omega⟩
      (1 - rVal i) * (1 - c) + rVal i * c
    s0 * s1 * algebraMap F G pf = semPointContrib pts rVal a0 a1 r := by
  intro qv s0 s1 pf
  have hpf : pf = ∑ t : Fin 64, eqProd rVal 6 t.val *
      ∏ i ∈ Finset.range 6,
        let c := qv ⟨tailCoord i, by unfold tailCoord; split <;> omega⟩
        if t.val.testBit i then c else 1 - c :=
    prod_eq_sum_eqProd 6 rVal (fun i => qv ⟨tailCoord i, by unfold tailCoord; split <;> omega⟩)
  rw [hpf, map_sum, Finset.mul_sum]
  unfold semPointContrib
  apply Finset.sum_congr rfl
  intro t _
  simp only [s0, s1, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro u _
  simp only [V2.ZK.Concrete.weights, ite_eq_left hr]
  rw [show V2.ZK.Concrete.shifted pts r = qv from rfl, row_bits_factor qv t u v]
  simp only [map_mul]
  ring

theorem at_table_g_loop2_refines (points : Array Samples10 3#usize)
    (r factors : Array Quintic 6#usize) (kpow : Array Quintic 8#usize)
    (pa pb : Array Decic 4#usize) (pts : V2.ZK.Concrete.Points) (rVal : ℕ → F)
    (kap : F) (a0 a1 : G)
    (hpts : ∀ j : Fin 3, ∃ pt, points.val[j.val]? = some pt ∧
      ∀ i : Fin 10, ∃ q, pt.val[i.val]? = some q ∧ CanonF q ∧
        absF q = V2.ZK.Concrete.shifted pts j.val i)
    (hr : ∀ i < 6, ∃ x, r.val[i]? = some x ∧ CanonF x ∧ absF x = rVal i)
    (hfac : ∀ i < 6, ∃ x, factors.val[i]? = some x ∧ CanonF x ∧ absF x = 2 * rVal i - 1)
    (hkp : ∀ j < 8, ∃ q, kpow.val[j]? = some q ∧ CanonF q ∧ absF q = kap ^ j)
    (hpa : ∀ j < 4, ∃ g, pa.val[j]? = some g ∧ CanonG g ∧ absG g = a0 ^ j)
    (hpb : ∀ j < 4, ∃ g, pb.val[j]? = some g ∧ CanonG g ∧ absG g = a1 ^ j)
    (total0 : Decic) (ct0 : CanonG total0) :
    ∃ out, f5w24_weights.PointWeightsF5W24.at_table_g_loop2 points r kpow pa pb total0 factors 0#usize =
        Result.ok out ∧ CanonG out ∧
      absG out = absG total0 +
        algebraMap F G (kap ^ 1) * semPointContrib pts rVal a0 a1 0 +
        algebraMap F G (kap ^ 2) * semPointContrib pts rVal a0 a1 1 +
        algebraMap F G (kap ^ 3) * semPointContrib pts rVal a0 a1 2 := by
  -- Step k = 0:
  obtain ⟨pt0, hpt0, hpt0_c⟩ := hpts 0
  obtain ⟨pf0, ff0, el0, cpf0, cff0, vpf0, vff0⟩ :=
    at_table_g_loop2_loop0_refines r factors 0#usize pt0 rVal (V2.ZK.Concrete.shifted pts 0)
      hr hfac hpt0_c 6 0#usize Quintic.ONE Quintic.ZERO rfl canon_quintic_one canon_quintic_zero
      (fun h => absurd h (by decide)) (fun _ h => absurd h (by decide))
  obtain ⟨kp1, hkp1, ckp1, vkp1⟩ := hkp 1 (by decide)
  obtain ⟨kp3, hkp3, ckp3, vkp3⟩ := hkp 3 (by decide)
  obtain ⟨q2_0, eq2_0, cq2_0, vq2_0⟩ := f_mul pf0 kp1 cpf0 ckp1
  obtain ⟨q4_0, eq4_0, cq4_0, vq4_0⟩ := f_mul ff0 kp3 cff0 ckp3
  obtain ⟨sc0, esc0, csc0, vsc0⟩ := f_add q2_0 q4_0 cq2_0 cq4_0
  obtain ⟨s0_0, es0_0, cs0_0, vs0_0⟩ := at_table_g_closure_refines pt0 (V2.ZK.Concrete.shifted pts 0)
    hpt0_c 0#usize (Or.inl rfl) pa a0 hpa
  obtain ⟨s1_0, es1_0, cs1_0, vs1_0⟩ := at_table_g_closure_refines pt0 (V2.ZK.Concrete.shifted pts 0)
    hpt0_c 1#usize (Or.inr rfl) pb a1 hpb
  obtain ⟨d0, ed0, cd0, vd0⟩ := g_mul s0_0 s1_0 cs0_0 cs1_0
  obtain ⟨d1_0, ed1_0, cd1_0, vd1_0⟩ := scale_g d0 sc0 cd0 csc0
  obtain ⟨tot1, etot1, ctot1, vtot1⟩ := g_add total0 d1_0 ct0 cd1_0
  -- Step k = 1:
  obtain ⟨pt1, hpt1, hpt1_c⟩ := hpts 1
  obtain ⟨pf1, ff1, el1, cpf1, cff1, vpf1, _⟩ :=
    at_table_g_loop2_loop0_refines r factors 1#usize pt1 rVal (V2.ZK.Concrete.shifted pts 1)
      hr hfac hpt1_c 6 0#usize Quintic.ONE Quintic.ZERO rfl canon_quintic_one canon_quintic_zero
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  obtain ⟨kp2, hkp2, ckp2, vkp2⟩ := hkp 2 (by decide)
  obtain ⟨sc1, esc1, csc1, vsc1⟩ := f_mul pf1 kp2 cpf1 ckp2
  obtain ⟨s0_1, es0_1, cs0_1, vs0_1⟩ := at_table_g_closure_refines pt1 (V2.ZK.Concrete.shifted pts 1)
    hpt1_c 0#usize (Or.inl rfl) pa a0 hpa
  obtain ⟨s1_1, es1_1, cs1_1, vs1_1⟩ := at_table_g_closure_refines pt1 (V2.ZK.Concrete.shifted pts 1)
    hpt1_c 1#usize (Or.inr rfl) pb a1 hpb
  obtain ⟨d0_1, ed0_1, cd0_1, vd0_1⟩ := g_mul s0_1 s1_1 cs0_1 cs1_1
  obtain ⟨d1_1, ed1_1, cd1_1, vd1_1⟩ := scale_g d0_1 sc1 cd0_1 csc1
  obtain ⟨tot2, etot2, ctot2, vtot2⟩ := g_add tot1 d1_1 ctot1 cd1_1
  -- Unroll the 2-iteration loop cleanly.
  have hS : 4 < UScalar.size .Usize := UScalar.hSize 4#usize
  have h01 : Usize.wrapping_add 0#usize 1#usize = 1#usize := UScalar.eq_of_val_eq (by
    rw [Usize.wrapping_add_val_eq]; simp only [UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by omega))
  have h12 : Usize.wrapping_add 1#usize 1#usize = 2#usize := UScalar.eq_of_val_eq (by
    rw [Usize.wrapping_add_val_eq]; simp only [UScalar.ofNatCore_val_eq]; exact Nat.mod_eq_of_lt (by omega))
  have hb0 : f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body points r kpow pa pb factors total0 0#usize =
      Result.ok (ControlFlow.cont (tot1, 1#usize)) := by
    simp only [f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body,
      show (0#usize : Usize) < 2#usize by decide, ↓reduceIte,
      array_index_of_getElem? points 0#usize hpt0, el0, uncurry_pair, bind_ok,
      array_index_of_getElem? kpow 1#usize hkp1, eq2_0,
      array_index_of_getElem? kpow 3#usize hkp3, eq4_0, esc0,
      es0_0, es1_0, ed0, ed1_0, etot1, bind_lift, h01]
  have hb1 : f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body points r kpow pa pb factors tot1 1#usize =
      Result.ok (ControlFlow.cont (tot2, 2#usize)) := by
    simp only [f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body,
      show (1#usize : Usize) < 2#usize by decide, show (1#usize : Usize) ≠ 0#usize by decide, ↓reduceIte,
      array_index_of_getElem? points 1#usize hpt1, el1, uncurry_pair, bind_ok,
      array_index_of_getElem? kpow 2#usize hkp2, esc1,
      es0_1, es1_1, ed0_1, ed1_1, etot2, bind_lift, h12]
  have hb2 : f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body points r kpow pa pb factors tot2 2#usize =
      Result.ok (ControlFlow.done tot2) := by
    simp [f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body]
  refine ⟨tot2, ?_, ctot2, ?_⟩
  · unfold f5w24_weights.PointWeightsF5W24.at_table_g_loop2
    rw [loop]; simp only [hb0, bind_ok]
    rw [loop]; simp only [hb1, bind_ok]
    rw [loop]; simp only [hb2, bind_ok]
  · -- Match `ff0` to `shifted pts 2` and `s0_0, s1_0` to both `r = 0` and `r = 2`.
    have hsh2_eq : ∀ i : Fin 10, i.val < 6 → V2.ZK.Concrete.shifted pts 2 i = V2.ZK.Concrete.shifted pts 0 i := by
      intro i hi; simp [V2.ZK.Concrete.shifted]; omega
    have hff0_eq : absF ff0 = ∏ i ∈ Finset.range 6,
        let c := V2.ZK.Concrete.shifted pts 2 ⟨tailCoord i, by unfold tailCoord; split <;> omega⟩
        (1 - rVal i) * (1 - c) + rVal i * c := by
      rw [vff0 rfl]
      apply Finset.prod_congr rfl; intro i hi
      have hilt : i < 6 := Finset.mem_range.mp hi
      have hc : (if i < 4 then V2.ZK.Concrete.shifted pts 0 ⟨tailCoord i, by unfold tailCoord; split <;> omega⟩
          else 1 - V2.ZK.Concrete.shifted pts 0 ⟨tailCoord i, by unfold tailCoord; split <;> omega⟩) =
          V2.ZK.Concrete.shifted pts 2 ⟨tailCoord i, by unfold tailCoord; split <;> omega⟩ := by
        interval_cases i <;> simp [tailCoord, V2.ZK.Concrete.shifted]
      dsimp only; rw [hc]
    have hs0_2 : absG s0_0 = ∑ c : Fin 4, a0 ^ ((4 - c.val) % 4) *
        algebraMap F G ((if c.val.testBit 0 then V2.ZK.Concrete.shifted pts 2 3 else 1 - V2.ZK.Concrete.shifted pts 2 3) *
                        (if c.val.testBit 1 then V2.ZK.Concrete.shifted pts 2 2 else 1 - V2.ZK.Concrete.shifted pts 2 2)) := by
      rw [vs0_0]; simp only [↓reduceIte, hsh2_eq 3 (by decide), hsh2_eq 2 (by decide)]
    have hs1_2 : absG s1_0 = ∑ c : Fin 4, a1 ^ ((4 - c.val) % 4) *
        algebraMap F G ((if c.val.testBit 0 then V2.ZK.Concrete.shifted pts 2 1 else 1 - V2.ZK.Concrete.shifted pts 2 1) *
                        (if c.val.testBit 1 then V2.ZK.Concrete.shifted pts 2 0 else 1 - V2.ZK.Concrete.shifted pts 2 0)) := by
      rw [vs1_0]; simp only [show (1#usize : Usize) ≠ 0#usize by decide, ↓reduceIte,
        hsh2_eq 1 (by decide), hsh2_eq 0 (by decide)]
    have hsem0 := semPoint_factored pts rVal a0 a1 0 (by decide)
    have hsem1 := semPoint_factored pts rVal a0 a1 1 (by decide)
    have hsem2 := semPoint_factored pts rVal a0 a1 2 (by decide)
    rw [vtot2, vtot1, vd1_0, vd1_1, vd0, vd0_1, vsc0, vsc1, vq2_0, vq4_0, vkp1, vkp2, vkp3]
    simp only [map_add, map_mul]
    have ht0 : absG s0_0 * absG s1_0 * algebraMap F G (absF pf0) = semPointContrib pts rVal a0 a1 0 := by
      rw [vs0_0, vs1_0, vpf0]; simpa using hsem0
    have ht1 : absG s0_1 * absG s1_1 * algebraMap F G (absF pf1) = semPointContrib pts rVal a0 a1 1 := by
      rw [vs0_1, vs1_1, vpf1]; simpa using hsem1
    have ht2 : absG s0_0 * absG s1_0 * algebraMap F G (absF ff0) = semPointContrib pts rVal a0 a1 2 := by
      rw [hs0_2, hs1_2, hff0_eq]; exact hsem2
    calc absG total0 + absG s0_0 * absG s1_0 *
            (algebraMap F G (absF pf0) * algebraMap F G (kap ^ 1) +
             algebraMap F G (absF ff0) * algebraMap F G (kap ^ 3)) +
            absG s0_1 * absG s1_1 * (algebraMap F G (absF pf1) * algebraMap F G (kap ^ 2))
        = absG total0 +
          algebraMap F G (kap ^ 1) * (absG s0_0 * absG s1_0 * algebraMap F G (absF pf0)) +
          algebraMap F G (kap ^ 2) * (absG s0_1 * absG s1_1 * algebraMap F G (absF pf1)) +
          algebraMap F G (kap ^ 3) * (absG s0_0 * absG s1_0 * algebraMap F G (absF ff0)) := by ring
      _ = _ := by rw [ht0, ht1, ht2]

/-! ### 5. Full `PointWeightsF5W24.at_table_g` refinement and `source_folded_weight` -/

theorem sum3_combine {A B C D_ : Fin 64 → Fin 4 → Fin 4 → G} (c1 c2 c3 : G)
    (e : Fin 64 → G) (b1 b0 : Fin 4 → G) :
    (∑ t, e t * ∑ v, b1 v * ∑ u, b0 u * A t v u) +
    c1 * (∑ t, e t * ∑ v, b1 v * ∑ u, b0 u * B t v u) +
    c2 * (∑ t, e t * ∑ v, b1 v * ∑ u, b0 u * C t v u) +
    c3 * (∑ t, e t * ∑ v, b1 v * ∑ u, b0 u * D_ t v u) =
    ∑ t, e t * ∑ v, b1 v * ∑ u, b0 u * (A t v u + c1 * B t v u + c2 * C t v u + c3 * D_ t v u) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro u _
  ring

theorem at_table_g_refines (hMapF : ArrayMapFactor)
    (self : f5w24_weights.PointWeightsF5W24)
    (fold : Array Decic 2#usize) (kappa : Quintic) (r : DrawArray)
    (eq : Array Quintic 64#usize) (digits : Array (Array Quintic 4#usize) 3#usize)
    (pts : V2.ZK.Concrete.Points) (ts : Fin 3 → F) (rVal : ℕ → F)
    (u0 v0 : Decic) (hfold : fold.val = [u0, v0]) (cu0 : CanonG u0) (cv0 : CanonG v0)
    (ckap : CanonF kappa)
    (hr : ∀ i < 6, ∃ x, r.val[i]? = some x ∧ CanonF x ∧ absF x = rVal i)
    (heq : ∀ t < 64, ∃ q, eq.val[t]? = some q ∧ CanonF q ∧ absF q = eqProd rVal 6 t)
    (hdig : ∀ d < 3, ∃ arr, digits.val[d]? = some arr ∧
      ∀ c < 4, ∃ q, arr.val[c]? = some q ∧ CanonF q ∧ absF q = digitWeight rVal d c)
    (hwf : ∀ k : Fin 3, ∀ d c, d < 5 → c < 4 →
      ∃ q, self.wide_factors.val[20 * k.val + 4 * d + c]? = some q ∧ CanonF q ∧
        absF q = oodDigitFactor (ts k) d c)
    (hpts : ∀ j : Fin 3, ∃ pt, self.points.val[j.val]? = some pt ∧
      ∀ i : Fin 10, ∃ q, pt.val[i.val]? = some q ∧ CanonF q ∧
        absF q = V2.ZK.Concrete.shifted pts j.val i) :
    let a0 := absG u0
    let a1 := absG v0
    let kap := absF kappa
    ∃ out, f5w24_weights.PointWeightsF5W24.at_table_g self fold kappa r eq digits = Result.ok out ∧
      CanonG out ∧
      absG out =
        (4 : G)⁻¹ * (4 : G)⁻¹ *
        ∑ t : Fin 64, algebraMap F G (eqProd rVal 6 t.val) *
          ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
            ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
              algebraMap F G (
                (if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
                kap ^ 1 * V2.ZK.Concrete.weights pts 0 (16 * t.val + 4 * v.val + u.val) +
                kap ^ 2 * V2.ZK.Concrete.weights pts 1 (16 * t.val + 4 * v.val + u.val) +
                kap ^ 3 * V2.ZK.Concrete.weights pts 2 (16 * t.val + 4 * v.val + u.val) +
                kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) +
                kap ^ 5 * circleOodWeight (ts 0) (16 * t.val + 4 * v.val + u.val) +
                kap ^ 6 * circleOodWeight (ts 1) (16 * t.val + 4 * v.val + u.val) +
                kap ^ 7 * circleOodWeight (ts 2) (16 * t.val + 4 * v.val + u.val)) := by
  intro a0 a1 kap
  obtain ⟨kpow, ekpow, hkpow⟩ := powers_f_refines (N := 8#usize) (by decide) kappa ckap
  obtain ⟨pt0, hpt0, hpt0_c⟩ := hpts 0
  obtain ⟨k4, hk4, ck4, vk4⟩ := hkpow 4 (by decide)
  have hpt0_c' : ∀ i < 10, ∃ q, pt0.val[i]? = some q ∧ CanonF q := fun i hi => by
    obtain ⟨q, hq, cq, _⟩ := hpt0_c ⟨i, hi⟩; exact ⟨q, hq, cq⟩
  have heq_c : ∀ t < 64, ∃ q, eq.val[t]? = some q ∧ CanonF q := fun t ht => by
    obtain ⟨q, hq, cq, _⟩ := heq t ht; exact ⟨q, hq, cq⟩
  let mat0 : Mat4 := Array.repeat 4#usize (Array.repeat 4#usize Quintic.ZERO)
  obtain ⟨m1, em1, hm1⟩ := accum_inactive_and_mask_f_refines mat0 pt0 eq k4 hpt0_c' heq_c ck4
  have hpts_eq : (fun i : Fin 10 => absF (pt0.val[i.val]?.getD Quintic.ZERO)) = pts.x := by
    funext i
    obtain ⟨q, hq, _, vq⟩ := hpt0_c i
    rw [hq, Option.getD_some, vq]; simp [V2.ZK.Concrete.shifted]
  have heqv_eq : ∀ t < 64, absF (eq.val[t]?.getD Quintic.ZERO) = eqProd rVal 6 t := by
    intro t ht; obtain ⟨q, hq, _, vq⟩ := heq t ht; rw [hq, Option.getD_some, vq]
  let baseV : Fin 4 → Fin 4 → F := fun u v =>
    ∑ t : Fin 64, eqProd rVal 6 t.val *
      ((if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
       kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val))
  have hm1' : ∀ u v : Fin 4, ∃ q, Mat4Get m1 u.val v.val q ∧ CanonF q ∧
      absF q = baseV u v + ∑ j ∈ Finset.range (0#usize).val,
        if hj : j < 3 then
          kap ^ (5 + j) * ∑ t : Fin 64, eqProd rVal 6 t.val * circleOodWeight (ts ⟨j, hj⟩) (16 * t.val + 4 * v.val + u.val)
        else 0 := by
    intro u v
    obtain ⟨q, hq, cq, vq⟩ := hm1 u v
    refine ⟨q, hq, cq, ?_⟩
    simp only [UScalar.ofNatCore_val_eq, Finset.range_zero, Finset.sum_empty, add_zero]
    rw [vq, vk4]; dsimp only [baseV]
    apply Finset.sum_congr rfl; intro t _
    rw [heqv_eq t.val t.isLt]
    have hwt3 : V2.ZK.Concrete.weights ⟨fun i => absF (pt0.val[i.val]?.getD Quintic.ZERO), 0, 0, 0, 0, 0, 0⟩ 3
        (16 * t.val + 4 * v.val + u.val) =
        V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) := by
      have hpts_i : ∀ i : Fin 10, absF (pt0.val[i.val]?.getD Quintic.ZERO) = pts.x i := congrFun hpts_eq
      unfold V2.ZK.Concrete.weights
      simp only [show ¬ (3 < 3) by decide, ↓reduceIte, hpts_i]
    rw [hwt3]
  obtain ⟨m2, em2, hm2⟩ := at_table_g_loop0_refines self.wide_factors digits kpow rVal ts kap
    hwf hdig hkpow baseV 3 0#usize m1 rfl hm1'
  obtain ⟨pa, epa, hpa⟩ := powers_g_refines (N := 4#usize) (by decide) u0 cu0
  obtain ⟨pb, epb, hpb⟩ := powers_g_refines (N := 4#usize) (by decide) v0 cv0
  obtain ⟨pa1, hpa1, cpa1, vpa1⟩ := hpa 1 (by decide)
  obtain ⟨pa2, hpa2, cpa2, vpa2⟩ := hpa 2 (by decide)
  obtain ⟨pa3, hpa3, cpa3, vpa3⟩ := hpa 3 (by decide)
  obtain ⟨pb1, hpb1, cpb1, vpb1⟩ := hpb 1 (by decide)
  obtain ⟨pb2, hpb2, cpb2, vpb2⟩ := hpb 2 (by decide)
  obtain ⟨pb3, hpb3, cpb3, vpb3⟩ := hpb 3 (by decide)
  let matV : Fin 4 → Fin 4 → F := fun u v =>
    baseV u v + ∑ j : Fin 3, kap ^ (5 + j.val) *
      ∑ t : Fin 64, eqProd rVal 6 t.val * circleOodWeight (ts j) (16 * t.val + 4 * v.val + u.val)
  obtain ⟨r_row, er_row, hr_row⟩ := at_table_g_loop1_refines m2 pa3 pa2 pa1 matV hm2
    cpa3 cpa2 cpa1 4 0#usize (Array.repeat 4#usize Decic.ZERO) rfl (fun w hw => by simp at hw)
  obtain ⟨rr0, hrr0, crr0, vrr0⟩ := hr_row 0
  obtain ⟨rr1, hrr1, crr1, vrr1⟩ := hr_row 1
  obtain ⟨rr2, hrr2, crr2, vrr2⟩ := hr_row 2
  obtain ⟨rr3, hrr3, crr3, vrr3⟩ := hr_row 3
  obtain ⟨d5, ed5, cd5, vd5⟩ := g_mul rr1 pb3 crr1 cpb3
  obtain ⟨d6, ed6, cd6, vd6⟩ := g_add rr0 d5 crr0 cd5
  obtain ⟨d9, ed9, cd9, vd9⟩ := g_mul rr2 pb2 crr2 cpb2
  obtain ⟨d10, ed10, cd10, vd10⟩ := g_add d6 d9 cd6 cd9
  obtain ⟨d13, ed13, cd13, vd13⟩ := g_mul rr3 pb1 crr3 cpb1
  obtain ⟨tot0, etot0, ctot0, vtot0⟩ := g_add d10 d13 cd10 cd13
  -- Build `factors` via `hMapF : ArrayMapFactor`.
  have hfac_build : ∀ i < 6, ∃ x t f, r.val[i]? = some x ∧
      Quintic.add x x = Result.ok t ∧ Quintic.sub t Quintic.ONE = Result.ok f ∧
      CanonF f ∧ absF f = 2 * rVal i - 1 := by
    intro i hi
    obtain ⟨x, hx, cx, vx⟩ := hr i hi
    obtain ⟨t, et, ct, vt⟩ := f_add x x cx cx
    obtain ⟨f, ef, cf, vf⟩ := f_sub t Quintic.ONE ct canon_quintic_one
    exact ⟨x, t, f, hx, et, ef, cf, by rw [vf, vt, vx, absF_one]; ring⟩
  obtain ⟨x0, t0, f0, hx0, et0, ef0, cf0, vf0⟩ := hfac_build 0 (by decide)
  obtain ⟨x1, t1, f1, hx1, et1, ef1, cf1, vf1⟩ := hfac_build 1 (by decide)
  obtain ⟨x2, t2, f2, hx2, et2, ef2, cf2, vf2⟩ := hfac_build 2 (by decide)
  obtain ⟨x3, t3, f3, hx3, et3, ef3, cf3, vf3⟩ := hfac_build 3 (by decide)
  obtain ⟨x4, t4, f4, hx4, et4, ef4, cf4, vf4⟩ := hfac_build 4 (by decide)
  obtain ⟨x5, t5, f5, hx5, et5, ef5, cf5, vf5⟩ := hfac_build 5 (by decide)
  have hr_list : r.val = [x0, x1, x2, x3, x4, x5] := by
    have hlen : r.val.length = 6 := r.property
    match h : r.val with
    | [y0, y1, y2, y3, y4, y5] =>
      rw [h] at hx0 hx1 hx2 hx3 hx4 hx5
      simp at hx0 hx1 hx2 hx3 hx4 hx5
      rw [hx0, hx1, hx2, hx3, hx4, hx5]
    | [] => simp [h] at hlen
    | [_] => simp [h] at hlen
    | [_, _] => simp [h] at hlen
    | [_, _, _] => simp [h] at hlen
    | [_, _, _, _] => simp [h] at hlen
    | [_, _, _, _, _] => simp [h] at hlen
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [h] at hlen
  have hpairs : List.Forall₂ (fun a b => ∃ t, Quintic.add a a = Result.ok t ∧
      Quintic.sub t Quintic.ONE = Result.ok b) r.val [f0, f1, f2, f3, f4, f5] := by
    rw [hr_list]
    exact .cons ⟨t0, et0, ef0⟩ (.cons ⟨t1, et1, ef1⟩ (.cons ⟨t2, et2, ef2⟩
      (.cons ⟨t3, et3, ef3⟩ (.cons ⟨t4, et4, ef4⟩ (.cons ⟨t5, et5, ef5⟩ .nil)))))
  obtain ⟨factors, efactors, hfactors_val⟩ := hMapF r [f0, f1, f2, f3, f4, f5] hpairs
  have hfac_spec : ∀ i < 6, ∃ x, factors.val[i]? = some x ∧ CanonF x ∧ absF x = 2 * rVal i - 1 := by
    intro i hi; rw [hfactors_val]; interval_cases i
    · exact ⟨f0, rfl, cf0, vf0⟩
    · exact ⟨f1, rfl, cf1, vf1⟩
    · exact ⟨f2, rfl, cf2, vf2⟩
    · exact ⟨f3, rfl, cf3, vf3⟩
    · exact ⟨f4, rfl, cf4, vf4⟩
    · exact ⟨f5, rfl, cf5, vf5⟩
  obtain ⟨tot1, etot1, ctot1, vtot1⟩ :=
    at_table_g_loop2_refines self.points r factors kpow pa pb pts rVal kap a0 a1
      hpts hr hfac_spec hkpow hpa hpb tot0 ctot0
  obtain ⟨m3, em3, cm3, vm3⟩ := m31_mul_refines weights.QUARTER weights.QUARTER quarter_canon quarter_canon
  obtain ⟨out, eout, cout, vout⟩ := scale_base_g tot1 m3 ctot1 cm3
  have hperm1 : Array.index_usize weights.PERM 1#usize = Result.ok 3#usize := by
    simp [Array.index_usize, weights.PERM]
  have hperm2 : Array.index_usize weights.PERM 2#usize = Result.ok 2#usize := by
    simp [Array.index_usize, weights.PERM]
  have hperm3 : Array.index_usize weights.PERM 3#usize = Result.ok 1#usize := by
    simp [Array.index_usize, weights.PERM]
  have hfold0 : Array.index_usize fold 0#usize = Result.ok u0 := by simp [Array.index_usize, hfold]
  have hfold1 : Array.index_usize fold 1#usize = Result.ok v0 := by simp [Array.index_usize, hfold]
  refine ⟨out, ?_, cout, ?_⟩
  · unfold f5w24_weights.PointWeightsF5W24.at_table_g
    dsimp only [mat0] at em1
    simp only [ekpow, array_index_of_getElem? self.points 0#usize hpt0,
      array_index_of_getElem? kpow 4#usize hk4, em1, em2, hfold0, epa, hfold1, epb,
      hperm1, hperm2, hperm3,
      array_index_of_getElem? pa 3#usize hpa3, array_index_of_getElem? pa 2#usize hpa2,
      array_index_of_getElem? pa 1#usize hpa1, er_row,
      array_index_of_getElem? r_row 0#usize hrr0, array_index_of_getElem? r_row 1#usize hrr1,
      array_index_of_getElem? r_row 2#usize hrr2, array_index_of_getElem? r_row 3#usize hrr3,
      array_index_of_getElem? pb 3#usize hpb3, array_index_of_getElem? pb 2#usize hpb2,
      array_index_of_getElem? pb 1#usize hpb1, ed5, ed6, ed9, ed10, ed13, etot0,
      efactors, etot1, em3, eout, bind_ok]
  · -- Show `absG out` equals the combined sum.
    have hm3_val : algebraMap F G (algebraMap M F (absM31 m3)) = (4 : G)⁻¹ * (4 : G)⁻¹ := by
      rw [vm3, map_mul, map_mul, quarter_g_inv]
    have htot0_eq : absG tot0 =
        ∑ t : Fin 64, algebraMap F G (eqProd rVal 6 t.val) *
          ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
            ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
              algebraMap F G (
                (if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
                kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) +
                kap ^ 5 * circleOodWeight (ts 0) (16 * t.val + 4 * v.val + u.val) +
                kap ^ 6 * circleOodWeight (ts 1) (16 * t.val + 4 * v.val + u.val) +
                kap ^ 7 * circleOodWeight (ts 2) (16 * t.val + 4 * v.val + u.val)) := by
      have htot0_sum : absG tot0 = ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
          ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) * algebraMap F G (matV u v) := by
        rw [vtot0, vd10, vd13, vd6, vd9, vd5, vpb3, vpb2, vpb1,
          vrr0, vrr1, vrr2, vrr3, vpa3, vpa2, vpa1]
        simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 4).val = 3 from rfl, Nat.reduceSub, Nat.reduceMod, pow_zero, pow_one, one_mul]
        ring
      rw [htot0_sum]
      have hmatV_sum : ∀ u v : Fin 4, algebraMap F G (matV u v) =
          ∑ t : Fin 64, algebraMap F G (eqProd rVal 6 t.val) *
            algebraMap F G (
              (if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
              kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 5 * circleOodWeight (ts 0) (16 * t.val + 4 * v.val + u.val) +
              kap ^ 6 * circleOodWeight (ts 1) (16 * t.val + 4 * v.val + u.val) +
              kap ^ 7 * circleOodWeight (ts 2) (16 * t.val + 4 * v.val + u.val)) := by
        intro u v
        dsimp only [matV, baseV]
        rw [Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Finset.mul_sum,
          map_add, map_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro t _
        simp only [map_add, map_mul]; ring
      simp_rw [hmatV_sum, Finset.mul_sum]
      conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr rfl; intro u _
      ring
    rw [vout, hm3_val, vtot1, htot0_eq]
    rw [mul_comm _ ((4 : G)⁻¹ * (4 : G)⁻¹)]
    apply congrArg (((4 : G)⁻¹ * (4 : G)⁻¹) * ·)
    unfold semPointContrib
    refine (sum3_combine
      (A := fun t v u => algebraMap F G (
        (if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
        kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 5 * circleOodWeight (ts 0) (16 * t.val + 4 * v.val + u.val) +
        kap ^ 6 * circleOodWeight (ts 1) (16 * t.val + 4 * v.val + u.val) +
        kap ^ 7 * circleOodWeight (ts 2) (16 * t.val + 4 * v.val + u.val)))
      (B := fun t v u => algebraMap F G (V2.ZK.Concrete.weights pts 0 (16 * t.val + 4 * v.val + u.val)))
      (C := fun t v u => algebraMap F G (V2.ZK.Concrete.weights pts 1 (16 * t.val + 4 * v.val + u.val)))
      (D_ := fun t v u => algebraMap F G (V2.ZK.Concrete.weights pts 2 (16 * t.val + 4 * v.val + u.val)))
      (algebraMap F G (kap ^ 1)) (algebraMap F G (kap ^ 2)) (algebraMap F G (kap ^ 3))
      (fun t => algebraMap F G (eqProd rVal 6 t.val))
      (fun v => a1 ^ ((4 - v.val) % 4)) (fun u => a0 ^ ((4 - u.val) % 4))).trans ?_
    apply Finset.sum_congr rfl; intro t _
    apply congrArg (algebraMap F G (eqProd rVal 6 t.val) * ·)
    apply Finset.sum_congr rfl; intro v _
    apply congrArg (a1 ^ ((4 - v.val) % 4) * ·)
    apply Finset.sum_congr rfl; intro u _
    apply congrArg (a0 ^ ((4 - u.val) % 4) * ·)
    simp only [map_add, map_mul]
    ring

/-! ### 6. Connecting `Cube.evaluate 6 (folded ...)` to `at_table_g_refines` -/

theorem number_val_eq (t : Tail) (v u : Lane) :
    (Payment.number ((t, v), u)).val = 16 * t.val + 4 * v.val + u.val := by
  change u.val + 4 * (v.val + 4 * t.val) = 16 * t.val + 4 * v.val + u.val
  omega

theorem cube_evaluate_folded_eq {D : Geometry M F G} (hEmb : D.e = algebraMap F G)
    (hCircle : CircleBasisMatch D) (pay : Payment.Public) (w : Coins D m) :
    let pts : V2.ZK.Concrete.Points := ⟨w .masked, 0, 0, 0, 0, 0, 0⟩
    let ood := points D m w
    let ts : Fin 3 → F := fun k => match k.val with | 0 => ood.1 | 1 => ood.2.1 | _ => ood.2.2
    let rVal : ℕ → F := fun i => if hi : i < 6 then (w .finalRounds : Fin 6 → F) ⟨i, hi⟩ else 0
    let a0 : G := w .fold₀
    let a1 : G := w .fold₁
    let kap : F := w .kappa
    Cube.evaluate 6 (folded D (Payment.Pin3.completeAir pay.toStatement D) m w) (lastPoint D m w) =
      (4 : G)⁻¹ * (4 : G)⁻¹ *
      ∑ t : Fin 64, algebraMap F G (eqProd rVal 6 t.val) *
        ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
          ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
            algebraMap F G (
              (if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
              kap ^ 1 * V2.ZK.Concrete.weights pts 0 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 2 * V2.ZK.Concrete.weights pts 1 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 3 * V2.ZK.Concrete.weights pts 2 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) +
              kap ^ 5 * circleOodWeight (ts 0) (16 * t.val + 4 * v.val + u.val) +
              kap ^ 6 * circleOodWeight (ts 1) (16 * t.val + 4 * v.val + u.val) +
              kap ^ 7 * circleOodWeight (ts 2) (16 * t.val + 4 * v.val + u.val)) := by
  intro pts ood ts rVal a0 a1 kap
  rw [cube_evaluate_eq_sum]
  have heq_map : ∀ t : Fin 64,
      eqProd (fun k => if h : k < 6 then lastPoint D m w ⟨k, h⟩ else 0) 6 t.val =
      algebraMap F G (eqProd rVal 6 t.val) := by
    intro t
    rw [eqProd_map]
    apply eqProd_congr
    · intro k hk; simp only [rVal, lastPoint, hEmb, dite_eq_left hk]
    · intro _ _; rfl
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [heq_map t]
  have hwt : ∀ v u : Lane,
      weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, v), u) =
      algebraMap F G (
        (if Payment.Pin3.inactive (16 * t.val + 4 * v.val + u.val) then (1 : F) else 0) +
        kap ^ 1 * V2.ZK.Concrete.weights pts 0 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 2 * V2.ZK.Concrete.weights pts 1 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 3 * V2.ZK.Concrete.weights pts 2 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 4 * V2.ZK.Concrete.weights pts 3 (16 * t.val + 4 * v.val + u.val) +
        kap ^ 5 * circleOodWeight (ts 0) (16 * t.val + 4 * v.val + u.val) +
        kap ^ 6 * circleOodWeight (ts 1) (16 * t.val + 4 * v.val + u.val) +
        kap ^ 7 * circleOodWeight (ts 2) (16 * t.val + 4 * v.val + u.val)) := by
    intro v u
    dsimp only [pts, ood, ts]
    have hC : ∀ (t0 : F) (i : IOP.Row),
        Payment.oodWeight D t0 i = algebraMap F G (circleOodWeight t0 (Payment.number i).val) := by
      intro t0 i; rw [hCircle t0 i, hEmb]
    rw [weights, combined, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Polynomial.eval_monomial, Fin.cons_zero, Fin.cons_succ, Payment.Pin3.completeAir,
      Payment.pointWeights, hC, number_val_eq, hEmb,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, Nat.reduceAdd, ↓reduceIte,
      Nat.reduceLT, Nat.reduceEqDiff, pow_zero, pow_one, mul_one]
    simp only [map_add, map_mul, map_pow]
    split_ifs <;> simp only [map_one, map_zero] <;> ring
  have hfold_val : IOP.folded D (Payment.Pin3.completeAir pay.toStatement D) m w t =
      (4 : G)⁻¹ * (4 : G)⁻¹ *
      ∑ v : Fin 4, a1 ^ ((4 - v.val) % 4) *
        ∑ u : Fin 4, a0 ^ ((4 - u.val) % 4) *
          weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, v), u) := by
    unfold IOP.folded dual
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, Nat.reduceSub, Nat.reduceMod, pow_zero, pow_one, one_mul, div_eq_mul_inv]
    change (((weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 0), 0) +
        a0 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 0), 3) +
        a0 ^ 2 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 0), 2) +
        a0 ^ 3 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 0), 1)) * 4⁻¹ +
      a1 * ((weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 3), 0) +
        a0 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 3), 3) +
        a0 ^ 2 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 3), 2) +
        a0 ^ 3 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 3), 1)) * 4⁻¹) +
      a1 ^ 2 * ((weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 2), 0) +
        a0 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 2), 3) +
        a0 ^ 2 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 2), 2) +
        a0 ^ 3 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 2), 1)) * 4⁻¹) +
      a1 ^ 3 * ((weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 1), 0) +
        a0 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 1), 3) +
        a0 ^ 2 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 1), 2) +
        a0 ^ 3 * weights D (Payment.Pin3.completeAir pay.toStatement D) m w ((t, 1), 1)) * 4⁻¹)) * 4⁻¹) = _
    ring
  rw [hfold_val]
  simp_rw [hwt]
  ring

/-- Discharges `RemainingArithmetic.foldedWeight`: proves `CanonG v.a` and
`Cube.evaluate 6 (folded D (Payment.Pin3.completeAir pay.toStatement D) m a.w) (lastPoint D m a.w) = absG v.a`. -/
theorem source_folded_weight {D : Geometry M F G} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    {success : ∀ i, (Online.readCoins basisF D (v2Packing D)
      (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome}
    {leaves : Leaves Bytes} {pre mid : List Bytes} {v : LastValues}
    (h : SHA H) (hEmb : D.e = algebraMap F G) (hCircle : CircleBasisMatch D)
    (inputs : PublicMatch pub o data)
    (hres60 : Reservation 60#usize) (hres64 : Reservation 64#usize)
    (hSlice : SliceContents) (hMapF : ArrayMapFactor)
    (pay : Payment.Public)
    (src : Source H pub o b s ks r)
    (ord : OrderedStates (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (uniq : Uncontested basisF (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (ok : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log)
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (valid : StopsValid basisF (Refine.history (pin3H H) (pin3Ks ks)) (script log) stops)
    (ab : AbsorbedMatch H ks log b s r)
    (coins : SourceCoins D H b s ks r log success leaves)
    (order : ks = pre ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H)
    (fin : FinalEvidence H r.p r.msg r.claim r.rhs r.geo r.cert s r.w mid)
    (lrun : LastRun H r s mid v)
    (cqs : ∀ i < 6, ∃ q, v.qs.val[i]? = some q ∧ CanonF q) :
    let a := packet D (Refine.history (pin3H H) (pin3Ks ks))
      (Online.attempt basisF D (v2Packing D)
        (Refine.history (pin3H H) (pin3Ks ks)) log success leaves)
    CanonG v.a ∧
    Cube.evaluate 6 (folded D (Payment.Pin3.completeAir pay.toStatement D) m a.w) (lastPoint D m a.w) =
      absG v.a := by
  let t := Refine.history (pin3H H) (pin3Ks ks)
  let att := Online.attempt basisF D (v2Packing D) t log success leaves
  let a := packet D t att
  have hprod : ProductCheck r.p r.msg r.geo r.w v.qs v.coin v.current v.f v.a v.q := by
    obtain ⟨_, _, _, _, _, _, hp, _⟩ := lrun; exact hp
  obtain ⟨buf, digits, sliceData, view, table, weights_w, _, _,
    heq_tab, has_slice, htry, hmap_err, _, hnew, hat, _, _, _, _⟩ := hprod
  obtain ⟨hlen_buf, hbuf_eq, hdig⟩ := equality_tables_refines hres64 v.qs cqs heq_tab
  -- Unify `table` with `buf` via `hSlice`.
  obtain ⟨sd, esd, vsd⟩ := hSlice buf
  rw [has_slice, Result.ok.injEq] at esd
  subst sd
  have htable_val : table.val = buf.val := by
    have hlen_sd : sliceData.len = 64#usize := by
      apply UScalar.eq_of_val_eq
      simpa [Slice.len, vsd] using hlen_buf
    simp only [core.array.TryFromSharedArraySlice.try_from, hlen_sd, ↓reduceDIte, Result.ok.injEq] at htry
    subst view
    simp only [core.result.Result.map_err, Result.ok.injEq, core.result.Result.Ok.injEq] at hmap_err
    subst table
    simpa using vsd
  -- Gather masked coins and OOD points.
  have hmasked := source_masked_coins (D := D) h inputs src ord uniq ok success leaves
  have hood := source_ood_onCircle (D := D) ord uniq ok valid ab success leaves
  have halpha_c : ∀ i < 10, ∃ q, r.p.point_alpha.val[i]? = some q ∧ CanonF q := fun i hi => by
    obtain ⟨q, hq, cq, _⟩ := hmasked ⟨i, hi⟩; exact ⟨q, hq, cq⟩
  let ood := points D m att.w
  let ts : Fin 3 → F := fun k => match k.val with | 0 => ood.1 | 1 => ood.2.1 | _ => ood.2.2
  obtain ⟨w_new, ew_new, _, hwf_new, hpts_new⟩ :=
    point_weights_new_refines hres60 r.p.point_alpha r.p.z ts halpha_c hood
  rw [hnew, Result.ok.injEq, core.result.Result.Ok.injEq] at ew_new
  subst w_new
  -- Match `rVal` to `v.qs` and `a.w .finalRounds`.
  let rVal : ℕ → F := fun i => if hi : i < 6 then (att.w .finalRounds : Fin 6 → F) ⟨i, hi⟩ else 0
  have hr_match : ∀ i < 6, ∃ x, v.qs.val[i]? = some x ∧ CanonF x ∧ absF x = rVal i := by
    intro i hi
    obtain ⟨x, hx, cx⟩ := cqs i hi
    refine ⟨x, hx, cx, ?_⟩
    simp only [rVal, dite_eq_left hi]
    rw [coins.finalRounds pre mid order fin v lrun ⟨i, hi⟩]
    unfold atCoin
    have hlt : i < v.qs.val.length := by rw [v.qs.property]; exact hi
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hx
    rw [hx]
  have hr_get : ∀ i < 6, (v.qs.val[i]?.map absF).getD 0 = rVal i := by
    intro i hi; obtain ⟨x, hx, _, vx⟩ := hr_match i hi; rw [hx, Option.map_some, Option.getD_some, vx]
  have htab_eq : ∀ t < 64, ∃ q, table.val[t]? = some q ∧ CanonF q ∧ absF q = eqProd rVal 6 t := by
    intro t ht
    obtain ⟨q, hq, cq, vq⟩ := hbuf_eq t ht
    refine ⟨q, by rw [htable_val]; exact hq, cq, ?_⟩
    rw [vq]; exact eqProd_congr hr_get (fun _ _ => rfl)
  have hdig_eq : ∀ d < 3, ∃ arr, digits.val[d]? = some arr ∧
      ∀ c < 4, ∃ q, arr.val[c]? = some q ∧ CanonF q ∧ absF q = digitWeight rVal d c := by
    intro d hd
    obtain ⟨arr, harr, hc⟩ := hdig d hd
    refine ⟨arr, harr, fun c hc_lt => ?_⟩
    obtain ⟨q, hq, cq, vq⟩ := hc c hc_lt
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]; unfold digitWeight; dsimp only
    rw [hr_get (2 * d) (by omega), hr_get (2 * d + 1) (by omega)]
  have hpts_x : (fun i : Fin 10 => absF (r.p.point_alpha.val[i.val]?.getD Quintic.ZERO)) = att.w .masked := by
    funext i; obtain ⟨q, hq, _, vq⟩ := hmasked i; rw [hq, Option.getD_some, vq]
  have hpts_new' : ∀ j : Fin 3, ∃ pt, weights_w.points.val[j.val]? = some pt ∧
      ∀ i : Fin 10, ∃ q, pt.val[i.val]? = some q ∧ CanonF q ∧
        absF q = V2.ZK.Concrete.shifted ⟨att.w .masked, 0, 0, 0, 0, 0, 0⟩ j.val i := by
    simpa only [hpts_x] using hpts_new
  obtain ⟨out, eout, cout, vout⟩ :=
    at_table_g_refines hMapF weights_w r.p.alpha r.p.kappa v.qs table digits
      ⟨att.w .masked, 0, 0, 0, 0, 0, 0⟩ ts rVal r.u r.v src.pair
      (src.coins.2.2.1 r.u (by rw [src.pair]; simp))
      (src.coins.2.2.1 r.v (by rw [src.pair]; simp))
      src.coins.1
      hr_match htab_eq hdig_eq hwf_new hpts_new'
  rw [hat, Result.ok.injEq] at eout
  subst out
  refine ⟨cout, ?_⟩
  show Cube.evaluate 6 (IOP.folded D (Payment.Pin3.completeAir pay.toStatement D) m att.w) (lastPoint D m att.w) = absG v.a
  rw [cube_evaluate_folded_eq hEmb hCircle pay att.w, vout]
  have hu_eq : (att.w .fold₀ : G) = absG r.u := coins.fold₀
  have hv_eq : (att.w .fold₁ : G) = absG r.v := coins.fold₁
  have hk_eq : att.w .kappa = absF r.p.kappa := coins.kappa
  rw [hu_eq, hv_eq, hk_eq]

#print axioms at_table_g_refines
#print axioms cube_evaluate_folded_eq
#print axioms source_folded_weight
end
end V2.Refine.OnlineProof
