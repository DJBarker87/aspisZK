import LaneValsRefine

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

abbrev Row9 := Array U64 9#usize

def eval9 (a : Row9) : F :=
  ∑ d : Fin 9, algebraMap M F ((a.val[d.val]?.getD 0#u64).val : M) *
    (AdjoinRoot.root V2.Sound.quintic) ^ d.val

theorem ext_col_reduce9_eq (a : Array U64 9#usize)
    (hb : ∀ d < 9, (a.val[d]?.getD 0#u64).val ≤ 5 * p) :
    let c (d : ℕ) := a.val[d]?.getD 0#u64
    let r0 := U64.wrapping_add (c 0) (U64.wrapping_mul 6#u64 (c 5))
    let r1 := U64.wrapping_add (U64.wrapping_add (c 1) (c 5)) (U64.wrapping_mul 6#u64 (c 6))
    let r2 := U64.wrapping_add (U64.wrapping_add (c 2) (c 6)) (U64.wrapping_mul 6#u64 (c 7))
    let r3 := U64.wrapping_add (U64.wrapping_add (c 3) (c 7)) (U64.wrapping_mul 6#u64 (c 8))
    let r4 := U64.wrapping_add (c 4) (c 8)
    ∃ z0 z1 z2 z3 z4,
      red1 r0 = Result.ok z0 ∧ red1 r1 = Result.ok z1 ∧ red1 r2 = Result.ok z2 ∧
      red1 r3 = Result.ok z3 ∧ red1 r4 = Result.ok z4 ∧
      CanonF (five z0 z1 z2 z3 z4) ∧
      absF (five z0 z1 z2 z3 z4) = eval9 a := by
  intro c r0 r1 r2 r3 r4
  have hc : ∀ d < 9, (c d).val ≤ 5 * p := hb
  have hp : p = 2147483647 := rfl
  have hm5 : (U64.wrapping_mul 6#u64 (c 5)).val = 6 * (c 5).val := by
    rw [u64_wrap_mul_val 6#u64 (c 5) (by have := hc 5 (by omega); simp only [UScalar.ofNatCore_val_eq]; omega)]
    simp only [UScalar.ofNatCore_val_eq]
  have hm6 : (U64.wrapping_mul 6#u64 (c 6)).val = 6 * (c 6).val := by
    rw [u64_wrap_mul_val 6#u64 (c 6) (by have := hc 6 (by omega); simp only [UScalar.ofNatCore_val_eq]; omega)]
    simp only [UScalar.ofNatCore_val_eq]
  have hm7 : (U64.wrapping_mul 6#u64 (c 7)).val = 6 * (c 7).val := by
    rw [u64_wrap_mul_val 6#u64 (c 7) (by have := hc 7 (by omega); simp only [UScalar.ofNatCore_val_eq]; omega)]
    simp only [UScalar.ofNatCore_val_eq]
  have hm8 : (U64.wrapping_mul 6#u64 (c 8)).val = 6 * (c 8).val := by
    rw [u64_wrap_mul_val 6#u64 (c 8) (by have := hc 8 (by omega); simp only [UScalar.ofNatCore_val_eq]; omega)]
    simp only [UScalar.ofNatCore_val_eq]
  have hr0 : r0.val = (c 0).val + 6 * (c 5).val := by
    rw [u64_wrap_add_val _ _ (by have := hc 0 (by omega); have := hc 5 (by omega); omega), hm5]
  have hr1a : (U64.wrapping_add (c 1) (c 5)).val = (c 1).val + (c 5).val :=
    u64_wrap_add_val _ _ (by have := hc 1 (by omega); have := hc 5 (by omega); omega)
  have hr1 : r1.val = (c 1).val + (c 5).val + 6 * (c 6).val := by
    rw [u64_wrap_add_val _ _ (by have := hc 1 (by omega); have := hc 5 (by omega); have := hc 6 (by omega); omega), hr1a, hm6]
  have hr2a : (U64.wrapping_add (c 2) (c 6)).val = (c 2).val + (c 6).val :=
    u64_wrap_add_val _ _ (by have := hc 2 (by omega); have := hc 6 (by omega); omega)
  have hr2 : r2.val = (c 2).val + (c 6).val + 6 * (c 7).val := by
    rw [u64_wrap_add_val _ _ (by have := hc 2 (by omega); have := hc 6 (by omega); have := hc 7 (by omega); omega), hr2a, hm7]
  have hr3a : (U64.wrapping_add (c 3) (c 7)).val = (c 3).val + (c 7).val :=
    u64_wrap_add_val _ _ (by have := hc 3 (by omega); have := hc 7 (by omega); omega)
  have hr3 : r3.val = (c 3).val + (c 7).val + 6 * (c 8).val := by
    rw [u64_wrap_add_val _ _ (by have := hc 3 (by omega); have := hc 7 (by omega); have := hc 8 (by omega); omega), hr3a, hm8]
  have hr4 : r4.val = (c 4).val + (c 8).val :=
    u64_wrap_add_val _ _ (by have := hc 4 (by omega); have := hc 8 (by omega); omega)
  obtain ⟨z0, ez0, cz0, vz0⟩ := red1_refines r0 (by have := hc 0 (by omega); have := hc 5 (by omega); omega)
  obtain ⟨z1, ez1, cz1, vz1⟩ := red1_refines r1 (by have := hc 1 (by omega); have := hc 5 (by omega); have := hc 6 (by omega); omega)
  obtain ⟨z2, ez2, cz2, vz2⟩ := red1_refines r2 (by have := hc 2 (by omega); have := hc 6 (by omega); have := hc 7 (by omega); omega)
  obtain ⟨z3, ez3, cz3, vz3⟩ := red1_refines r3 (by have := hc 3 (by omega); have := hc 7 (by omega); have := hc 8 (by omega); omega)
  obtain ⟨z4, ez4, cz4, vz4⟩ := red1_refines r4 (by have := hc 4 (by omega); have := hc 8 (by omega); omega)
  refine ⟨z0, z1, z2, z3, z4, ez0, ez1, ez2, ez3, ez4, ⟨cz0, cz1, cz2, cz3, cz4⟩, ?_⟩
  have h5 : (AdjoinRoot.root V2.Sound.quintic) ^ 5 = AdjoinRoot.root V2.Sound.quintic + 6 := root5
  have h6 : (AdjoinRoot.root V2.Sound.quintic) ^ 6 =
      (AdjoinRoot.root V2.Sound.quintic) ^ 2 + 6 * AdjoinRoot.root V2.Sound.quintic := by
    rw [pow_succ, h5]; ring
  have h7 : (AdjoinRoot.root V2.Sound.quintic) ^ 7 =
      (AdjoinRoot.root V2.Sound.quintic) ^ 3 + 6 * (AdjoinRoot.root V2.Sound.quintic) ^ 2 := by
    rw [pow_succ, h6]; ring
  have h8 : (AdjoinRoot.root V2.Sound.quintic) ^ 8 =
      (AdjoinRoot.root V2.Sound.quintic) ^ 4 + 6 * (AdjoinRoot.root V2.Sound.quintic) ^ 3 := by
    rw [pow_succ, h7]; ring
  have hfive : absF (five z0 z1 z2 z3 z4) =
      eval5 (r0.val : M) (r1.val : M) (r2.val : M) (r3.val : M) (r4.val : M) := by
    simp [absF, five, limb, vz0, vz1, vz2, vz3, vz4]
  rw [hfive]
  simp only [hr0, hr1, hr2, hr3, hr4, eval5, eval9, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, add_zero,
    h5, h6, h7, h8, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_add, map_mul, map_ofNat, c]
  ring

theorem ext_col_loop0_inner_refines (mIdx : Usize) (hm : mIdx.val < 5)
    (v : Array Quintic 4#usize) (hv : ∀ k < 4, ∃ q, v.val[k]? = some q ∧ CanonF q) :
    ∀ rem (k : Usize) (c : Array (Array U64 9#usize) 4#usize) (n : ℕ),
      k.val + rem = 4 → n < 5 →
      (∀ j < 4, ∃ cj, c.val[j]? = some cj ∧ ∀ d < 9,
        (cj.val[d]?.getD 0#u64).val ≤ (if j < k.val then n + 1 else n) * p) →
      ∃ c', ext_col_vals_f_loop0_loop0 c mIdx v k = Result.ok c' ∧
        (∀ j < 4, ∃ cj', c'.val[j]? = some cj' ∧ ∀ d < 9,
          (cj'.val[d]?.getD 0#u64).val ≤ (n + 1) * p) ∧
        (∀ j < k.val, c'.val[j]? = c.val[j]?) ∧
        (∀ j, k.val ≤ j → j < 4 → ∃ cj cj' qj,
          c.val[j]? = some cj ∧ c'.val[j]? = some cj' ∧ v.val[j]? = some qj ∧
          eval9 cj' = eval9 cj + absF qj * (AdjoinRoot.root V2.Sound.quintic) ^ mIdx.val) := by
  intro rem
  induction rem with
  | zero =>
    intro k c n hkr hn hcb
    have hge : ¬ k < 4#usize := by change ¬ k.val < 4; omega
    unfold ext_col_vals_f_loop0_loop0
    rw [loop]
    simp only [ext_col_vals_f_loop0_loop0.body, hge, ↓reduceIte, bind_ok]
    refine ⟨c, rfl, ?_, fun _ _ => rfl, fun j h1 h2 => by omega⟩
    intro j hj
    obtain ⟨cj, hcj, hbd⟩ := hcb j hj
    refine ⟨cj, hcj, fun d hd => ?_⟩
    simpa [show j < k.val by omega] using hbd d hd
  | succ rem ih =>
    intro k c n hkr hn hcb
    have hlt : k.val < 4 := by omega
    have hlt' : k < 4#usize := hlt
    have hsz : 9 < UScalar.size .Usize := by
      simpa [UScalar.ofNatCore_val_eq] using UScalar.hSize 9#usize
    have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [usize_wrap_add_eq k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    obtain ⟨qk, hqk, cqk⟩ := hv k.val hlt
    have hqk_idx := array_index_of_getElem? v k hqk
    obtain ⟨ck, hck, hck_b⟩ := hcb k.val hlt
    have hck_b' : ∀ d < 9, (ck.val[d]?.getD 0#u64).val ≤ n * p := by
      intro d hd; simpa [Nat.lt_irrefl] using hck_b d hd
    have hnp : n * p ≤ 4 * p := Nat.mul_le_mul_right p (by omega)
    have hadd_p : ∀ a b, a ≤ n * p → b < p → a + b ≤ (n + 1) * p := by
      intro a b ha hb; rw [Nat.succ_mul]; omega
    have hle_p : ∀ a, a ≤ n * p → a ≤ (n + 1) * p := by
      intro a ha; rw [Nat.succ_mul]; omega
    have hm1 : (Usize.wrapping_add mIdx 1#usize).val = mIdx.val + 1 := by
      rw [usize_wrap_add_eq mIdx 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have hm2 : (Usize.wrapping_add mIdx 2#usize).val = mIdx.val + 2 := by
      rw [usize_wrap_add_eq mIdx 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have hm3 : (Usize.wrapping_add mIdx 3#usize).val = mIdx.val + 3 := by
      rw [usize_wrap_add_eq mIdx 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have hm4 : (Usize.wrapping_add mIdx 4#usize).val = mIdx.val + 4 := by
      rw [usize_wrap_add_eq mIdx 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have hck_idx := array_index_of_getElem? c k hck
    have hget_ck : ∀ d < 9, ∃ x, ck.val[d]? = some x ∧ x.val ≤ n * p := by
      intro d hd
      have hdl : d < ck.val.length := by rw [ck.property]; exact hd
      refine ⟨ck.val[d], List.getElem?_eq_getElem hdl, ?_⟩
      simpa [List.getElem?_eq_getElem hdl] using hck_b' d hd
    obtain ⟨x0, hx0, bx0⟩ := hget_ck mIdx.val (by omega)
    obtain ⟨x1, hx1, bx1⟩ := hget_ck (mIdx.val + 1) (by omega)
    obtain ⟨x2, hx2, bx2⟩ := hget_ck (mIdx.val + 2) (by omega)
    obtain ⟨x3, hx3, bx3⟩ := hget_ck (mIdx.val + 3) (by omega)
    obtain ⟨x4, hx4, bx4⟩ := hget_ck (mIdx.val + 4) (by omega)
    let y0 := U64.wrapping_add x0 (UScalar.cast .U64 (limb qk 0))
    let y1 := U64.wrapping_add x1 (UScalar.cast .U64 (limb qk 1))
    let y2 := U64.wrapping_add x2 (UScalar.cast .U64 (limb qk 2))
    let y3 := U64.wrapping_add x3 (UScalar.cast .U64 (limb qk 3))
    let y4 := U64.wrapping_add x4 (UScalar.cast .U64 (limb qk 4))
    have hp : p = 2147483647 := rfl
    have hy0 : y0.val = x0.val + (limb qk 0).val := by
      rw [u64_wrap_add_val, cast_u64_u32_val]; rw [cast_u64_u32_val]; have := cqk.1; unfold CanonM31 at this; omega
    have hy1 : y1.val = x1.val + (limb qk 1).val := by
      rw [u64_wrap_add_val, cast_u64_u32_val]; rw [cast_u64_u32_val]; have := cqk.2.1; unfold CanonM31 at this; omega
    have hy2 : y2.val = x2.val + (limb qk 2).val := by
      rw [u64_wrap_add_val, cast_u64_u32_val]; rw [cast_u64_u32_val]; have := cqk.2.2.1; unfold CanonM31 at this; omega
    have hy3 : y3.val = x3.val + (limb qk 3).val := by
      rw [u64_wrap_add_val, cast_u64_u32_val]; rw [cast_u64_u32_val]; have := cqk.2.2.2.1; unfold CanonM31 at this; omega
    have hy4 : y4.val = x4.val + (limb qk 4).val := by
      rw [u64_wrap_add_val, cast_u64_u32_val]; rw [cast_u64_u32_val]; have := cqk.2.2.2.2; unfold CanonM31 at this; omega
    obtain ⟨_, back0, him0, hck0, hb0⟩ := array_index_mut_ok c k hlt
    have heq0 : _ = ck := Option.some.inj (hck0.symm.trans hck)
    obtain ⟨a0, ea0, ha0_eq, ha0_ne⟩ := array_update_ok ck mIdx y0 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    let c1 := back0 a0
    obtain ⟨_, back1, him1, hck1, hb1⟩ := array_index_mut_ok c1 k hlt
    have hc1_k : c1.val[k.val]? = some a0 := (hb0 a0).1
    have ha0_1 : a0.val[(Usize.wrapping_add mIdx 1#usize).val]? = some x1 := by
      rw [ha0_ne _ (by omega), hm1, hx1]
    obtain ⟨a1, ea1, ha1_eq, ha1_ne⟩ := array_update_ok a0 (Usize.wrapping_add mIdx 1#usize) y1 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    let c2 := back1 a1
    obtain ⟨_, back2, him2, hck2, hb2⟩ := array_index_mut_ok c2 k hlt
    have hc2_k : c2.val[k.val]? = some a1 := (hb1 a1).1
    have ha1_2 : a1.val[(Usize.wrapping_add mIdx 2#usize).val]? = some x2 := by
      rw [ha1_ne _ (by omega), ha0_ne _ (by omega), hm2, hx2]
    obtain ⟨a2, ea2, ha2_eq, ha2_ne⟩ := array_update_ok a1 (Usize.wrapping_add mIdx 2#usize) y2 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    let c3 := back2 a2
    obtain ⟨_, back3, him3, hck3, hb3⟩ := array_index_mut_ok c3 k hlt
    have hc3_k : c3.val[k.val]? = some a2 := (hb2 a2).1
    have ha2_3 : a2.val[(Usize.wrapping_add mIdx 3#usize).val]? = some x3 := by
      rw [ha2_ne _ (by omega), ha1_ne _ (by omega), ha0_ne _ (by omega), hm3, hx3]
    obtain ⟨a3, ea3, ha3_eq, ha3_ne⟩ := array_update_ok a2 (Usize.wrapping_add mIdx 3#usize) y3 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    let c4 := back3 a3
    obtain ⟨_, back4, him4, hck4, hb4⟩ := array_index_mut_ok c4 k hlt
    have hc4_k : c4.val[k.val]? = some a3 := (hb3 a3).1
    have ha3_4 : a3.val[(Usize.wrapping_add mIdx 4#usize).val]? = some x4 := by
      rw [ha3_ne _ (by omega), ha2_ne _ (by omega), ha1_ne _ (by omega), ha0_ne _ (by omega), hm4, hx4]
    obtain ⟨a4, ea4, ha4_eq, ha4_ne⟩ := array_update_ok a3 (Usize.wrapping_add mIdx 4#usize) y4 (by simp only [UScalar.ofNatCore_val_eq]; omega)
    let c5 := back4 a4
    have hc5_k : c5.val[k.val]? = some a4 := (hb4 a4).1
    have hc5_ne : ∀ j, j ≠ k.val → c5.val[j]? = c.val[j]? := by
      intro j hj
      rw [(hb4 a4).2 j hj, (hb3 a3).2 j hj, (hb2 a2).2 j hj, (hb1 a1).2 j hj, (hb0 a0).2 j hj]
    have ha4_d : ∀ d < 9,
        a4.val[d]? =
          if d = mIdx.val then some y0
          else if d = mIdx.val + 1 then some y1
          else if d = mIdx.val + 2 then some y2
          else if d = mIdx.val + 3 then some y3
          else if d = mIdx.val + 4 then some y4
          else ck.val[d]? := by
      intro d hd
      by_cases h0 : d = mIdx.val
      · subst h0
        simp only [↓reduceIte]
        rw [ha4_ne _ (by omega), ha3_ne _ (by omega), ha2_ne _ (by omega), ha1_ne _ (by omega), ha0_eq]
      · by_cases h1 : d = mIdx.val + 1
        · subst h1
          simp only [h0, ↓reduceIte]
          rw [ha4_ne _ (by omega), ha3_ne _ (by omega), ha2_ne _ (by omega), ← hm1, ha1_eq]
        · by_cases h2 : d = mIdx.val + 2
          · subst h2
            simp only [h0, h1, ↓reduceIte]
            rw [ha4_ne _ (by omega), ha3_ne _ (by omega), ← hm2, ha2_eq]
          · by_cases h3 : d = mIdx.val + 3
            · subst h3
              simp only [h0, h1, h2, ↓reduceIte]
              rw [ha4_ne _ (by omega), ← hm3, ha3_eq]
            · by_cases h4 : d = mIdx.val + 4
              · subst h4
                simp only [h0, h1, h2, h3, ↓reduceIte]
                rw [← hm4, ha4_eq]
              · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
                rw [ha4_ne _ (by omega), ha3_ne _ (by omega), ha2_ne _ (by omega),
                  ha1_ne _ (by omega), ha0_ne _ (by omega)]
    have heval_a4 : eval9 a4 = eval9 ck + absF qk * (AdjoinRoot.root V2.Sound.quintic) ^ mIdx.val := by
      have hterm : ∀ d : Fin 9,
          algebraMap M F ((a4.val[d.val]?.getD 0#u64).val : M) *
            (AdjoinRoot.root V2.Sound.quintic) ^ d.val =
          algebraMap M F ((ck.val[d.val]?.getD 0#u64).val : M) *
            (AdjoinRoot.root V2.Sound.quintic) ^ d.val +
          (if d.val = mIdx.val then algebraMap M F ((limb qk 0).val : M) * (AdjoinRoot.root V2.Sound.quintic) ^ mIdx.val else 0) +
          (if d.val = mIdx.val + 1 then algebraMap M F ((limb qk 1).val : M) * (AdjoinRoot.root V2.Sound.quintic) ^ (mIdx.val + 1) else 0) +
          (if d.val = mIdx.val + 2 then algebraMap M F ((limb qk 2).val : M) * (AdjoinRoot.root V2.Sound.quintic) ^ (mIdx.val + 2) else 0) +
          (if d.val = mIdx.val + 3 then algebraMap M F ((limb qk 3).val : M) * (AdjoinRoot.root V2.Sound.quintic) ^ (mIdx.val + 3) else 0) +
          (if d.val = mIdx.val + 4 then algebraMap M F ((limb qk 4).val : M) * (AdjoinRoot.root V2.Sound.quintic) ^ (mIdx.val + 4) else 0) := by
        intro d
        rw [ha4_d d.val d.isLt]
        by_cases h0 : d.val = mIdx.val
        · simp [h0, hx0, hy0, Nat.cast_add, map_add, add_mul]
        · by_cases h1 : d.val = mIdx.val + 1
          · simp [h0, h1, hx1, hy1, Nat.cast_add, map_add, add_mul]
          · by_cases h2 : d.val = mIdx.val + 2
            · simp [h0, h1, h2, hx2, hy2, Nat.cast_add, map_add, add_mul]
            · by_cases h3 : d.val = mIdx.val + 3
              · simp [h0, h1, h2, h3, hx3, hy3, Nat.cast_add, map_add, add_mul]
              · by_cases h4 : d.val = mIdx.val + 4
                · simp [h0, h1, h2, h3, h4, hx4, hy4, Nat.cast_add, map_add, add_mul]
                · simp [h0, h1, h2, h3, h4]
      unfold eval9
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsingle : ∀ (idx : ℕ) (hidx : idx < 9) (val : F),
          (∑ d : Fin 9, if d.val = idx then val else 0) = val := by
        intro idx hidx val
        rw [Finset.sum_eq_single ⟨idx, hidx⟩]
        · simp
        · intro b _ hb; simp [show b.val ≠ idx from fun h => hb (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle mIdx.val (by omega), hsingle (mIdx.val + 1) (by omega),
        hsingle (mIdx.val + 2) (by omega), hsingle (mIdx.val + 3) (by omega),
        hsingle (mIdx.val + 4) (by omega)]
      simp only [absF, eval5, absM31, pow_add, pow_one]
      ring
    have hcb' : ∀ j < 4, ∃ cj, c5.val[j]? = some cj ∧ ∀ d < 9,
        (cj.val[d]?.getD 0#u64).val ≤ (if j < (Usize.wrapping_add k 1#usize).val then n + 1 else n) * p := by
      intro j hj
      by_cases hjk : j = k.val
      · subst hjk
        refine ⟨a4, hc5_k, fun d hd => ?_⟩
        rw [if_pos (by omega), ha4_d d hd]
        by_cases h0 : d = mIdx.val
        · rw [if_pos h0]; simp only [Option.getD_some, hy0]; exact hadd_p _ _ bx0 cqk.1
        · rw [if_neg h0]
          by_cases h1 : d = mIdx.val + 1
          · rw [if_pos h1]; simp only [Option.getD_some, hy1]; exact hadd_p _ _ bx1 cqk.2.1
          · rw [if_neg h1]
            by_cases h2 : d = mIdx.val + 2
            · rw [if_pos h2]; simp only [Option.getD_some, hy2]; exact hadd_p _ _ bx2 cqk.2.2.1
            · rw [if_neg h2]
              by_cases h3 : d = mIdx.val + 3
              · rw [if_pos h3]; simp only [Option.getD_some, hy3]; exact hadd_p _ _ bx3 cqk.2.2.2.1
              · rw [if_neg h3]
                by_cases h4 : d = mIdx.val + 4
                · rw [if_pos h4]; simp only [Option.getD_some, hy4]; exact hadd_p _ _ bx4 cqk.2.2.2.2
                · rw [if_neg h4]; exact hle_p _ (hck_b' d hd)
      · obtain ⟨cj, hcj, hbd⟩ := hcb j hj
        refine ⟨cj, by rw [hc5_ne j hjk, hcj], fun d hd => ?_⟩
        by_cases hltj : j < k.val
        · rw [if_pos (by omega)]; simpa [hltj] using hbd d hd
        · rw [if_neg (by omega)]; simpa [hltj] using hbd d hd
    obtain ⟨c', hrec, hcbFin, hltFin, hgeFin⟩ := ih (Usize.wrapping_add k 1#usize) c5 n (by omega) hn hcb'
    have hbody : ext_col_vals_f_loop0_loop0.body mIdx v c k =
        Result.ok (ControlFlow.cont (c5, Usize.wrapping_add k 1#usize)) := by
      simp only [ext_col_vals_f_loop0_loop0.body, hlt', ↓reduceIte, hqk_idx, idx0, idx1, idx2,
        idx3, idx4, hck_idx, array_index_of_getElem? ck mIdx hx0,
        him0, heq0, ea0, array_index_of_getElem? c1 k hc1_k,
        array_index_of_getElem? a0 (Usize.wrapping_add mIdx 1#usize) ha0_1,
        him1, Option.some.inj (hck1.symm.trans hc1_k), ea1,
        array_index_of_getElem? c2 k hc2_k,
        array_index_of_getElem? a1 (Usize.wrapping_add mIdx 2#usize) ha1_2,
        him2, Option.some.inj (hck2.symm.trans hc2_k), ea2,
        array_index_of_getElem? c3 k hc3_k,
        array_index_of_getElem? a2 (Usize.wrapping_add mIdx 3#usize) ha2_3,
        him3, Option.some.inj (hck3.symm.trans hc3_k), ea3,
        array_index_of_getElem? c4 k hc4_k,
        array_index_of_getElem? a3 (Usize.wrapping_add mIdx 4#usize) ha3_4,
        him4, Option.some.inj (hck4.symm.trans hc4_k), ea4,
        Aeneas.Std.uncurry, bind_ok, bind_lift, c1, c2, c3, c4, c5, y0, y1, y2, y3, y4]
    refine ⟨c', ?_, hcbFin, ?_, ?_⟩
    · unfold ext_col_vals_f_loop0_loop0
      rw [loop]
      simp only [hbody, bind_ok]
      exact hrec
    · intro j hj
      rw [hltFin j (by omega), hc5_ne j (by omega)]
    · intro j hj1 hj2
      by_cases hjk : j = k.val
      · subst hjk
        refine ⟨ck, a4, qk, hck, ?_, hqk, heval_a4⟩
        rw [hltFin k.val (by omega), hc5_k]
      · obtain ⟨cj, cj', qj, h1, h2, h3, h4⟩ := hgeFin j (by omega) hj2
        rw [hc5_ne j hjk] at h1
        exact ⟨cj, cj', qj, h1, h2, h3, h4⟩

theorem ext_col_loop0_refines (STRIDE : Usize) (openings : Slice U8) (baseAt : Usize)
    (circle : Array (Array Quintic 21#usize) 4#usize)
    (hlen : openings.val.length = 19488)
    (hbound : baseAt.val + 16 + 3 * STRIDE.val + 4 ≤ 928)
    (hcanon : ∀ m' < 5, ∀ i < 21, ∀ l < 4,
      Payload.word (bytes openings.val) (928 * i + (baseAt.val + 4 * m') + l * STRIDE.val) < p)
    (hcircle : ∀ k < 4, ∃ ck, circle.val[k]? = some ck ∧ ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q) :
    ∀ rem (mIdx : Usize) (c : Array (Array U64 9#usize) 4#usize),
      mIdx.val + rem = 5 →
      (∀ k < 4, ∃ ck, c.val[k]? = some ck ∧ ∀ d < 9, (ck.val[d]?.getD 0#u64).val ≤ mIdx.val * p) →
      ∃ c', ext_col_vals_f_loop0 STRIDE openings baseAt circle c mIdx = Result.ok c' ∧
        (∀ k < 4, ∃ ck', c'.val[k]? = some ck' ∧ ∀ d < 9, (ck'.val[d]?.getD 0#u64).val ≤ 5 * p) ∧
        (∀ k : Fin 4, ∃ ck ck' rowk,
          c.val[k.val]? = some ck ∧ c'.val[k.val]? = some ck' ∧ circle.val[k.val]? = some rowk ∧
          eval9 ck' = eval9 ck +
            ∑ j ∈ Finset.range rem,
              (∑ i : Fin 21,
                let off := 928 * i.val + (baseAt.val + 4 * (mIdx.val + j))
                let v0 : M := Payload.word (bytes openings.val) off
                let v1 : M := Payload.word (bytes openings.val) (off + STRIDE.val)
                let v2 : M := Payload.word (bytes openings.val) (off + 2 * STRIDE.val)
                let v3 : M := Payload.word (bytes openings.val) (off + 3 * STRIDE.val)
                match rowk.val[i.val]? with
                | some w => absF w * algebraMap M F (hadamardM k v0 v1 v2 v3)
                | none => 0) * (AdjoinRoot.root V2.Sound.quintic) ^ (mIdx.val + j)) := by
  intro rem
  induction rem with
  | zero =>
    intro mIdx c hm hcb
    have hge : ¬ mIdx < 5#usize := by change ¬ mIdx.val < 5; omega
    unfold ext_col_vals_f_loop0
    rw [loop]
    simp only [ext_col_vals_f_loop0.body, hge, ↓reduceIte, bind_ok]
    refine ⟨c, rfl, by simpa [show mIdx.val = 5 by omega] using hcb, ?_⟩
    intro k
    obtain ⟨ck, hck, _⟩ := hcb k.val k.isLt
    obtain ⟨rowk, hrowk, _⟩ := hcircle k.val k.isLt
    exact ⟨ck, ck, rowk, hck, hck, hrowk, by simp⟩
  | succ rem ih =>
    intro mIdx c hm hcb
    have hlt : mIdx.val < 5 := by omega
    have hlt' : mIdx < 5#usize := hlt
    have hsz : 928 < UScalar.size .Usize := by
      simpa [UScalar.ofNatCore_val_eq] using UScalar.hSize 928#usize
    let i4m := Usize.wrapping_mul 4#usize mIdx
    let atOff := Usize.wrapping_add baseAt i4m
    have hi4m : i4m.val = 4 * mIdx.val := by
      rw [usize_wrap_mul_eq 4#usize mIdx (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have hatOff : atOff.val = baseAt.val + 4 * mIdx.val := by
      rw [usize_wrap_add_eq baseAt i4m (by omega), hi4m]
    have hm1 : (Usize.wrapping_add mIdx 1#usize).val = mIdx.val + 1 := by
      rw [usize_wrap_add_eq mIdx 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    obtain ⟨v, ev, hv⟩ := lane_vals_f_refines STRIDE openings atOff circle hlen (by omega)
      (by intro i hi l hl; rw [hatOff]; exact hcanon mIdx.val hlt i hi l hl) hcircle
    have hv_c : ∀ k < 4, ∃ q, v.val[k]? = some q ∧ CanonF q := by
      intro k hk; obtain ⟨q, _, hq, _, cq, _⟩ := hv ⟨k, hk⟩; exact ⟨q, hq, cq⟩
    obtain ⟨c1, ec1, hcb1, _, hge1⟩ := ext_col_loop0_inner_refines mIdx hlt v hv_c 4 0#usize c mIdx.val
      (by decide) hlt (by intro j hj; simpa using hcb j hj)
    obtain ⟨c', hrec, hcbFin, hvalFin⟩ := ih (Usize.wrapping_add mIdx 1#usize) c1 (by omega)
      (by rw [hm1]; exact hcb1)
    have hbody : ext_col_vals_f_loop0.body STRIDE openings baseAt circle c mIdx =
        Result.ok (ControlFlow.cont (c1, Usize.wrapping_add mIdx 1#usize)) := by
      simp only [ext_col_vals_f_loop0.body, hlt', ↓reduceIte, bind_lift, ev, ec1, bind_ok, i4m, atOff]
    refine ⟨c', ?_, hcbFin, ?_⟩
    · unfold ext_col_vals_f_loop0
      rw [loop]
      simp only [hbody, bind_ok]
      exact hrec
    · intro k
      obtain ⟨ck, ck1, qk, hck, hck1, hqk, heval1⟩ := hge1 k.val (by simp) k.isLt
      obtain ⟨ck1', ck', rowk, hck1', hck', hrowk, heval2⟩ := hvalFin k
      have heq1 : ck1' = ck1 := Option.some.inj (hck1'.symm.trans hck1)
      subst heq1
      obtain ⟨qk', rowk', hqk', hrowk', _, vqk⟩ := hv k
      have hqeq : qk' = qk := Option.some.inj (hqk'.symm.trans hqk)
      have hreq : rowk' = rowk := Option.some.inj (hrowk'.symm.trans hrowk)
      subst qk' rowk'
      refine ⟨ck, ck', rowk, hck, hck', hrowk, ?_⟩
      rw [heval2, heval1, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hshift : (∑ j ∈ Finset.range rem,
          (∑ i : Fin 21,
            let off := 928 * i.val + (baseAt.val + 4 * ((Usize.wrapping_add mIdx 1#usize).val + j))
            let v0 : M := Payload.word (bytes openings.val) off
            let v1 : M := Payload.word (bytes openings.val) (off + STRIDE.val)
            let v2 : M := Payload.word (bytes openings.val) (off + 2 * STRIDE.val)
            let v3 : M := Payload.word (bytes openings.val) (off + 3 * STRIDE.val)
            match rowk.val[i.val]? with
            | some w => absF w * algebraMap M F (hadamardM k v0 v1 v2 v3)
            | none => 0) * (AdjoinRoot.root V2.Sound.quintic) ^ ((Usize.wrapping_add mIdx 1#usize).val + j)) =
          (∑ j ∈ Finset.range rem,
          (∑ i : Fin 21,
            let off := 928 * i.val + (baseAt.val + 4 * (mIdx.val + (j + 1)))
            let v0 : M := Payload.word (bytes openings.val) off
            let v1 : M := Payload.word (bytes openings.val) (off + STRIDE.val)
            let v2 : M := Payload.word (bytes openings.val) (off + 2 * STRIDE.val)
            let v3 : M := Payload.word (bytes openings.val) (off + 3 * STRIDE.val)
            match rowk.val[i.val]? with
            | some w => absF w * algebraMap M F (hadamardM k v0 v1 v2 v3)
            | none => 0) * (AdjoinRoot.root V2.Sound.quintic) ^ (mIdx.val + (j + 1))) := by
        apply Finset.sum_congr rfl; intro j _
        rw [show (Usize.wrapping_add mIdx 1#usize).val + j = mIdx.val + (j + 1) by omega]
      rw [hshift, vqk]
      simp only [hatOff]
      rw [add_assoc, add_comm (_ * (AdjoinRoot.root V2.Sound.quintic) ^ mIdx.val)]
      rfl

theorem ext_col_loop1_refines (c : Array Row9 4#usize)
    (hcb : ∀ k < 4, ∃ ck, c.val[k]? = some ck ∧ ∀ d < 9, (ck.val[d]?.getD 0#u64).val ≤ 5 * p) :
    ∀ rem (k : Usize) (out : Array Quintic 4#usize),
      k.val + rem = 4 →
      (∀ j < k.val, ∃ q cj, out.val[j]? = some q ∧ c.val[j]? = some cj ∧ CanonF q ∧ absF q = eval9 cj) →
      ∃ out', ext_col_vals_f_loop1 c out k = Result.ok out' ∧
        ∀ j < 4, ∃ q cj, out'.val[j]? = some q ∧ c.val[j]? = some cj ∧ CanonF q ∧ absF q = eval9 cj := by
  intro rem
  induction rem with
  | zero =>
    intro k out hkr hpre
    have hge : ¬ k < 4#usize := by change ¬ k.val < 4; omega
    unfold ext_col_vals_f_loop1
    rw [loop]
    simp only [ext_col_vals_f_loop1.body, hge, ↓reduceIte, bind_ok]
    exact ⟨out, rfl, by simpa [show k.val = 4 by omega] using hpre⟩
  | succ rem ih =>
    intro k out hkr hpre
    have hlt : k.val < 4 := by omega
    have hlt' : k < 4#usize := hlt
    have hsz : 4 < UScalar.size .Usize := by
      simpa [UScalar.ofNatCore_val_eq] using UScalar.hSize 4#usize
    have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [usize_wrap_add_eq k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    obtain ⟨ck, hck, hck_b⟩ := hcb k.val hlt
    have hck_idx := array_index_of_getElem? c k hck
    have hget : ∀ d : Usize, d.val < 9 → Array.index_usize ck d = Result.ok (ck.val[d.val]?.getD 0#u64) := by
      intro d hd
      have hdl : d.val < ck.val.length := by rw [ck.property]; exact hd
      simp [Array.index_usize, List.getElem?_eq_getElem hdl]
    obtain ⟨z0, z1, z2, z3, z4, ez0, ez1, ez2, ez3, ez4, cq, vq⟩ := ext_col_reduce9_eq ck hck_b
    let q := five z0 z1 z2 z3 z4
    obtain ⟨out1, eout1, hout1_eq, hout1_ne⟩ := array_update_ok out k q hlt
    have hpre' : ∀ j < (Usize.wrapping_add k 1#usize).val,
        ∃ q' cj, out1.val[j]? = some q' ∧ c.val[j]? = some cj ∧ CanonF q' ∧ absF q' = eval9 cj := by
      intro j hj
      by_cases hjk : j = k.val
      · subst hjk; exact ⟨q, ck, hout1_eq, hck, cq, vq⟩
      · obtain ⟨q', cj, hq', hcj, cq', vq'⟩ := hpre j (by omega)
        exact ⟨q', cj, by rw [hout1_ne j hjk, hq'], hcj, cq', vq'⟩
    obtain ⟨out', hrec, hfin⟩ := ih (Usize.wrapping_add k 1#usize) out1 (by omega) hpre'
    have hbody : ext_col_vals_f_loop1.body c out k =
        Result.ok (ControlFlow.cont (out1, Usize.wrapping_add k 1#usize)) := by
      have eout1' : Array.update out k (Array.make 5#usize [z0, z1, z2, z3, z4]) = Result.ok out1 := eout1
      simp only [ext_col_vals_f_loop1.body, hlt', ↓reduceIte, hck_idx,
        hget 0#usize (by decide), hget 1#usize (by decide), hget 2#usize (by decide),
        hget 3#usize (by decide), hget 4#usize (by decide), hget 5#usize (by decide),
        hget 6#usize (by decide), hget 7#usize (by decide), hget 8#usize (by decide),
        UScalar.ofNatCore_val_eq, ez0, ez1, ez2, ez3, ez4, eout1', bind_ok, bind_lift]
    refine ⟨out', ?_, hfin⟩
    unfold ext_col_vals_f_loop1
    rw [loop]
    simp only [hbody, bind_ok]
    exact hrec

def readExtAt (bs : Bytes) (off : ℕ) : F :=
  eval5 (Payload.word bs off : M) (Payload.word bs (off + 4) : M)
    (Payload.word bs (off + 8) : M) (Payload.word bs (off + 12) : M)
    (Payload.word bs (off + 16) : M)

theorem ext_col_vals_f_refines (STRIDE : Usize) (openings : Slice U8) (baseAt : Usize)
    (circle : Array (Array Quintic 21#usize) 4#usize)
    (hlen : openings.val.length = 19488)
    (hbound : baseAt.val + 16 + 3 * STRIDE.val + 4 ≤ 928)
    (hcanon : ∀ m' < 5, ∀ i < 21, ∀ l < 4,
      Payload.word (bytes openings.val) (928 * i + (baseAt.val + 4 * m') + l * STRIDE.val) < p)
    (hcircle : ∀ k < 4, ∃ ck, circle.val[k]? = some ck ∧ ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q) :
    ∃ out, ext_col_vals_f STRIDE openings baseAt circle = Result.ok out ∧
      ∀ k : Fin 4, ∃ q ck, out.val[k.val]? = some q ∧ circle.val[k.val]? = some ck ∧
        CanonF q ∧
        absF q = ∑ i : Fin 21,
          let base := 928 * i.val + baseAt.val
          let v0 := readExtAt (bytes openings.val) base
          let v1 := readExtAt (bytes openings.val) (base + STRIDE.val)
          let v2 := readExtAt (bytes openings.val) (base + 2 * STRIDE.val)
          let v3 := readExtAt (bytes openings.val) (base + 3 * STRIDE.val)
          match ck.val[i.val]? with
          | some w => absF w * hadamardF k v0 v1 v2 v3
          | none => 0 := by
  let c0 := Array.repeat 4#usize (Array.repeat 9#usize 0#u64)
  have hcb0 : ∀ k < 4, ∃ ck, c0.val[k]? = some ck ∧ ∀ d < 9, (ck.val[d]?.getD 0#u64).val ≤ (0#usize).val * p := by
    intro k hk
    refine ⟨Array.repeat 9#usize 0#u64, ?_, fun d hd => ?_⟩
    · interval_cases k <;> rfl
    · interval_cases d <;> decide
  obtain ⟨c1, ec1, hcb1, hval1⟩ := ext_col_loop0_refines STRIDE openings baseAt circle hlen hbound hcanon hcircle
    5 0#usize c0 (by decide) hcb0
  obtain ⟨out, eout, hout⟩ := ext_col_loop1_refines c1 hcb1 4 0#usize (Array.repeat 4#usize Quintic.ZERO)
    (by decide) (by intro j hj; simp at hj)
  refine ⟨out, by simp only [ext_col_vals_f, ec1, eout, bind_ok, c0], ?_⟩
  intro k
  obtain ⟨q, ck1, hq, hck1, cq, vq⟩ := hout k.val k.isLt
  obtain ⟨ck0, ck1', rowk, hck0, hck1', hrowk, heval⟩ := hval1 k
  have heq : ck1' = ck1 := Option.some.inj (hck1'.symm.trans hck1)
  subst heq
  refine ⟨q, rowk, hq, hrowk, cq, ?_⟩
  have hck0_eq : ck0 = Array.repeat 9#usize 0#u64 := by
    have hk := k.isLt
    have : c0.val[k.val]? = some (Array.repeat 9#usize 0#u64) := by interval_cases k.val <;> rfl
    exact Option.some.inj (hck0.symm.trans this)
  have hz0 : eval9 ck0 = 0 := by
    rw [hck0_eq]; unfold eval9
    apply Finset.sum_eq_zero; intro d _
    have : (Array.repeat 9#usize 0#u64).val[d.val]?.getD 0#u64 = 0#u64 := by
      have hd := d.isLt; interval_cases d.val <;> rfl
    rw [this]; simp
  rw [vq, heval, hz0, zero_add]
  simp only [Finset.sum_mul, zero_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  cases hw : rowk.val[i.val]? with
  | none => simp
  | some w =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      hadamardM_map_F, readExtAt, eval5]
    have hadd0 : ∀ a : ℕ, 928 * i.val + (baseAt.val + a) = 928 * i.val + baseAt.val + a := fun a => by omega
    have hadd1 : ∀ a b : ℕ, 928 * i.val + (baseAt.val + a) + b = 928 * i.val + baseAt.val + b + a := fun a b => by omega
    simp only [UScalar.ofNatCore_val_eq, Nat.zero_add, Nat.mul_zero, Nat.add_zero,
      show 4 * 1 = 4 by rfl, show 4 * 2 = 8 by rfl, show 4 * 3 = 12 by rfl, show 4 * 4 = 16 by rfl]
    simp only [hadd1, hadd0]
    fin_cases k <;> simp only [hadamardF] <;> ring

#print axioms ext_col_vals_f_refines
end
end V2.Refine.OnlineProof
