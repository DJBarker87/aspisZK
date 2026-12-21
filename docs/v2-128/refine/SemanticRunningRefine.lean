import FoldedWeightRefine
import PrepHorner
import LastRecord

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

/-! ### 1. Library boundary for `core.slice.Slice.as_chunks` (30-element chunks of 90) -/

/-- Library-semantics boundary for `core.slice.Slice.as_chunks 30#usize` on a 90-element slice
inside `read_state_f5_with_slices`. Discharged unconditionally under the standard
`FunsExternal.lean` library instantiation (`StdSemantics.chunk_rows`). -/
def SliceAsChunks : Prop :=
  ∀ s : Slice Quintic, s.val.length = 90 →
    ∃ (rows : Slice (Array Quintic 30#usize)) (rem : Slice Quintic),
      core.slice.Slice.as_chunks 30#usize s = Result.ok (rows, rem) ∧
      rem.val = [] ∧ rows.val.length = 3 ∧
      ∀ i : Fin 3, ∃ r : Array Quintic 30#usize,
        rows.val[i.val]? = some r ∧ r.val = (s.val.drop (30 * i.val)).take 30

/-! ### 2. Refining `wide_round_f5` against `IOP.Sequential.restore (sem ...)` -/

theorem wide_round_loop0_values (b : Slice U8) (len : b.val.length = 540)
    (hok : ∀ k < 27, groupOK b k) :
    ∀ (rem : ℕ) (i : Usize) (a : Coeffs27) (bad : U32) (s0 s1 s2 s3 s4 : U64),
      1 ≤ i.val → i.val + rem = 27 → clear31 bad →
      (∀ k < i.val, CanonF (wideCoeff a k) ∧ absF (wideCoeff a k) = readF (bytes b.val) k) →
      s0.val = 2 * (limb (wideCoeff a 0) 0).val + ∑ k ∈ Finset.Ico 1 i.val, (limb (wideCoeff a k) 0).val →
      s1.val = 2 * (limb (wideCoeff a 0) 1).val + ∑ k ∈ Finset.Ico 1 i.val, (limb (wideCoeff a k) 1).val →
      s2.val = 2 * (limb (wideCoeff a 0) 2).val + ∑ k ∈ Finset.Ico 1 i.val, (limb (wideCoeff a k) 2).val →
      s3.val = 2 * (limb (wideCoeff a 0) 3).val + ∑ k ∈ Finset.Ico 1 i.val, (limb (wideCoeff a k) 3).val →
      s4.val = 2 * (limb (wideCoeff a 0) 4).val + ∑ k ∈ Finset.Ico 1 i.val, (limb (wideCoeff a k) 4).val →
      ∃ c bad' x0 x1 x2 x3 x4,
        wide_round_f5_loop0 b a bad s0 s1 s2 s3 s4 i = Result.ok (c, bad', x0, x1, x2, x3, x4) ∧
        clear31 bad' ∧
        (∀ k < 27, CanonF (wideCoeff c k) ∧ absF (wideCoeff c k) = readF (bytes b.val) k) ∧
        x0.val = 2 * (limb (wideCoeff c 0) 0).val + ∑ k ∈ Finset.Ico 1 27, (limb (wideCoeff c k) 0).val ∧
        x1.val = 2 * (limb (wideCoeff c 0) 1).val + ∑ k ∈ Finset.Ico 1 27, (limb (wideCoeff c k) 1).val ∧
        x2.val = 2 * (limb (wideCoeff c 0) 2).val + ∑ k ∈ Finset.Ico 1 27, (limb (wideCoeff c k) 2).val ∧
        x3.val = 2 * (limb (wideCoeff c 0) 3).val + ∑ k ∈ Finset.Ico 1 27, (limb (wideCoeff c k) 3).val ∧
        x4.val = 2 * (limb (wideCoeff c 0) 4).val + ∑ k ∈ Finset.Ico 1 27, (limb (wideCoeff c k) 4).val := by
  intro rem
  induction rem with
  | zero =>
    intro i a bad s0 s1 s2 s3 s4 hi hsum hbad hpre hs0 hs1 hs2 hs3 hs4
    have hi27 : i.val = 27 := by omega
    have stop : ¬ i < 27#usize := show ¬ i.val < 27 by omega
    refine ⟨a, bad, s0, s1, s2, s3, s4, ?_, hbad, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold wide_round_f5_loop0
      rw [loop]
      simp only [wide_round_f5_loop0.body, stop, ↓reduceIte, bind_ok]
    · intro k hk; exact hpre k (by omega)
    · simpa [hi27] using hs0
    · simpa [hi27] using hs1
    · simpa [hi27] using hs2
    · simpa [hi27] using hs3
    · simpa [hi27] using hs4
  | succ rem ih =>
    intro i a bad s0 s1 s2 s3 s4 hi hsum hbad hpre hs0 hs1 hs2 hs3 hs4
    have hilt : i.val < 27 := by omega
    have h64 : UScalar.size .U64 = 18446744073709551616 := by rw [UScalar.size_def]; rfl
    have hS : 27 < UScalar.size .Usize := UScalar.hSize 27#usize
    obtain ⟨d, eread, hdok, vd⟩ := field_read b i (by omega)
    have cd : CanonF d := hdok.mpr (hok i.val hilt)
    have hupd : Array.update a i d = Result.ok (Aeneas.Std.Array.set a i d) := by
      simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem (by rw [a.property]; exact hilt)]
    let a' := Aeneas.Std.Array.set a i d
    have ha'_eq : ∀ k < 27, wideCoeff a' k = if k = i.val then d else wideCoeff a k := by
      intro k hk
      unfold wideCoeff a' Aeneas.Std.Array.set
      simp only [Array.from_val]
      by_cases hki : k = i.val
      · subst hki
        rw [ite_eq_left rfl, List.getElem?_set_self (by rw [a.property]; exact hilt), Option.getD_some]
      · rw [ite_eq_right hki, List.getElem?_set_ne (by omega)]
    have hsum_bound : ∀ (r : ℕ), r < 5 →
        2 * (limb (wideCoeff a 0) r).val + ∑ k ∈ Finset.Ico 1 i.val, (limb (wideCoeff a k) r).val +
          (limb d r).val < 18446744073709551616 := by
      intro r hr
      have h0 : (limb (wideCoeff a 0) r).val < p := by
        have := (hpre 0 (by omega)).1; exact (by rcases this with ⟨c0, c1, c2, c3, c4⟩; interval_cases r <;> assumption)
      have hd_r : (limb d r).val < p := by
        rcases cd with ⟨c0, c1, c2, c3, c4⟩; interval_cases r <;> assumption
      have hsum_le : ∑ k ∈ Finset.Ico 1 i.val, (limb (wideCoeff a k) r).val ≤ (i.val - 1) * p := by
        calc ∑ k ∈ Finset.Ico 1 i.val, (limb (wideCoeff a k) r).val
            ≤ ∑ _k ∈ Finset.Ico 1 i.val, p := Finset.sum_le_sum fun k hk => by
              have hkl : k < i.val := (Finset.mem_Ico.mp hk).2
              have ck := (hpre k hkl).1
              have : (limb (wideCoeff a k) r).val < p := by
                rcases ck with ⟨c0, c1, c2, c3, c4⟩; interval_cases r <;> assumption
              omega
          _ = (i.val - 1) * p := by simp [Nat.card_Ico]
      have hle25 : (i.val - 1) * p ≤ 25 * p := Nat.mul_le_mul_right p (by omega)
      have hp : p = 2147483647 := rfl
      omega
    have hadd_lane : ∀ (s : U64) (r : ℕ) (hr : r < 5),
        s.val = 2 * (limb (wideCoeff a 0) r).val + ∑ k ∈ Finset.Ico 1 i.val, (limb (wideCoeff a k) r).val →
        (U64.wrapping_add s (UScalar.cast .U64 (limb d r))).val =
          2 * (limb (wideCoeff a' 0) r).val + ∑ k ∈ Finset.Ico 1 (Usize.wrapping_add i 1#usize).val, (limb (wideCoeff a' k) r).val := by
      intro s r hr hs
      have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
      have h0eq : wideCoeff a' 0 = wideCoeff a 0 := by rw [ha'_eq 0 (by decide), ite_eq_right (by omega)]
      rw [hi1, h0eq, U64.wrapping_add_val_eq, U32.cast_U64_val_eq, h64, hs,
        Nat.mod_eq_of_lt (hsum_bound r hr)]
      rw [Finset.sum_Ico_succ_top hi, ha'_eq i.val hilt, ite_eq_left rfl, add_assoc]
      congr 2
      apply Finset.sum_congr rfl; intro k hk
      have hkl : k < i.val := (Finset.mem_Ico.mp hk).2
      rw [ha'_eq k (by omega), ite_eq_right (by omega)]
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hbad' : clear31 (bad ||| flagF d) := by
      rw [clear_or, clear_five]; exact ⟨hbad, cd⟩
    have hpre' : ∀ k < (Usize.wrapping_add i 1#usize).val,
        CanonF (wideCoeff a' k) ∧ absF (wideCoeff a' k) = readF (bytes b.val) k := by
      intro k hk
      rw [ha'_eq k (by omega)]
      by_cases hki : k = i.val
      · subst hki; rw [ite_eq_left rfl]; exact ⟨cd, vd⟩
      · rw [ite_eq_right hki]; exact hpre k (by omega)
    obtain ⟨c, bad', x0, x1, x2, x3, x4, erun, hclear', hvals', hx0, hx1, hx2, hx3, hx4⟩ :=
      ih (Usize.wrapping_add i 1#usize) a' (bad ||| flagF d)
        (U64.wrapping_add s0 (UScalar.cast .U64 (limb d 0)))
        (U64.wrapping_add s1 (UScalar.cast .U64 (limb d 1)))
        (U64.wrapping_add s2 (UScalar.cast .U64 (limb d 2)))
        (U64.wrapping_add s3 (UScalar.cast .U64 (limb d 3)))
        (U64.wrapping_add s4 (UScalar.cast .U64 (limb d 4)))
        (by omega) (by omega) hbad' hpre'
        (hadd_lane s0 0 (by decide) hs0) (hadd_lane s1 1 (by decide) hs1)
        (hadd_lane s2 2 (by decide) hs2) (hadd_lane s3 3 (by decide) hs3)
        (hadd_lane s4 4 (by decide) hs4)
    refine ⟨c, bad', x0, x1, x2, x3, x4, ?_, hclear', hvals', hx0, hx1, hx2, hx3, hx4⟩
    unfold wide_round_f5_loop0 at erun ⊢
    rw [loop]
    have hbody : wide_round_f5_loop0.body b a bad s0 s1 s2 s3 s4 i =
        Result.ok (ControlFlow.cont (a', bad ||| flagF d,
          U64.wrapping_add s0 (UScalar.cast .U64 (limb d 0)),
          U64.wrapping_add s1 (UScalar.cast .U64 (limb d 1)),
          U64.wrapping_add s2 (UScalar.cast .U64 (limb d 2)),
          U64.wrapping_add s3 (UScalar.cast .U64 (limb d 3)),
          U64.wrapping_add s4 (UScalar.cast .U64 (limb d 4)),
          Usize.wrapping_add i 1#usize)) := by
      simp only [wide_round_f5_loop0.body, show i < 27#usize from hilt, ↓reduceIte, eread, hupd,
        idx0, idx1, idx2, idx3, idx4, bind_lift, bind_ok]
      rfl
    simp only [hbody, bind_ok]
    exact erun

theorem wide_round_loop1_refines (running sums : Quintic) (cr : CanonF running) (cs : CanonF sums) :
    ∀ (rem : ℕ) (k : Usize) (c1 : Quintic),
      k.val + rem = 5 →
      (∀ j < k.val, CanonM31 (limb c1 j) ∧
        absM31 (limb c1 j) = absM31 (limb running j) - absM31 (limb sums j)) →
      ∃ out, wide_round_f5_loop1 running sums c1 k = Result.ok out ∧
        CanonF out ∧ absF out = absF running - absF sums := by
  intro rem
  induction rem with
  | zero =>
    intro k c1 hsum hpre
    have hk5 : k.val = 5 := by omega
    have stop : ¬ k < 5#usize := show ¬ k.val < 5 by omega
    have hc : CanonF c1 := ⟨(hpre 0 (by omega)).1, (hpre 1 (by omega)).1, (hpre 2 (by omega)).1,
      (hpre 3 (by omega)).1, (hpre 4 (by omega)).1⟩
    refine ⟨c1, ?_, hc, ?_⟩
    · unfold wide_round_f5_loop1
      rw [loop]
      simp only [wide_round_f5_loop1.body, stop, ↓reduceIte, bind_ok]
    · simp only [absF, eval5, (hpre 0 (by omega)).2, (hpre 1 (by omega)).2, (hpre 2 (by omega)).2,
        (hpre 3 (by omega)).2, (hpre 4 (by omega)).2, map_sub]
      ring
  | succ rem ih =>
    intro k c1 hsum hpre
    have hklt : k.val < 5 := by omega
    have hS : 5 < UScalar.size .Usize := UScalar.hSize 5#usize
    have h32 : UScalar.size .U32 = 4294967296 := by rw [UScalar.size_def]; rfl
    have hP : P_U32.val = p := by rw [P_U32]; rfl
    have hPval : p = 2147483647 := rfl
    have hrk : CanonM31 (limb running k.val) := by
      rcases cr with ⟨c0, c1, c2, c3, c4⟩; have := hklt; interval_cases h : k.val <;> simpa [h]
    have hsk : CanonM31 (limb sums k.val) := by
      rcases cs with ⟨c0, c1, c2, c3, c4⟩; have := hklt; interval_cases h : k.val <;> simpa [h]
    let x := limb running k.val
    let y := limb sums k.val
    have hidx_r : Array.index_usize running k = Result.ok x := by
      simp [Array.index_usize, x, limb, List.getElem?_eq_getElem (by rw [running.property]; exact hklt)]
    have hidx_s : Array.index_usize sums k = Result.ok y := by
      simp [Array.index_usize, y, limb, List.getElem?_eq_getElem (by rw [sums.property]; exact hklt)]
    let d : U32 := if x ≥ y then U32.wrapping_sub x y else U32.wrapping_sub (U32.wrapping_add x P_U32) y
    have hxlt : x.val < p := hrk
    have hylt : y.val < p := hsk
    have hcd : CanonM31 d ∧ absM31 d = absM31 x - absM31 y := by
      dsimp only [d]
      by_cases hge : x ≥ y
      · have hge' : y.val ≤ x.val := hge
        rw [ite_eq_left hge]
        have hsub : (U32.wrapping_sub x y).val = x.val - y.val := by
          rw [U32.wrapping_sub_val_eq, h32,
            show x.val + (4294967296 - y.val) = (x.val - y.val) + 4294967296 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨by change (U32.wrapping_sub x y).val < p; rw [hsub]; omega, ?_⟩
        simp only [absM31, hsub]
        rw [Nat.cast_sub hge']
      · have hlt' : x.val < y.val := by
          have : ¬ y.val ≤ x.val := hge; omega
        rw [ite_eq_right hge]
        have hadd : (U32.wrapping_add x P_U32).val = x.val + p := by
          rw [U32.wrapping_add_val_eq, h32, hP, Nat.mod_eq_of_lt (by omega)]
        have hsub : (U32.wrapping_sub (U32.wrapping_add x P_U32) y).val = x.val + p - y.val := by
          rw [U32.wrapping_sub_val_eq, h32, hadd,
            show (x.val + p) + (4294967296 - y.val) = (x.val + p - y.val) + 4294967296 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨by change (U32.wrapping_sub (U32.wrapping_add x P_U32) y).val < p; rw [hsub]; omega, ?_⟩
        simp only [absM31, hsub]
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    have hupd : Array.update c1 k d = Result.ok (Aeneas.Std.Array.set c1 k d) := by
      simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem (by rw [c1.property]; exact hklt)]
    let c1' := Aeneas.Std.Array.set c1 k d
    have hk1 : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    have hpre' : ∀ j < (Usize.wrapping_add k 1#usize).val,
        CanonM31 (limb c1' j) ∧ absM31 (limb c1' j) = absM31 (limb running j) - absM31 (limb sums j) := by
      intro j hj
      unfold limb c1' Aeneas.Std.Array.set
      simp only [Array.from_val]
      by_cases hjk : j = k.val
      · subst hjk
        rw [List.getElem?_set_self (by rw [c1.property]; exact hklt), Option.getD_some]
        exact hcd
      · rw [List.getElem?_set_ne (by omega)]
        exact hpre j (by omega)
    obtain ⟨out, eout, cout, vout⟩ := ih (Usize.wrapping_add k 1#usize) c1' (by omega) hpre'
    refine ⟨out, ?_, cout, vout⟩
    have hbody : wide_round_f5_loop1.body sums running c1 k =
        Result.ok (ControlFlow.cont (running, c1', Usize.wrapping_add k 1#usize)) := by
      unfold wide_round_f5_loop1.body
      rw [ite_eq_left (show k < 5#usize from hklt)]
      simp only [hidx_r, hidx_s, bind_ok]
      by_cases hge : x ≥ y
      · have hd : d = U32.wrapping_sub x y := by simp only [d, hge, ↓reduceIte]
        simp only [hge, ↓reduceIte, bind_ok, bind_lift]
        rw [← hd, hupd, bind_ok]
      · have hd : d = U32.wrapping_sub (U32.wrapping_add x P_U32) y := by simp only [d, hge, ↓reduceIte]
        simp only [hge, ↓reduceIte, bind_lift, bind_ok]
        rw [← hd, hupd, bind_ok]
    unfold wide_round_f5_loop1
    rw [loop]; simp only [hbody, bind_ok]; exact eout

theorem restore_sem_eval_eq (bs : Bytes) (b t : F) :
    (IOP.Sequential.restore (sem bs) b).val.eval t =
      readF bs 0 + t * ((b - (2 * readF bs 0 + ∑ k ∈ Finset.Ico 1 27, readF bs k)) +
        t * (readF bs 26 * t ^ 25 + ∑ k ∈ Finset.range 25, readF bs (k + 1) * t ^ k)) := by
  unfold IOP.Sequential.restore sem IOP.Sequential.skip boundary
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  have hsum_fn : ∀ (f : ℕ → F), (∑ j : Fin 28, f j.val) = f 0 + f 1 + ∑ k ∈ Finset.range 26, f (2 + k) := by
    intro f
    rw [Fin.sum_univ_eq_sum_range f 28,
      show (28 : ℕ) = 2 + 26 by rfl, Finset.sum_range_add,
      Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (∑ x : Fin 28, (if x.val = 1 then (0 : F) else readF bs (x.val - 1)) * 0 ^ x.val) =
      readF bs 0 := by
    rw [hsum_fn (fun j => (if j = 1 then (0 : F) else readF bs (j - 1)) * 0 ^ j),
      ite_eq_right (by decide : ¬ (0 = 1)), ite_eq_left rfl]
    simp only [pow_zero, mul_one, zero_mul, add_zero]
    rw [Finset.sum_eq_zero (fun k _ => by rw [zero_pow (by omega), mul_zero]), add_zero]
  have h1 : (∑ x : Fin 28, (if x.val = 1 then (0 : F) else readF bs (x.val - 1)) * 1 ^ x.val) =
      readF bs 0 + ∑ k ∈ Finset.Ico 1 27, readF bs k := by
    rw [hsum_fn (fun j => (if j = 1 then (0 : F) else readF bs (j - 1)) * 1 ^ j),
      ite_eq_right (by decide : ¬ (0 = 1)), ite_eq_left rfl]
    simp only [one_pow, mul_one, add_zero]
    apply congrArg (readF bs 0 + ·)
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl; intro k _
    rw [ite_eq_right (by omega : ¬ (2 + k = 1)), show 2 + k - 1 = 1 + k by omega]
  have ht : (∑ x : Fin 28, (if x.val = 1 then (0 : F) else readF bs (x.val - 1)) * t ^ x.val) =
      readF bs 0 + t * t * (readF bs 26 * t ^ 25 + ∑ k ∈ Finset.range 25, readF bs (k + 1) * t ^ k) := by
    rw [hsum_fn (fun j => (if j = 1 then (0 : F) else readF bs (j - 1)) * t ^ j),
      ite_eq_right (by decide : ¬ (0 = 1)), ite_eq_left rfl]
    simp only [pow_zero, mul_one, zero_mul, add_zero]
    apply congrArg (readF bs 0 + ·)
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hlast : (if 2 + 25 = 1 then (0 : F) else readF bs (2 + 25 - 1)) * t ^ (2 + 25) =
        t * t * (readF bs 26 * t ^ 25) := by
      rw [ite_eq_right (by decide : ¬ (2 + 25 = 1))]; ring
    rw [hlast, add_comm]
    apply congrArg (t * t * (readF bs 26 * t ^ 25) + ·)
    apply Finset.sum_congr rfl; intro k _
    rw [ite_eq_right (by omega : ¬ (2 + k = 1)), show 2 + k - 1 = k + 1 by omega]; ring
  rw [h0, h1, ht]
  ring

theorem wide_round_f5_refines (b : Slice U8) (len : b.val.length = 540)
    (running alpha out : Quintic) (cr : CanonF running) (ca : CanonF alpha)
    (run : wide_round_f5 b running alpha = Result.ok (.Ok out)) :
    CanonF out ∧
    absF out = (IOP.Sequential.restore (sem (bytes b.val)) (absF running)).val.eval (absF alpha) := by
  have hok_words : wordsOK (bytes b.val) 540 := by
    by_contra hbad
    rw [wide_invalid b running alpha hbad, Result.ok.injEq] at run
    cases run
  have hok : ∀ k < 27, groupOK b k := (groups_ok b 27 len).mp hok_words
  obtain ⟨c0, ec0, hc0ok, vc0⟩ := field_read b 0#usize (by simp; omega)
  have cc0 : CanonF c0 := hc0ok.mpr (hok 0 (by decide))
  let a0 := Aeneas.Std.Array.set (Array.repeat 27#usize Quintic.ZERO) 0#usize c0
  have hupd0 : Array.update (Array.repeat 27#usize Quintic.ZERO) 0#usize c0 = Result.ok a0 := by
    simp [Array.update, a0, Aeneas.Std.Array.set]
  have h64 : UScalar.size .U64 = 18446744073709551616 := by rw [UScalar.size_def]; rfl
  have htwice : ∀ r < 5, (twice (limb c0 r)).val = 2 * (limb (wideCoeff a0 0) r).val := by
    intro r hr
    have hcr : (limb c0 r).val < p := by rcases cc0 with ⟨l0, l1, l2, l3, l4⟩; interval_cases r <;> assumption
    have ha0 : wideCoeff a0 0 = c0 := by simp [wideCoeff, a0, Aeneas.Std.Array.set]
    rw [ha0, twice, U64.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, U32.cast_U64_val_eq, h64]
    have hp : p = 2147483647 := rfl
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨coeffs1, bad1, s01, s11, s21, s31, s41, eloop0, hbad1, hvals, hs0, hs1, hs2, hs3, hs4⟩ :=
    wide_round_loop0_values b len hok 26 1#usize a0 (flagF c0)
      (twice (limb c0 0)) (twice (limb c0 1)) (twice (limb c0 2)) (twice (limb c0 3)) (twice (limb c0 4))
      (by decide) rfl (by rw [clear_five]; exact cc0)
      (fun k hk => by
        have hk0 : k = 0 := by change k < 1 at hk; omega
        subst hk0; simpa [wideCoeff, a0, Aeneas.Std.Array.set] using And.intro cc0 vc0)
      (by simpa using htwice 0 (by decide)) (by simpa using htwice 1 (by decide))
      (by simpa using htwice 2 (by decide)) (by simpa using htwice 3 (by decide))
      (by simpa using htwice 4 (by decide))
  obtain ⟨r0, er0, cr0, vr0⟩ := reduce_twice s01
  obtain ⟨r1, er1, cr1, vr1⟩ := reduce_twice s11
  obtain ⟨r2, er2, cr2, vr2⟩ := reduce_twice s21
  obtain ⟨r3, er3, cr3, vr3⟩ := reduce_twice s31
  obtain ⟨r4, er4, cr4, vr4⟩ := reduce_twice s41
  let sums : Quintic := Array.make 5#usize [r0, r1, r2, r3, r4]
  have csums : CanonF sums := ⟨cr0, cr1, cr2, cr3, cr4⟩
  have vsums : absF sums = 2 * readF (bytes b.val) 0 + ∑ k ∈ Finset.Ico 1 27, readF (bytes b.val) k := by
    have hv_lane : ∀ r < 5, absM31 (limb sums r) =
        2 * absM31 (limb (wideCoeff coeffs1 0) r) +
        ∑ k ∈ Finset.Ico 1 27, absM31 (limb (wideCoeff coeffs1 k) r) := by
      intro r hr
      interval_cases r
      · change absM31 r0 = _; rw [vr0, hs0]; simp only [absM31, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
      · change absM31 r1 = _; rw [vr1, hs1]; simp only [absM31, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
      · change absM31 r2 = _; rw [vr2, hs2]; simp only [absM31, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
      · change absM31 r3 = _; rw [vr3, hs3]; simp only [absM31, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
      · change absM31 r4 = _; rw [vr4, hs4]; simp only [absM31, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    have habs_k : ∀ k < 27, readF (bytes b.val) k = absF (wideCoeff coeffs1 k) :=
      fun k hk => (hvals k hk).2.symm
    rw [habs_k 0 (by decide), Finset.sum_congr rfl (fun k hk => habs_k k (Finset.mem_Ico.mp hk).2)]
    simp only [absF, eval5, hv_lane 0 (by decide), hv_lane 1 (by decide), hv_lane 2 (by decide),
      hv_lane 3 (by decide), hv_lane 4 (by decide), map_add, map_mul, map_sum, map_ofNat,
      mul_add, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    ring
  obtain ⟨c1, ec1, cc1, vc1⟩ := wide_round_loop1_refines running sums cr csums 5 0#usize
    (Array.repeat 5#usize 0#u32) rfl (fun j hj => by simp at hj)
  obtain ⟨p_alpha, ep_alpha, vp_alpha, hbuilt⟩ := build_multiplier alpha ca
  have hc26_idx : Array.index_usize coeffs1 26#usize = Result.ok (wideCoeff coeffs1 26) :=
    read_coeff coeffs1 26#usize (by decide)
  obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := horner_wide coeffs1 p_alpha (wideCoeff coeffs1 26) 26#usize
    (fun k _ hk => (hvals k hk).1) hbuilt (hvals 26 (by decide)).1 (by decide) (by decide)
  obtain ⟨acc2, eacc2, cacc2, vacc2⟩ := prepared_mul_add p_alpha acc1 c1 hbuilt cacc1 cc1
  obtain ⟨acc3, eacc3, cacc3, vacc3⟩ := prepared_mul_add p_alpha acc2 c0 hbuilt cacc2 cc0
  have hlen_u : Slice.len b = 540#usize := UScalar.val_eq_imp _ _ len
  have hmask0 : (bad1 &&& 2147483648#u32) = 0#u32 := by rw [clear_mask]; exact hbad1
  have hrun_eq : wide_round_f5 b running alpha = Result.ok (.Ok acc3) := by
    unfold twice flagF flag at eloop0
    simp only [wide_round_f5, f5w24_format.F_BYTES, bind_lift,
      wrapping_product 27#usize 20#usize 540#usize rfl, hlen_u, bne_iff_ne, ne_eq,
      not_true_eq_false, ↓reduceIte, ec0, hupd0, idx0, idx1, idx2, idx3, idx4, bind_ok, eloop0]
    trans (if ¬bad1 &&& 2147483648#u32 = 0#u32 then Result.ok (core.result.Result.Err verifier.Error.Semantic)
      else do
        let i26 ← red_u64 s01
        let i27 ← red_u64 s11
        let i28 ← red_u64 s21
        let i29 ← red_u64 s31
        let i30 ← red_u64 s41
        let c1_limbs1 ←
          wide_round_f5_loop1 running (Array.make 5#usize [i26, i27, i28, i29, i30])
            (Array.repeat 5#usize 0#u32) 0#usize
        let p_alpha ← Prepared.new alpha
        let acc ← coeffs1.index_usize 26#usize
        let acc1 ← wide_round_f5_loop2 coeffs1 p_alpha acc 26#usize
        let acc2 ← p_alpha.mul_add acc1 c1_limbs1
        let acc3 ← p_alpha.mul_add acc2 c0
        Result.ok (core.result.Result.Ok acc3))
    · rfl
    · rw [ite_eq_right (not_not.mpr hmask0)]
      dsimp only [sums] at ec1
      simp only [er0, er1, er2, er3, er4, ec1, ep_alpha, hc26_idx, eacc1, eacc2, eacc3, bind_ok]
  rw [hrun_eq, Result.ok.injEq, core.result.Result.Ok.injEq] at run
  subst out
  refine ⟨cacc3, ?_⟩
  rw [vacc3, vacc2, vacc1, vp_alpha, vc1, vsums, vc0, restore_sem_eval_eq]
  unfold hornerTail
  rw [(hvals 26 (by decide)).2]
  have hsum25 : (∑ k ∈ Finset.range (26#usize.val - 1), absF (wideCoeff coeffs1 (k + 1)) * absF alpha ^ k) =
      ∑ k ∈ Finset.range 25, readF (bytes b.val) (k + 1) * absF alpha ^ k := by
    apply Finset.sum_congr rfl; intro k hk
    rw [(hvals (k + 1) (by have := Finset.mem_range.mp hk; simp at this; omega)).2]
  rw [hsum25]
  simp only [UScalar.ofNatCore_val_eq, Nat.reduceSub]
  ring

/-! ### 3. Tracking `running` and `wide` through `Observed.read_rows` -/

theorem tail_value_running (r : U8) (hr : r.val < 27) (last : Usize) (data : Slice U8)
    (len : (bytes data.val).length = (tagged r).2.val) (old : Quintic)
    (next : Block) (t : Quintic) (j : Usize) (z : Block) (a u : Quintic)
    (ct : CanonF t)
    (run : tailValue r last data old next t = Result.ok (.Ok (j, z, a, u))) :
    (r.val < 16 → u = old) ∧
    (r.val = 16 → CanonF u ∧ absF u = readF (bytes data.val) 0) ∧
    (17 ≤ r.val → CanonF old → CanonF u ∧
      absF u = (IOP.Sequential.restore (sem (bytes data.val)) (absF old)).val.eval (absF t)) := by
  unfold tailValue at run
  by_cases h16 : r.val < 16
  · have h16u : r < 16#u8 := h16
    rw [ite_eq_left h16u, Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at run
    exact ⟨fun _ => run.2.2.2.symm, fun h => by omega, fun h => by omega⟩
  · have h16u : ¬ (r < 16#u8) := h16
    rw [ite_eq_right h16u] at run
    by_cases he16 : r.val = 16
    · have he16u : r = 16#u8 := UScalar.eq_of_val_eq he16
      rw [ite_eq_left he16u] at run
      obtain ⟨v, ev, mv, cv⟩ := f_decode data
      rw [ev, bind_ok] at run
      cases v with
      | none => simp at run
      | some q =>
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at run
        obtain ⟨_, _, _, rfl⟩ := run
        refine ⟨fun h => by omega, fun _ => ⟨cv _ rfl, ?_⟩, fun h => by omega⟩
        simp only [Option.map_some] at mv
        by_cases hw : wordsOK (bytes data.val) 20
        · rw [ite_eq_left hw] at mv; exact Option.some.inj mv
        · rw [ite_eq_right hw] at mv; cases mv
    · have he16u : r ≠ 16#u8 := fun h => he16 (congrArg UScalar.val h)
      rw [ite_eq_right he16u] at run
      have hlen540 : data.val.length = 540 := by
        have ht : (tagged r).2.val = 540 := by
          rw [tagged, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right he16,
            ite_eq_left (by omega)]
          rfl
        simpa [bytes, ht] using len
      cases hw : wide_round_f5 data old t with
      | ret res =>
        rw [hw, bind_ok] at run
        cases res with
        | Err e => simp at run
        | Ok q =>
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at run
          obtain ⟨_, _, _, rfl⟩ := run
          refine ⟨fun h => by omega, fun h => by omega, fun _ cold => ?_⟩
          exact wide_round_f5_refines data hlen540 old t q cold ct hw
      | vis i k => simp [hw] at run
      | div => simp [hw] at run

theorem read_row_running (H : Bytes → Block) (h : SHA H) (x claims : Bytes)
    (r : U8) (hr : r.val < 27) (b : Slice U8) (i : Usize) (s : SolanaDigest)
    (state : Block) (old : Quintic) (j : Usize) (z : Block) (a u : Quintic)
    (len : b.val.length = 8024) (wire : bytes b.val = slice x 16 8024)
    (hi : 16 + i.val = recordOffset r.val)
    (run : f5w24_verify.read_row sha r b i s state old = Result.ok (.Ok (j, z, a, u))) :
    (r.val < 16 → u = old) ∧
    (r.val = 16 → CanonF u ∧ absF u = readF (pieces x claims 16 20) 0) ∧
    (17 ≤ r.val → CanonF old → CanonF u ∧
      absF u = (IOP.Sequential.restore (sem (pieces x claims r.val 540)) (absF old)).val.eval (absF a)) := by
  let p := Observed.read_row r b i s state old
  have eq : p.erase = Result.ok (.Ok (j, z, a, u)) := (Observed.back_read_row _ _ _ _ _ _).trans run
  have live : p.erase ≠ .div := by rw [eq]; exact ok_not_div
  obtain ⟨v, get, hv⟩ := fetch_record x r hr.le b len wire i hi
  have parse := parse_tagged r hr.le v
  split at parse
  · rename_i valid
    obtain ⟨data, parse, drop⟩ := parse
    have size : v.val.length = 5 + (tagged r).2.val := by simpa [bytes] using valid.1
    obtain ⟨t, can, _, observed⟩ := row_calls H r hr b i s state old v data size get parse
    obtain ⟨_, out⟩ := recover_row H h p _ live _ observed
    have htail := out.symm.trans eq
    obtain ⟨_, _, ha⟩ := tail_success _ _ _ _ _ _ _ _ _ _ htail
    have n : (bytes data.val).length = (tagged r).2.val := by simp [drop, bytes, size]
    have hdata_eq : bytes data.val = pieces x claims r.val (tagged r).2.val := by
      rw [drop, bytes, List.map_drop, ← bytes, hv]
      exact (record_parts x claims r hr.le).2
    obtain ⟨h1, h2, h3⟩ := tail_value_running r hr _ data n old _ t _ _ _ _ can htail
    rw [ha]
    refine ⟨h1, fun he => ?_, fun hge cold => ?_⟩
    · have hsz16 : (tagged r).2.val = 20 := by
        rw [tagged, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left he]; rfl
      rw [← he, ← hsz16, ← hdata_eq]
      exact h2 he
    · have hsz540 : (tagged r).2.val = 540 := by
        rw [tagged, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]; rfl
      rw [← hsz540, ← hdata_eq]
      exact h3 hge cold
  · rename_i invalid
    have hfail := recover_row H h p (.ok (.Err .Semantic)) live [] (by
      intro n
      unfold p
      rw [row_rejected r hr b i s state old v get parse, Dialogue.read])
    have bad := hfail.2.symm.trans eq
    simp at bad

theorem read_rows_running (H : Bytes → Block) (h : SHA H) (x claims : Bytes)
    (b : Slice U8) (len : b.val.length = 8024) (wire : bytes b.val = slice x 16 8024)
    (s : SolanaDigest) (state : Block) (w0 : Samples17) (a0 : Samples10)
    (last : Block) (wOut : Samples17) (aOut : Samples10) (sumOut : Quintic) (posOut : Usize)
    (ks : List Bytes)
    (run : Returns H (Observed.read_rows b s state w0 a0)
      (.Ok (posOut, last, sumOut), wOut, aOut) ks) :
    let raw : Fin 10 → Short F 27 := fun j => sem (pieces x claims (17 + j.val) 540)
    let rCoin : Fin 10 → F := fun j => absF (aOut.val[j.val]?.getD Quintic.ZERO)
    CanonF sumOut ∧
    absF sumOut = IOP.Sequential.running raw rCoin (readF (pieces x claims 16 20) 0) 10 := by
  have hloop : ∀ (n : ℕ) (i : U8) (st : Block) (w : Samples17) (a : Samples10)
      (v : Quintic) (cursor : Usize) (post : List Bytes),
      i.val + n = 27 → 16 + cursor.val = recordOffset i.val →
      (17 ≤ i.val → CanonF v ∧
        absF v = IOP.Sequential.running (fun j : Fin 10 => sem (pieces x claims (17 + j.val) 540))
          (fun j : Fin 10 => absF (aOut.val[j.val]?.getD Quintic.ZERO))
          (readF (pieces x claims 16 20) 0) (i.val - 17)) →
      Returns H (Observed.read_rows_loop (rowRange i) b s st w a v cursor)
        (last, wOut, aOut, sumOut, posOut, none) post →
      CanonF sumOut ∧
      absF sumOut = IOP.Sequential.running (fun j : Fin 10 => sem (pieces x claims (17 + j.val) 540))
        (fun j : Fin 10 => absF (aOut.val[j.val]?.getD Quintic.ZERO))
        (readF (pieces x claims 16 20) 0) 10 := by
    intro n
    induction n with
    | zero =>
      intro i st w a v cursor post hsum _ hv hrun
      have hi27 : i = 27#u8 := UScalar.val_eq_imp _ _ hsum
      subst i
      unfold Observed.read_rows_loop at hrun
      obtain ⟨step, pre, body, tail⟩ := returns_unroll h _ _ _ _ hrun
      simp only [Observed.read_rows_loop_body, row_done, returns_ok, returns_pure] at body
      obtain ⟨rfl, rfl⟩ := body
      obtain ⟨heq, rfl⟩ := tail
      cases heq
      simpa using hv (by decide)
    | succ n ih =>
      intro i st w a v cursor post hsum hcur hv hrun
      have hilt : i.val < 27 := by omega
      obtain ⟨j, hjv, hnext⟩ := row_next i hilt
      unfold Observed.read_rows_loop at hrun
      obtain ⟨step, pre, body, tail⟩ := returns_unroll h _ _ _ _ hrun
      rcases row_body_updates h b s i j hilt st w a v cursor hnext body with
        ⟨e, rfl⟩ | ⟨pos1, z1, sample, sum1, w1, a1, hrow, rfl, _, _, _, ha17⟩
      · simp at tail
      · obtain ⟨post', hcont, rfl⟩ := tail
        have hrow_funs : f5w24_verify.read_row sha i b cursor s st v =
            Result.ok (.Ok (pos1, z1, sample, sum1)) :=
          (Observed.back_read_row _ _ _ _ _ _).symm.trans hrow.1
        obtain ⟨_, _, hcur1, _, csample, _, _⟩ :=
          read_row_success H h x i hilt b cursor s st v pos1 z1 sample sum1 len wire hcur hrow_funs
        obtain ⟨_, heq16, hge17⟩ :=
          read_row_running H h x claims i hilt b cursor s st v pos1 z1 sample sum1 len wire hcur hrow_funs
        have hcur_j : 16 + pos1.val = recordOffset j.val := by rw [hjv]; exact hcur1
        obtain ⟨_, _, _, ha_pres, _⟩ :=
          rows_loop_samples h b len wire s last wOut aOut sumOut posOut n j (by omega)
            z1 w1 a1 sum1 pos1 hcur_j post' hcont
        have hv1 : 17 ≤ j.val → CanonF sum1 ∧
            absF sum1 = IOP.Sequential.running (fun j : Fin 10 => sem (pieces x claims (17 + j.val) 540))
              (fun j : Fin 10 => absF (aOut.val[j.val]?.getD Quintic.ZERO))
              (readF (pieces x claims 16 20) 0) (j.val - 17) := by
          intro hj17
          by_cases hi16 : i.val = 16
          · have hsub0 : j.val - 17 = 0 := by omega
            rw [hsub0, IOP.Sequential.running]
            exact heq16 hi16
          · have hi17 : 17 ≤ i.val := by omega
            obtain ⟨cv_old, vv_old⟩ := hv hi17
            obtain ⟨csum1, vsum1⟩ := hge17 hi17 cv_old
            refine ⟨csum1, ?_⟩
            have hstep_idx : j.val - 17 = (i.val - 17) + 1 := by omega
            rw [hstep_idx, IOP.Sequential.running, dite_eq_left (by omega : i.val - 17 < 10)]
            have hsample_eq : aOut.val[i.val - 17]? = some sample := by
              rw [ha_pres i.val hi17 (by omega), (ha17 hi17).2,
                List.getElem?_set_self (by rw [a.property]; simp; omega)]
            rw [vsum1, vv_old, hsample_eq, Option.getD_some]
            have hidx_add : 17 + (i.val - 17) = i.val := by omega
            simp only [hidx_add]
        exact ih j z1 w1 a1 sum1 pos1 post' (by omega) hcur_j hv1 hcont
  unfold Observed.read_rows at run
  obtain ⟨⟨last', w', a', sum', pos', err'⟩, post, hrun_l, hcont, _⟩ := (returns_bind h).mp run
  cases err' with
  | some e => simp [returns_pure] at hcont
  | none =>
    obtain ⟨heq, rfl⟩ := returns_pure.mp hcont
    cases heq
    exact hloop 27 0#u8 state w0 a0 Quintic.ZERO 32#usize _ (by decide) (by decide)
      (fun h => by simp at h) ⟨hrun_l, rfl⟩

/-! ### 4. Extracting `wide` coins and the `terminal_f5w24` check from `read_state_f5_with_slices` -/

/-- Bundles the verified `read_state_f5_with_slices` outputs including the `terminal_f5w24` call
and final equality check `running == mask + eta * val5`. -/
structure StateTerminal (H : Bytes → Block) (pub : PairForestTerminalStatement24) (b : Slice U8)
    (s : SolanaDigest) (alpha : Samples10) (vals : alloc.vec.Vec Quintic) (last : Block)
    (ks : List Bytes) where
  init : Bytes
  pos : Usize
  sum : Quintic
  wide : Samples17
  tail : Slice U8
  data : Slice U8
  s4 : Slice Quintic
  s5 : Slice (Array Quintic 30#usize)
  rem : Slice Quintic
  claims : Array (Array Quintic 30#usize) 3#usize
  termVal : Quintic
  mask : Quintic
  eta : Quintic
  q1 : Quintic
  q2 : Quintic
  hks : ks = init :: callsOf (Observed.read_rows b s (H init)
    (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H
  hrows : (Observed.read_rows b s (H init) (Array.repeat 17#usize Quintic.ZERO)
    (Array.repeat 10#usize Quintic.ZERO)).erase = Result.ok (.Ok (pos, last, sum), wide, alpha)
  htail : semanticTail b pos = Result.ok tail
  hparse : parse_record_f5 27#u8 tail = Result.ok (.Ok data)
  hdec : decode_f_slice data (Usize.wrapping_mul 4#usize COLS) = Result.ok (.Ok vals)
  hs4 : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Quintic) vals
    { «end» := Usize.wrapping_mul 3#usize COLS } = Result.ok s4
  hchunks : core.slice.Slice.as_chunks 30#usize s4 = Result.ok (s5, rem)
  htry : core.array.TryFromSharedArraySlice.try_from 3#usize s5 = Result.ok (.Ok claims)
  hterm : aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims alpha wide =
    Result.ok (.Ok termVal)
  hmask : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Quintic) vals
    (Usize.wrapping_add (Usize.wrapping_mul 3#usize COLS) 29#usize) = Result.ok mask
  heta : Array.index_usize wide 11#usize = Result.ok eta
  hmul : Quintic.mul eta termVal = Result.ok q1
  hadd : Quintic.add mask q1 = Result.ok q2
  heq : sum = q2

theorem state_rows_terminal (H : Bytes → Block) (h : SHA H)
    (pub : PairForestTerminalStatement24) (slices : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (alpha : Samples10) (vals : alloc.vec.Vec Quintic)
    (last : Block) (ks : List Bytes)
    (run : Returns H (Observed.read_state_f5_with_slices pub slices b s)
      (.Ok (alpha, vals, last)) ks) :
    Nonempty (StateTerminal H pub b s alpha vals last ks) := by
  unfold Observed.read_state_f5_with_slices at run
  obtain ⟨_, _, run⟩ := (returns_local h).mp run
  split at run
  · simp [returns_pure] at run
  obtain ⟨root, _, run⟩ := (returns_local h).mp run
  cases slices
  case' none =>
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := pass_value run (fun _ => rfl)
    simp only [Aeneas.Std.lift, returns_ok] at run
  case' some cps =>
    simp only [Aeneas.Std.lift, returns_ok] at run
    repeat' obtain ⟨_, _, run⟩ := (returns_local h).mp run
  all_goals
    obtain ⟨post, start, run⟩ := returns_hash h run
    obtain ⟨⟨r, wide, alpha1⟩, suffix, rows, run, order⟩ := (returns_bind h).mp run
    obtain ⟨⟨pos, z, sum⟩, rfl, run⟩ := pass_value run (fun _ => rfl)
    obtain ⟨tail, ht, run⟩ := (returns_local h).mp run
    obtain ⟨_, hp, run⟩ := (returns_local h).mp run
    obtain ⟨data, ed, run⟩ := pass_value run (fun _ => rfl)
    rw [ed] at hp
    simp only [returns_ok] at run
    obtain ⟨_, hd, run⟩ := (returns_local h).mp run
    obtain ⟨v, ev, run⟩ := pass_value run (fun _ => rfl)
    rw [ev] at hd
    simp only [returns_ok] at run
    obtain ⟨s4, hs4, run⟩ := (returns_local h).mp run
    obtain ⟨⟨s5, rem⟩, hchunks, run⟩ := (returns_local h).mp run
    obtain ⟨r5, htry, run⟩ := (returns_local h).mp run
    obtain ⟨r6, hmap1, run⟩ := (returns_local h).mp run
    obtain ⟨claims, ecl, run⟩ := pass_value run (fun _ => rfl)
    obtain ⟨r7, hterm, run⟩ := (returns_local h).mp run
    obtain ⟨r8, hmap2, run⟩ := (returns_local h).mp run
    obtain ⟨termVal, etv, run⟩ := pass_value run (fun _ => rfl)
    simp only [returns_ok] at run
    obtain ⟨mask, hmask, run⟩ := (returns_local h).mp run
    obtain ⟨eta, heta, run⟩ := (returns_local h).mp run
    obtain ⟨q1, hmul, run⟩ := (returns_local h).mp run
    obtain ⟨q2, hadd, run⟩ := (returns_local h).mp run
    obtain ⟨neq, hneq, run⟩ := (returns_local h).mp run
    split at run
    · simp [returns_pure] at run
    rename_i hfalse
    have hneq_f : neq = false := by
      cases neq
      · rfl
      · exact absurd rfl hfalse
    subst hneq_f
    obtain ⟨eq, rfl⟩ := returns_pure.mp run
    cases eq
    rw [ecl] at hmap1
    have htry_ok : r5 = .Ok claims := by
      cases r5 with
      | Ok x => simp [core.result.Result.map_err] at hmap1; rw [hmap1]
      | Err e => simp [core.result.Result.map_err, f5w24_verify.read_state_f5_with_slices.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once] at hmap1
    rw [htry_ok] at htry
    rw [etv] at hmap2
    have hterm_ok : r7 = .Ok termVal := by
      cases r7 with
      | Ok x => simp [core.result.Result.map_err] at hmap2; rw [hmap2]
      | Err e => simp [core.result.Result.map_err, f5w24_verify.read_state_f5_with_slices.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleError.call_once] at hmap2
    rw [hterm_ok] at hterm
    have hsum_eq : sum = q2 := by
      have heq_fn : Quintic.Insts.CoreCmpPartialEqQuintic.eq sum q2 = Result.ok (decide (sum.val = q2.val)) := by
        unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
        have hlen : sum.val.length = q2.val.length := by rw [sum.property, q2.property]
        rw [ite_eq_left (show sum.length = q2.length from hlen)]
        exact all_eq _ _ hlen
      unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at hneq
      simp only [heq_fn, bind_tc_ok, Result.ok.injEq, decide_eq_false_iff_not, not_not,
        decide_eq_true_eq] at hneq
      exact (Array.eq_iff sum q2).mpr hneq
    rw [start, order, List.append_nil]
    exact ⟨⟨_, pos, sum, wide, tail, data, s4, s5, rem, claims, termVal, mask, eta, q1, q2,
      rfl, rows, ht, hp, hd, hs4, hchunks, htry, hterm, hmask, heta, hmul, hadd, hsum_eq⟩⟩

theorem prep_has_state_terminal {H : Bytes → Block} (h : SHA H)
    (pub : PairForestTerminalStatement24) (slices : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (g0 g : BatchValues) (p : PreparedF5W24) (pre : List Bytes)
    (_len : b.val.length = 65372)
    (run : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub slices b s g0) (.Ok p, g) pre) :
    ∃ sem initial vals last rest,
      sectionAt b 16#usize 8040#usize = Result.ok sem ∧
      pre = initial ++ rest ∧
      Nonempty (StateTerminal H pub sem s p.point_alpha vals last initial) := by
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  simp only [Observed.PreparedF5W24_from_proof_with_slices, semantic_start, size,
    ood_start, inactive_start, round0_start, folded_start, final_start, openings_start,
    Aeneas.Std.lift, returns_ok, semantic_end] at run
  obtain ⟨sem, es, run⟩ := (returns_local h).mp run
  obtain ⟨state, rest, er, run, e0⟩ := (returns_bind h).mp run
  rcases state with ⟨alpha, vals, last⟩ | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok, row27_start] at run
    have hst := state_rows_terminal H h pub slices sem s alpha vals last _ ⟨er, rfl⟩
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨o, _, _, run, _⟩ := (returns_bind h).mp run
    rcases o with _ | ⟨z, seed⟩
    · simp [returns_pure] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨inactive, _, run⟩ := (returns_local h).mp run
    rcases inactive with _ | d
    · simp [returns_pure] at run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨⟨qr, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    rcases qr with qok | qerr
    · simp only [returns_ok] at run
      obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
      obtain ⟨_, _, run⟩ := (returns_local h).mp run
      have hp_eq := (returns_pure.mp run).1
      cases hp_eq
      exact ⟨sem, _, vals, last, rest, es, e0, hst⟩
    · simp only [returns_ok] at run
      obtain ⟨_, hv, run⟩ := (returns_local h).mp run
      have eq := (returns_pure.mp run).1
      simp at eq
      simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hv
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
    obtain ⟨_, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv

/-! ### 5. Reducing `RemainingArithmetic.payment` to `terminal_f5w24` -/

/-- Exact specification of `terminal_f5w24` on the verified `claims`, `alpha`, and `wide` inputs. -/
def TerminalSpec (pub : PairForestTerminalStatement24) (pay : Payment.Public)
    (claims : Array (Array Quintic 30#usize) 3#usize) (alpha : Samples10) (wide : Samples17)
    (val : Quintic) (z : Challenges F) (theta : F) (y : Fin 10 → F) (mu : F)
    (x : Fin 10 → F) (a : Payment.Opening) : Prop :=
  aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24 pub claims alpha wide = Result.ok (.Ok val) →
  (∀ k : Fin 3, ∀ c : Fin 30, ∃ row q, claims.val[k.val]? = some row ∧ row.val[c.val]? = some q ∧
    CanonF q ∧ absF q = a ⟨k.val, by omega⟩ c) →
  (∀ i : Fin 10, ∃ q, alpha.val[i.val]? = some q ∧ CanonF q ∧ absF q = x i) →
  (∀ i : Fin 10, ∃ q, wide.val[i.val]? = some q ∧ CanonF q ∧ absF q = y i) →
  (∃ q, wide.val[10]? = some q ∧ CanonF q ∧ absF q = mu) →
  (∃ q, wide.val[12]? = some q ∧ CanonF q ∧ absF q = theta) →
  (∃ q0 q1 q2 q3,
    wide.val[13]? = some q0 ∧ CanonF q0 ∧ absF q0 = z.1.1 ∧
    wide.val[14]? = some q1 ∧ CanonF q1 ∧ absF q1 = z.1.2 ∧
    wide.val[15]? = some q2 ∧ CanonF q2 ∧ absF q2 = z.2.1 ∧
    wide.val[16]? = some q3 ∧ CanonF q3 ∧ absF q3 = z.2.2) →
  CanonF val ∧
  absF val =
    (∏ i : Fin 10, ((1 - y i) * (1 - x i) + y i * x i)) *
      (Polynomial.ofFn 33 (Payment.Pin3.atPoint pay.toStatement z x a)).eval theta +
    (mu + mu ^ 2 * (1 - Payment.Pin3.activeAt x)) * (a 0 27 + mu ^ 2 * a 0 28)

/-- Discharges the semantic sumcheck running-value equation (`RemainingArithmetic.payment`)
given only `TerminalSpec` on the emitted `terminal_f5w24` call. -/
theorem source_semantic_running {D : Geometry M F G} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    {success : ∀ i, (Online.readCoins basisF D (v2Packing D)
      (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome}
    {leaves : Leaves Bytes}
    (h : SHA H) (inputs : PublicMatch pub o data)
    (hChunks : SliceAsChunks)
    (layout : Layout M F G Bytes) (pay : Payment.Public)
    (src : Source H pub o b s ks r)
    (ord : OrderedStates (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (uniq : Uncontested basisF (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (ok : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log)
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (hTerm : ∀ claims wide val,
      let a := packet D (Refine.history (pin3H H) (pin3Ks ks))
        (Online.attempt basisF D (v2Packing D)
          (Refine.history (pin3H H) (pin3Ks ks)) log success leaves)
      TerminalSpec pub pay claims r.p.point_alpha wide val
        (a.w .copy) (a.w .theta) (a.w .equality) (a.w .mu) (a.w .masked)
        (fun i => (messages D layout a).answers (Fin.castLE (by decide : 4 ≤ 7) i))) :
    let a := packet D (Refine.history (pin3H H) (pin3Ks ks))
      (Online.attempt basisF D (v2Packing D)
        (Refine.history (pin3H H) (pin3Ks ks)) log success leaves)
    IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
      (a.w .masked) (messages D layout a).total 10 =
      terminal D (Payment.Pin3.completeAir pay.toStatement D) m a.w (messages D layout a).answers := by
  let t := Refine.history (pin3H H) (pin3Ks ks)
  let att := Online.attempt basisF D (v2Packing D) t log success leaves
  let a := packet D t att
  have exec := Online.execution basisF D (v2Packing D) t log success leaves
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨pre, mid, order, prep, _, _⟩ := src.phases
  obtain ⟨_, hhead⟩ := initial_match h inputs len prep
  obtain ⟨sem_sl, initial, vals, last, tail_ks, esem, hpre_eq, ⟨hst⟩⟩ :=
    prep_has_state_terminal h pub o b s _ r.g r.p pre len prep
  rcases hst with ⟨init, pos, sum, wide, tail, data27, s4, s5, rem_s, claims_arr, termVal, mask,
    eta, qmul, qadd, hks_st, hrows_st, htail_st, hparse_st, hdec_st, hs4_st, hchunks_st, htry_st,
    hterm_st, hmask_st, heta_st, hmul_st, hadd_st, heq_st⟩
  obtain ⟨u_sem, eu_sem, sz_sem, eq_sem⟩ := region b 16#usize 8040#usize 8024 (by decide) (by simp; omega)
  unfold sectionAt at esem
  rw [esem, Result.ok.injEq] at eu_sem
  subst u_sem
  have hinit_match : init = Pin3Wire.pin3Header ++ data ++ slice (bytes b.val) 16 32 := by
    have h1 : pre.head? = some init := by rw [hpre_eq, hks_st]; rfl
    exact Option.some.inj (h1.symm.trans hhead)
  obtain ⟨hpos_end, chain, hvals_rows⟩ := read_rows_samples h sem_sl sz_sem eq_sem s (H init)
    (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_st, rfl⟩
  obtain ⟨csum, vsum⟩ := read_rows_running H h (bytes b.val) r.claims sem_sl sz_sem eq_sem s
    (H init) (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_st, rfl⟩
  have hks_eq : ks = (init :: callsOf (Observed.read_rows sem_sl s (H init)
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H) ++
      (tail_ks ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H) := by
    rw [order, hpre_eq, hks_st]; simp [List.append_assoc]
  have hab := early_absorbed_match hks_eq chain.size chain hinit_match ok
  -- Helper: match any row `r < 27` sample value to its absorbed digest.
  have hrow_coin : ∀ (row : ℕ) (hrow : row < 27),
      ∃ kr, (callsOf (Observed.read_rows sem_sl s (H init)
          (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H)[3 * row]? = some kr ∧
        absorbed t (script log) row = value (H kr) := fun row hrow => hab row hrow
  -- Connect all 10 `point_alpha` coordinates to `att.w .masked`.
  have halpha : ∀ j : Fin 10, ∃ q, r.p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (att.w .masked : Fin 10 → F) j :=
    source_masked_coins (D := D) h inputs src ord uniq ok success leaves
  -- Connect all 17 `wide` coordinates to `att.w`.
  have hwide_eq : ∀ j : Fin 10, ∃ q, wide.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (att.w .equality : Fin 10 → F) j := by
    intro j
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows (5 + j.val) (by omega)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by omega)
    obtain ⟨kr2, hkr2, habj⟩ := hrow_coin (5 + j.val) (by omega)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    have hidx : wideSlot (5 + j.val) = j.val := by
      unfold wideSlot; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    rw [hidx] at hq
    obtain ⟨y, hy, ry⟩ := exec.groups .equality (by decide) (by decide) j
    have hs : Single .equality := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_eq ord uniq ok (i := .equality) hs j (0 : Fin 1) rfl habj
    have ey : y = value (pin3H H (suffix (H kr1) 1)) := Option.some.inj (hy.symm.trans hp)
    subst ey
    refine ⟨q, hq, cq, ?_⟩
    rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← reduce_basis, ry]; rfl
  have hwide_mu : ∃ q, wide.val[10]? = some q ∧ CanonF q ∧ absF q = att.w .mu := by
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows 15 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by decide)
    obtain ⟨kr2, hkr2, habj⟩ := hrow_coin 15 (by decide)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.groups .mu (by decide) (by decide) (0 : Fin 1)
    have hs : Single .mu := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_eq ord uniq ok (i := .mu) hs (0 : Fin 1) (0 : Fin 1) rfl habj
    have ey : y = value (pin3H H (suffix (H kr1) 1)) := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← reduce_basis, ry]; rfl⟩
  have hwide_eta : ∃ q, wide.val[11]? = some q ∧ CanonF q ∧ absF q = att.w .eta := by
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows 16 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by decide)
    obtain ⟨kr2, hkr2, habj⟩ := hrow_coin 16 (by decide)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.groups .eta (by decide) (by decide) (0 : Fin 1)
    have hs : Single .eta := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_eq ord uniq ok (i := .eta) hs (0 : Fin 1) (0 : Fin 1) rfl habj
    have ey : y = value (pin3H H (suffix (H kr1) 1)) := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← reduce_basis, ry]; rfl⟩
  have hwide_theta : ∃ q, wide.val[12]? = some q ∧ CanonF q ∧ absF q = att.w .theta := by
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows 4 (by decide)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by decide)
    obtain ⟨kr2, hkr2, habj⟩ := hrow_coin 4 (by decide)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    obtain ⟨y, hy, ry⟩ := exec.groups .theta (by decide) (by decide) (0 : Fin 1)
    have hs : Single .theta := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_eq ord uniq ok (i := .theta) hs (0 : Fin 1) (0 : Fin 1) rfl habj
    have ey : y = value (pin3H H (suffix (H kr1) 1)) := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, by simpa [wideSlot] using hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← reduce_basis, ry]; rfl⟩
  have hwide_copy : ∀ k : Fin 4, ∃ q, wide.val[13 + k.val]? = some q ∧ CanonF q ∧
      absF q = ((v2Packing D .copy).symm (att.w .copy) k) := by
    intro k
    obtain ⟨kr1, hkr1, hw1, _⟩ := hvals_rows k.val (by omega)
    obtain ⟨q, hq, cq, vq⟩ := hw1 (by omega)
    obtain ⟨kr2, hkr2, habj⟩ := hrow_coin k.val (by omega)
    rw [hkr1, Option.some.injEq] at hkr2; subst kr2
    have hidx : wideSlot k.val = 13 + k.val := by
      unfold wideSlot; rw [ite_eq_left (by omega)]
    rw [hidx] at hq
    obtain ⟨y, hy, ry⟩ := exec.groups .copy (by decide) (by decide) k
    have hs : Single .copy := ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hp := probe_ordinary_eq ord uniq ok (i := .copy) hs k (0 : Fin 1) rfl habj
    have ey : y = value (pin3H H (suffix (H kr1) 1)) := Option.some.inj (hy.symm.trans hp)
    subst ey
    exact ⟨q, hq, cq, by rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← reduce_basis, ry]; rfl⟩
  -- Connect `vals` (length 120) to `(messages D layout a).answers` for `i < 4, c < 30`.
  have htail_bytes : bytes tail.val = rowRecord (bytes b.val) 27#u8 := by
    have hle : pos.val ≤ sem_sl.val.length := by omega
    have ht := htail_st
    simp only [semanticTail, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, hle, ↓reduceIte, Result.ok.injEq] at ht
    have htv : tail.val = sem_sl.val.drop pos.val := by rw [← ht]; simp [Slice.drop]
    rw [htv, bytes, List.map_drop, ← bytes, eq_sem, hpos_end]
    simp only [rowRecord, slice, recordOffset, tagged, List.drop_take, List.drop_drop]
    rfl
  obtain ⟨hdata27, hdec120, _⟩ := last_record (bytes b.val) r.claims last tail data27 vals
    htail_bytes hparse_st hdec_st
  have hb27 : a.body .ood 0 = pieces (bytes b.val) r.claims 27 2400 :=
    (boundBody t (script log) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok 27 [3] 2400
      (by decide) rfl (by decide)).trans (Pin3Wire.pieces_swapMagic _ _ _ _)
  have hvals_len : vals.val.length = 120 := hdec120.1
  have hvals_at : ∀ (k : Fin 4) (c : Fin 30),
      ∃ q, vals.val[30 * k.val + c.val]? = some q ∧ CanonF q ∧
        absF q = (messages D layout a).answers (Fin.castLE (by decide : 4 ≤ 7) k) c := by
    intro k c
    have hlt : 30 * k.val + c.val < 120 := by omega
    obtain ⟨q, hq, cq, vq⟩ := hdec120.2 (30 * k.val + c.val) hlt
    refine ⟨q, hq, cq, ?_⟩
    rw [vq, hdata27]
    simp only [messages, readAnswers, Fin.val_castLE, ite_eq_left k.isLt, hb27]
  -- Unpack `s4` (first 90 elements of `vals`), `s5` (3 chunks of 30 via `hChunks`), and `claims_arr`.
  have hv_sl : vals.slice.val = vals.val := rfl
  have hs4_val : s4.val = vals.val.take 90 := by
    have h90 : (Usize.wrapping_mul 3#usize COLS).val = 90 := by
      have hS : 90 < UScalar.size .Usize := UScalar.hSize 90#usize
      unfold COLS
      rw [Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq,
        Nat.mod_eq_of_lt (by omega)]
    have hlt90 : 90 ≤ vals.slice.length := by
      change 90 ≤ vals.slice.val.length; rw [hv_sl]; omega
    have hidx := hs4_st
    simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, h90,
      hlt90, ↓reduceIte, Result.ok.injEq] at hidx
    rw [← hidx]
    simp only [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero, hv_sl]
  have hs4_len : s4.val.length = 90 := by rw [hs4_val, List.length_take, hvals_len]; decide
  obtain ⟨rows_c, rem_c, ech, _, hlen_rows, hrows_at⟩ := hChunks s4 hs4_len
  rw [hchunks_st, Result.ok.injEq, Prod.mk.injEq] at ech
  obtain ⟨rfl, rfl⟩ := ech
  have hclaims_val : claims_arr.val = s5.val := by
    have hlen3 : s5.len = 3#usize := UScalar.eq_of_val_eq (by simpa [Slice.len] using hlen_rows)
    have htr := htry_st
    simp [core.array.TryFromSharedArraySlice.try_from, hlen3] at htr
    rw [← htr]
    simp
  have hclaims_at : ∀ k : Fin 3, ∀ c : Fin 30,
      ∃ row q, claims_arr.val[k.val]? = some row ∧ row.val[c.val]? = some q ∧
        CanonF q ∧ absF q = (messages D layout a).answers (Fin.castLE (by decide : 4 ≤ 7) ⟨k.val, by omega⟩) c := by
    intro k c
    obtain ⟨row, hrow, hrow_val⟩ := hrows_at k
    obtain ⟨q, hq, cq, vq⟩ := hvals_at ⟨k.val, by omega⟩ c
    refine ⟨row, q, by rw [hclaims_val]; exact hrow, ?_, cq, vq⟩
    rw [hrow_val, hs4_val, List.getElem?_take_of_lt c.isLt, List.getElem?_drop,
      List.getElem?_take_of_lt (by omega)]
    exact hq
  -- Extract `mask = vals[119]` and `eta = wide[11]`.
  have h119 : (Usize.wrapping_add (Usize.wrapping_mul 3#usize COLS) 29#usize).val = 119 := by
    have hS : 120 < UScalar.size .Usize := UScalar.hSize 120#usize
    have h90_lt : 3 * 30 < UScalar.size .Usize := by omega
    unfold COLS
    rw [Usize.wrapping_add_val_eq, Usize.wrapping_mul_val_eq, UScalar.ofNatCore_val_eq,
      UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt h90_lt,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨qmask, hqmask, cmask, vmask⟩ := hvals_at 3 29
  have hmask_eq : mask = qmask := by
    have hm := hmask_st
    have hq119 : vals.val[119]? = some qmask := hqmask
    have h119' : (3 * COLS.val + 29) % Usize.size = 119 := by simpa using h119
    simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize] at hm
    rw [h119', hv_sl, hq119, Result.ok.injEq] at hm
    exact hm.symm
  subst hmask_eq
  obtain ⟨qeta, hqeta, ceta, veta⟩ := hwide_eta
  have heta_eq : eta = qeta := by
    have he := heta_st
    simp [Array.index_usize] at he
    have h11 : wide.val[11] = qeta := by
      have := hqeta
      rw [List.getElem?_eq_getElem (by rw [wide.property]; decide), Option.some.injEq] at this
      exact this
    exact he.symm.trans h11
  subst heta_eq
  -- Apply `hTerm` to obtain `CanonF termVal` and its exact formula.
  obtain ⟨q0, hq0, cq0, vq0⟩ := hwide_copy 0
  obtain ⟨q1, hq1, cq1, vq1⟩ := hwide_copy 1
  obtain ⟨q2, hq2, cq2, vq2⟩ := hwide_copy 2
  obtain ⟨q3, hq3, cq3, vq3⟩ := hwide_copy 3
  have hcopy_unpack :
      ((v2Packing D .copy).symm (att.w .copy) (0 : Fin 4)) = (att.w .copy : Challenges F).1.1 ∧
      ((v2Packing D .copy).symm (att.w .copy) (1 : Fin 4)) = (att.w .copy : Challenges F).1.2 ∧
      ((v2Packing D .copy).symm (att.w .copy) (2 : Fin 4)) = (att.w .copy : Challenges F).2.1 ∧
      ((v2Packing D .copy).symm (att.w .copy) (3 : Fin 4)) = (att.w .copy : Challenges F).2.2 := by
    rcases (att.w .copy : Challenges F) with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨cterm, vterm⟩ := hTerm claims_arr wide termVal hterm_st hclaims_at halpha
    hwide_eq hwide_mu hwide_theta
    ⟨q0, q1, q2, q3, hq0, cq0, vq0.trans hcopy_unpack.1, hq1, cq1, vq1.trans hcopy_unpack.2.1,
      hq2, cq2, vq2.trans hcopy_unpack.2.2.1, hq3, cq3, vq3.trans hcopy_unpack.2.2.2⟩
  -- Combine `running = mask + eta * termVal` with `vsum`.
  obtain ⟨qm, eqm, cqm, vqm⟩ := f_mul eta termVal ceta cterm
  rw [hmul_st, Result.ok.injEq] at eqm
  subst eqm
  obtain ⟨qa, eqa, _, vqa⟩ := f_add mask qmul cmask cqm
  rw [hadd_st, Result.ok.injEq] at eqa
  subst eqa
  have hbody16 : a.body .eta 0 = pieces (bytes b.val) r.claims 16 20 :=
    (boundBody t (script log) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok 16 [2] 20
      (by decide) rfl (by decide)).trans (Pin3Wire.pieces_swapMagic _ _ _ _)
  have hbody_m : ∀ j : Fin 10, a.body .masked j.val = pieces (bytes b.val) r.claims (17 + j.val) 540 := by
    intro j
    have hmem : 17 + j.val ∈ rows := by simp [rows]; omega
    have hshape : shape (17 + j.val) = some ([2], 540) := by
      have := j.isLt; interval_cases h : j.val <;> decide
    have hst_j : stageOf (17 + j.val) = (.masked, j.val) := by
      unfold stageOf
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp
    have hbb := boundBody t (script log) (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data z ok (17 + j.val)
      [2] 540 hmem hshape (by rw [hst_j]; exact j.isLt)
    rw [hst_j, Pin3Wire.pieces_swapMagic] at hbb
    exact hbb
  have halpha_get : (fun j : Fin 10 => absF (r.p.point_alpha.val[j.val]?.getD Quintic.ZERO)) = a.w .masked := by
    funext j; obtain ⟨q, hq, _, vq⟩ := halpha j; rw [hq, Option.getD_some, vq]; rfl
  have hraw_eq : (fun j : Fin 10 => sem (a.body .masked j.val)) =
      (fun j : Fin 10 => sem (pieces (bytes b.val) r.claims (17 + j.val) 540)) := by
    funext j; rw [hbody_m j]
  have htot_eq : (messages D layout a).total = readF (pieces (bytes b.val) r.claims 16 20) 0 := by
    simp only [messages, hbody16]
  change IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
      (a.w .masked) (messages D layout a).total 10 =
      terminal D (Payment.Pin3.completeAir pay.toStatement D) m a.w (messages D layout a).answers
  rw [hraw_eq, htot_eq, ← halpha_get, ← vsum, heq_st, vqa, vmask, vqm, veta, vterm]
  simp only [terminal, Payment.Pin3.completeAir, Payment.Pin3.terminalAt]
  rfl

#print axioms wide_round_f5_refines
#print axioms read_rows_running
#print axioms state_rows_terminal
#print axioms source_semantic_running
end
end V2.Refine.OnlineProof
