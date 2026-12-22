import SemanticRunningRefine
import JointBaseRefine
import Norm
import model.Bridge.Terminal

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_copy
open aspis_statement.pool_v1.f5w24_terminal
set_option maxRecDepth 4096

/-! ### 1. Basic `Usize`, `Slice`, `lift_m31`, `pack_base4`, and `ScalarDot` helpers -/

theorem usize_size_ge : 4294967296 ≤ UScalar.size .Usize := by
  have h := UScalar.hSize 4294967295#usize
  simp only [UScalar.ofNatCore_val_eq] at h
  omega

theorem usize_add_val_lt {a b : Usize} (h : a.val + b.val < UScalar.size .Usize) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt h]

theorem usize_sub_val_le {a b : Usize} (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  have hS : a.val < UScalar.size .Usize := UScalar.hSize a
  rw [Usize.wrapping_sub_val_eq]
  have heq : a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem usize_mul_val_lt {a b : Usize} (h : a.val * b.val < UScalar.size .Usize) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq, Nat.mod_eq_of_lt h]

theorem usize_shr4_val (a : Usize) : (Usize.wrapping_shr a 4#u32).val = a.val / 16 := by
  have hbits : 4 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  change (a.bv >>> (4 % System.Platform.numBits)).toNat = a.val / 16
  rw [Nat.mod_eq_of_lt hbits, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem usize_shl1_val {a : Usize} (h : a.val * 2 < 4294967296) :
    (Usize.wrapping_shl a 1#u32).val = a.val * 2 := by
  have hbits : 1 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h' | h' <;> omega
  have h32 : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h' | h' <;> rw [h'] <;> decide
  change (a.bv <<< (1 % System.Platform.numBits)).toNat = a.val * 2
  rw [Nat.mod_eq_of_lt hbits, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (a.val * 2) % 2 ^ System.Platform.numBits = a.val * 2
  exact Nat.mod_eq_of_lt (by omega)

theorem usize_and_3 (a : Usize) : (a &&& 3#usize).val = a.val % 4 := by
  have hland : (a &&& 3#usize).val = a.val &&& 3 := by
    let x : BitVec UScalarTy.Usize.numBits := a.bv
    let y : BitVec UScalarTy.Usize.numBits := (3#usize).bv
    have h1 : (a &&& 3#usize).val = (x &&& y).toNat := rfl
    rw [h1, BitVec.toNat_and]
    change a.val &&& (3#usize).val = a.val &&& 3
    rw [UScalar.ofNatCore_val_eq]
  rw [hland, show (3 : ℕ) = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem usize_and_15 (a : Usize) : (a &&& 15#usize).val = a.val % 16 := by
  have hland : (a &&& 15#usize).val = a.val &&& 15 := by
    let x : BitVec UScalarTy.Usize.numBits := a.bv
    let y : BitVec UScalarTy.Usize.numBits := (15#usize).bv
    have h1 : (a &&& 15#usize).val = (x &&& y).toNat := rfl
    rw [h1, BitVec.toNat_and]
    change a.val &&& (15#usize).val = a.val &&& 15
    rw [UScalar.ofNatCore_val_eq]
  rw [hland, show (15 : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem slice_index_of_getElem? {α : Type} (s : Slice α) (i : Usize) {x : α}
    (hx : s.val[i.val]? = some x) :
    Slice.index_usize s i = Result.ok x := by
  simp [Slice.index_usize, hx]

theorem array_range_to_ok {α : Type} {N : Usize} (a : Array α N) (e : Usize) (he : e.val ≤ N.val) :
    ∃ s : Slice α,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := e } = Result.ok s ∧
      s.val = a.val.take e.val := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice, Slice.length,
    a.property, he, List.slice]

theorem array_range_from_ok {α : Type} {N : Usize} (a : Array α N) (st : Usize) (hst : st.val ≤ N.val) :
    ∃ s : Slice α,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice α)) a { start := st } = Result.ok s ∧
      s.val = a.val.drop st.val := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, Array.to_slice, Slice.length,
    a.property, hst, List.slice, List.take_of_length_le]

theorem array_range_ok {α : Type} {N : Usize} (a : Array α N) (st e : Usize)
    (hle : st.val ≤ e.val) (he : e.val ≤ N.val) :
    ∃ s : Slice α,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice α)) a { start := st, «end» := e } = Result.ok s ∧
      s.val = (a.val.drop st.val).take (e.val - st.val) := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, Array.to_slice, Slice.length,
    a.property, hle, he, List.slice]

theorem u32_to_u64_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  have hlt : x.val < 2 ^ (UScalarTy.U64.numBits) := by
    have := U32.le_max x
    change x.val < 18446744073709551616
    omega
  exact UScalar.cast_val_mod_pow_of_inBounds_eq .U64 x hlt

theorem lift_m31_refines (m : aspis_core.field.M31) (hm : CanonM31 m) :
    ∃ q, lift_m31 m = Result.ok q ∧ CanonF q ∧ absF q = algebraMap M F (absM31 m) := by
  let q : Quintic := Array.make 5#usize [m, 0#u32, 0#u32, 0#u32, 0#u32]
  have hrun : lift_m31 m = Result.ok q := by
    simp [lift_m31, Quintic.from_m31, q]
  have hzero : CanonM31 0#u32 := by unfold CanonM31 p; decide
  have hc : CanonF q := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [q, limb] using hm
    · simpa [q, limb] using hzero
    · simpa [q, limb] using hzero
    · simpa [q, limb] using hzero
    · simpa [q, limb] using hzero
  have hv : absF q = algebraMap M F (absM31 m) := by
    simp [absF, eval5, q, limb, absM31]
  exact ⟨q, hrun, hc, hv⟩

private theorem pack_base4_algebra (a b c d e f g h i j k l m n o p' q r s t : M) :
    let u := j + n + r
    let v := o + s
    let x := AdjoinRoot.root V2.Sound.quintic
    eval5 (a + 6 * u) (b + f + u + 6 * v) (c + g + k + v + 6 * t) (d + h + l + p' + t)
      (e + i + m + q) =
      eval5 a b c d e + x * eval5 f g h i j + x ^ 2 * eval5 k l m n o +
        x ^ 3 * eval5 p' q r s t := by
  dsimp only
  have h5 : (AdjoinRoot.root V2.Sound.quintic) ^ 5 = AdjoinRoot.root V2.Sound.quintic + 6 := by
    have hr := AdjoinRoot.eval₂_root V2.Sound.quintic
    change Polynomial.eval₂ (AdjoinRoot.of V2.Sound.quintic) (AdjoinRoot.root V2.Sound.quintic)
      (Polynomial.X ^ 5 - Polynomial.X - Polynomial.C 6) = 0 at hr
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, map_ofNat] at hr
    linear_combination hr
  have h6 : (AdjoinRoot.root V2.Sound.quintic) ^ 6 =
      (AdjoinRoot.root V2.Sound.quintic) ^ 2 + 6 * AdjoinRoot.root V2.Sound.quintic := by
    calc (AdjoinRoot.root V2.Sound.quintic) ^ 6
        = (AdjoinRoot.root V2.Sound.quintic) ^ 5 * AdjoinRoot.root V2.Sound.quintic := by ring
      _ = (AdjoinRoot.root V2.Sound.quintic + 6) * AdjoinRoot.root V2.Sound.quintic := by rw [h5]
      _ = _ := by ring
  have h7 : (AdjoinRoot.root V2.Sound.quintic) ^ 7 =
      (AdjoinRoot.root V2.Sound.quintic) ^ 3 + 6 * (AdjoinRoot.root V2.Sound.quintic) ^ 2 := by
    calc (AdjoinRoot.root V2.Sound.quintic) ^ 7
        = (AdjoinRoot.root V2.Sound.quintic) ^ 6 * AdjoinRoot.root V2.Sound.quintic := by ring
      _ = ((AdjoinRoot.root V2.Sound.quintic) ^ 2 + 6 * AdjoinRoot.root V2.Sound.quintic) *
            AdjoinRoot.root V2.Sound.quintic := by rw [h6]
      _ = _ := by ring
  simp only [eval5, map_add, map_mul, map_ofNat]
  linear_combination
    (algebraMap M F j + algebraMap M F n + algebraMap M F r) * (-h5) +
    (algebraMap M F o + algebraMap M F s) * (-h6) +
    algebraMap M F t * (-h7)

theorem pack_base4_refines (u : Slice Quintic) (a b c d : Quintic)
    (ea : Slice.index_usize u 0#usize = Result.ok a)
    (eb : Slice.index_usize u 1#usize = Result.ok b)
    (ec : Slice.index_usize u 2#usize = Result.ok c)
    (ed : Slice.index_usize u 3#usize = Result.ok d)
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) (hd : CanonF d) :
    ∃ z, pack_base4 u = Result.ok z ∧ CanonF z ∧
      absF z = absF a + (AdjoinRoot.root V2.Sound.quintic) * absF b +
        (AdjoinRoot.root V2.Sound.quintic) ^ 2 * absF c +
        (AdjoinRoot.root V2.Sound.quintic) ^ 3 * absF d := by
  have hp : p = 2147483647 := rfl
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4⟩ := hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  obtain ⟨d0, d1, d2, d3, d4⟩ := hd
  unfold CanonM31 at a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4 d0 d1 d2 d3 d4
  let t0 := U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 (limb b 4))
    (UScalar.cast .U64 (limb c 3))) (UScalar.cast .U64 (limb d 2))
  let t1 := U64.wrapping_add (UScalar.cast .U64 (limb c 4)) (UScalar.cast .U64 (limb d 3))
  have ht0 : t0.val = (limb b 4).val + (limb c 3).val + (limb d 2).val := by
    have hs1 : (U64.wrapping_add (UScalar.cast .U64 (limb b 4)) (UScalar.cast .U64 (limb c 3))).val =
        (limb b 4).val + (limb c 3).val := by
      rw [u64_add_no_wrap (h := by rw [u32_to_u64_val, u32_to_u64_val]; omega),
        u32_to_u64_val, u32_to_u64_val]
    simp only [t0]
    rw [u64_add_no_wrap (h := by rw [hs1, u32_to_u64_val]; omega), hs1, u32_to_u64_val]
  have ht1 : t1.val = (limb c 4).val + (limb d 3).val := by
    simp only [t1]
    rw [u64_add_no_wrap (h := by rw [u32_to_u64_val, u32_to_u64_val]; omega),
      u32_to_u64_val, u32_to_u64_val]
  let w0 := U64.wrapping_add (UScalar.cast .U64 (limb a 0)) (U64.wrapping_mul 6#u64 t0)
  let w1 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 (limb a 1))
    (UScalar.cast .U64 (limb b 0))) t0) (U64.wrapping_mul 6#u64 t1)
  let w2 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (UScalar.cast .U64 (limb a 2)) (UScalar.cast .U64 (limb b 1))) (UScalar.cast .U64 (limb c 0)))
    t1) (U64.wrapping_mul 6#u64 (UScalar.cast .U64 (limb d 4)))
  let w3 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add
    (UScalar.cast .U64 (limb a 3)) (UScalar.cast .U64 (limb b 2))) (UScalar.cast .U64 (limb c 1)))
    (UScalar.cast .U64 (limb d 0))) (UScalar.cast .U64 (limb d 4))
  let w4 := U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 (limb a 4))
    (UScalar.cast .U64 (limb b 3))) (UScalar.cast .U64 (limb c 2))) (UScalar.cast .U64 (limb d 1))
  have hw0 : w0.val = (limb a 0).val + 6 * ((limb b 4).val + (limb c 3).val + (limb d 2).val) := by
    have hm : (U64.wrapping_mul 6#u64 t0).val = 6 * t0.val := by
      rw [u64_mul_no_wrap (h := by simp [ht0]; omega)]; rfl
    simp only [w0]
    rw [u64_add_no_wrap (h := by rw [u32_to_u64_val, hm, ht0]; omega), u32_to_u64_val, hm, ht0]
  have hw1 : w1.val = (limb a 1).val + (limb b 0).val +
      ((limb b 4).val + (limb c 3).val + (limb d 2).val) +
      6 * ((limb c 4).val + (limb d 3).val) := by
    have hm1 : (U64.wrapping_mul 6#u64 t1).val = 6 * t1.val := by
      rw [u64_mul_no_wrap (h := by simp [ht1]; omega)]; rfl
    have hs1 : (U64.wrapping_add (UScalar.cast .U64 (limb a 1)) (UScalar.cast .U64 (limb b 0))).val =
        (limb a 1).val + (limb b 0).val := by
      rw [u64_add_no_wrap (h := by rw [u32_to_u64_val, u32_to_u64_val]; omega),
        u32_to_u64_val, u32_to_u64_val]
    have hs2 : (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 (limb a 1))
        (UScalar.cast .U64 (limb b 0))) t0).val =
        (limb a 1).val + (limb b 0).val + t0.val := by
      rw [u64_add_no_wrap (h := by rw [hs1, ht0]; omega), hs1]
    simp only [w1]
    rw [u64_add_no_wrap (h := by rw [hs2, hm1, ht0, ht1]; omega), hs2, hm1, ht0, ht1]
  have hw2 : w2.val = (limb a 2).val + (limb b 1).val + (limb c 0).val +
      ((limb c 4).val + (limb d 3).val) + 6 * (limb d 4).val := by
    have hm2 : (U64.wrapping_mul 6#u64 (UScalar.cast .U64 (limb d 4))).val = 6 * (limb d 4).val := by
      rw [u64_mul_no_wrap (h := by simp [u32_to_u64_val]; omega), u32_to_u64_val]; rfl
    have hs1 : (U64.wrapping_add (UScalar.cast .U64 (limb a 2)) (UScalar.cast .U64 (limb b 1))).val =
        (limb a 2).val + (limb b 1).val := by
      rw [u64_add_no_wrap (h := by rw [u32_to_u64_val, u32_to_u64_val]; omega),
        u32_to_u64_val, u32_to_u64_val]
    have hs2 : (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 (limb a 2))
        (UScalar.cast .U64 (limb b 1))) (UScalar.cast .U64 (limb c 0))).val =
        (limb a 2).val + (limb b 1).val + (limb c 0).val := by
      rw [u64_add_no_wrap (h := by rw [hs1, u32_to_u64_val]; omega), hs1, u32_to_u64_val]
    have hs3 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 (limb a 2))
        (UScalar.cast .U64 (limb b 1))) (UScalar.cast .U64 (limb c 0))) t1).val =
        (limb a 2).val + (limb b 1).val + (limb c 0).val + t1.val := by
      rw [u64_add_no_wrap (h := by rw [hs2, ht1]; omega), hs2]
    simp only [w2]
    rw [u64_add_no_wrap (h := by rw [hs3, hm2, ht1]; omega), hs3, hm2, ht1]
  have hw3 : w3.val = (limb a 3).val + (limb b 2).val + (limb c 1).val +
      (limb d 0).val + (limb d 4).val := by
    have hs1 : (U64.wrapping_add (UScalar.cast .U64 (limb a 3)) (UScalar.cast .U64 (limb b 2))).val =
        (limb a 3).val + (limb b 2).val := by
      rw [u64_add_no_wrap (h := by rw [u32_to_u64_val, u32_to_u64_val]; omega),
        u32_to_u64_val, u32_to_u64_val]
    have hs2 : (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 (limb a 3))
        (UScalar.cast .U64 (limb b 2))) (UScalar.cast .U64 (limb c 1))).val =
        (limb a 3).val + (limb b 2).val + (limb c 1).val := by
      rw [u64_add_no_wrap (h := by rw [hs1, u32_to_u64_val]; omega), hs1, u32_to_u64_val]
    have hs3 : (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 (limb a 3))
        (UScalar.cast .U64 (limb b 2))) (UScalar.cast .U64 (limb c 1)))
        (UScalar.cast .U64 (limb d 0))).val =
        (limb a 3).val + (limb b 2).val + (limb c 1).val + (limb d 0).val := by
      rw [u64_add_no_wrap (h := by rw [hs2, u32_to_u64_val]; omega), hs2, u32_to_u64_val]
    simp only [w3]
    rw [u64_add_no_wrap (h := by rw [hs3, u32_to_u64_val]; omega), hs3, u32_to_u64_val]
  have hw4 : w4.val = (limb a 4).val + (limb b 3).val + (limb c 2).val + (limb d 1).val := by
    have hs1 : (U64.wrapping_add (UScalar.cast .U64 (limb a 4)) (UScalar.cast .U64 (limb b 3))).val =
        (limb a 4).val + (limb b 3).val := by
      rw [u64_add_no_wrap (h := by rw [u32_to_u64_val, u32_to_u64_val]; omega),
        u32_to_u64_val, u32_to_u64_val]
    have hs2 : (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 (limb a 4))
        (UScalar.cast .U64 (limb b 3))) (UScalar.cast .U64 (limb c 2))).val =
        (limb a 4).val + (limb b 3).val + (limb c 2).val := by
      rw [u64_add_no_wrap (h := by rw [hs1, u32_to_u64_val]; omega), hs1, u32_to_u64_val]
    simp only [w4]
    rw [u64_add_no_wrap (h := by rw [hs2, u32_to_u64_val]; omega), hs2, u32_to_u64_val]
  obtain ⟨z0, e0, cz0, vz0⟩ := red1_refines w0 (by rw [hw0]; omega)
  obtain ⟨z1, e1, cz1, vz1⟩ := red1_refines w1 (by rw [hw1]; omega)
  obtain ⟨z2, e2, cz2, vz2⟩ := red1_refines w2 (by rw [hw2]; omega)
  obtain ⟨z3, e3, cz3, vz3⟩ := red1_refines w3 (by rw [hw3]; omega)
  obtain ⟨z4, e4, cz4, vz4⟩ := red1_refines w4 (by rw [hw4]; omega)
  let out : Quintic := Array.make 5#usize [z0, z1, z2, z3, z4]
  refine ⟨out, ?_, ?_, ?_⟩
  · simp only [pack_base4, ea, eb, ec, ed, idx0, idx1, idx2, idx3, idx4, bind_ok, bind_lift]
    change (Aeneas.Std.bind (red1 w0) fun i15 =>
      Aeneas.Std.bind (red1 w1) fun i24 =>
        Aeneas.Std.bind (red1 w2) fun i38 =>
          Aeneas.Std.bind (red1 w3) fun i52 =>
            Aeneas.Std.bind (red1 w4) fun i64 =>
              Result.ok (Array.make 5#usize [i15, i24, i38, i52, i64])) = Result.ok out
    simp only [e0, e1, e2, e3, e4, bind_ok, out]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simpa [out, limb]
  · change eval5 (absM31 z0) (absM31 z1) (absM31 z2) (absM31 z3) (absM31 z4) = _
    rw [vz0, vz1, vz2, vz3, vz4, hw0, hw1, hw2, hw3, hw4]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have halg := pack_base4_algebra (absM31 (limb a 0)) (absM31 (limb a 1)) (absM31 (limb a 2))
      (absM31 (limb a 3)) (absM31 (limb a 4))
      (absM31 (limb b 0)) (absM31 (limb b 1)) (absM31 (limb b 2))
      (absM31 (limb b 3)) (absM31 (limb b 4))
      (absM31 (limb c 0)) (absM31 (limb c 1)) (absM31 (limb c 2))
      (absM31 (limb c 3)) (absM31 (limb c 4))
      (absM31 (limb d 0)) (absM31 (limb d 1)) (absM31 (limb d 2))
      (absM31 (limb d 3)) (absM31 (limb d 4))
    simpa only [absF, absM31] using halg

/-! ### 2. `ScalarDot` refinement for arbitrary push counts -/

def ScalarDotVal (s : ScalarDot) (n : ℕ) (v : F) : Prop :=
  s.count.val = n ∧
  (∀ i < 5, (limb s.sums i).val ≤ 10737418238 + (n % 4) * 4611686009837453316) ∧
  eval5 ((limb s.sums 0).val : M) ((limb s.sums 1).val : M) ((limb s.sums 2).val : M)
    ((limb s.sums 3).val : M) ((limb s.sums 4).val : M) = v

theorem scalar_dot_init : ∃ s, ScalarDot.new = Result.ok s ∧ ScalarDotVal s 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64, 0#usize⟩, rfl, rfl, ?_, ?_⟩
  · intro i hi; interval_cases i <;> decide
  · change eval5 (0 : M) (0 : M) (0 : M) (0 : M) (0 : M) = 0
    simp [eval5]

private theorem u64_array5_read {a : Array U64 5#usize} (i : Usize) (hi : i.val < 5) :
    Array.index_usize a i = Result.ok (limb a i.val) := by
  have hget : a.val[i.val]? = some (limb a i.val) := by
    have hlt : i.val < a.val.length := by rw [a.property]; exact hi
    rw [List.getElem?_eq_getElem hlt]
    simp [limb, List.getElem?_eq_getElem hlt]
  exact array_index_of_getElem? a i hget

private theorem limb_eq_of_getElem? {α : Type} [Inhabited α] {a : Array α 5#usize} {i : ℕ} {x : α}
    (h : a.val[i]? = some x) : limb a i = x := by
  simp [limb, h]

theorem scalar_dot_push {s : ScalarDot} {n : ℕ} {v : F} (hs : ScalarDotVal s n v)
    (hn : n + 1 < UScalar.size .Usize)
    {x : Quintic} {y : aspis_core.field.M31} (cx : CanonF x) (cy : CanonM31 y) :
    ∃ t, ScalarDot.push s x y = Result.ok t ∧
      ScalarDotVal t (n + 1) (v + absF x * algebraMap M F (absM31 y)) := by
  obtain ⟨hcnt, hbd, hval⟩ := hs
  obtain ⟨x0, x1, x2, x3, x4⟩ := cx
  have hp : p = 2147483647 := rfl
  unfold CanonM31 at x0 x1 x2 x3 x4 cy
  have hrem : n % 4 ≤ 3 := by omega
  have hprod (u : U32) (hu : u.val < p) :
      (U64.wrapping_mul (UScalar.cast .U64 u) (UScalar.cast .U64 y)).val = u.val * y.val ∧
      u.val * y.val ≤ 4611686009837453316 := by
    have hmul : u.val * y.val ≤ (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hle : (p - 1) * (p - 1) = 4611686009837453316 := by decide
    refine ⟨?_, by omega⟩
    rw [u64_mul_no_wrap (h := by rw [u32_to_u64_val, u32_to_u64_val]; omega),
      u32_to_u64_val, u32_to_u64_val]
  have hstep (k : ℕ) (hk : k < 5) (hu : (limb x k).val < p) :
      let w := U64.wrapping_add (limb s.sums k)
        (U64.wrapping_mul (UScalar.cast .U64 (limb x k)) (UScalar.cast .U64 y))
      w.val = (limb s.sums k).val + (limb x k).val * y.val ∧
      w.val ≤ 10737418238 + (n % 4 + 1) * 4611686009837453316 := by
    dsimp only
    have hb := hbd k hk
    obtain ⟨hpm, hpb⟩ := hprod (limb x k) hu
    have hno : (limb s.sums k).val + (U64.wrapping_mul (UScalar.cast .U64 (limb x k))
        (UScalar.cast .U64 y)).val < 18446744073709551616 := by
      rw [hpm]; omega
    have hw := u64_add_no_wrap (limb s.sums k) _ hno
    rw [hpm] at hw
    exact ⟨hw, by omega⟩
  obtain ⟨hw0, hb0⟩ := hstep 0 (by decide) x0
  obtain ⟨hw1, hb1⟩ := hstep 1 (by decide) x1
  obtain ⟨hw2, hb2⟩ := hstep 2 (by decide) x2
  obtain ⟨hw3, hb3⟩ := hstep 3 (by decide) x3
  obtain ⟨hw4, hb4⟩ := hstep 4 (by decide) x4
  let w : Fin 5 → U64 := fun k => U64.wrapping_add (limb s.sums k.val)
    (U64.wrapping_mul (UScalar.cast .U64 (limb x k.val)) (UScalar.cast .U64 y))
  have hcnt1 : (Usize.wrapping_add s.count 1#usize).val = n + 1 := by
    rw [usize_add_val_lt (by simp only [hcnt, UScalar.ofNatCore_val_eq]; omega), hcnt]; rfl
  have hmask : ((Usize.wrapping_add s.count 1#usize) &&& 3#usize).val = (n + 1) % 4 := by
    rw [usize_and_3, hcnt1]
  have heval_w : eval5 ((w 0).val : M) ((w 1).val : M) ((w 2).val : M) ((w 3).val : M) ((w 4).val : M) =
      v + absF x * algebraMap M F (absM31 y) := by
    rw [← hval]
    have h0' : (w 0).val = (limb s.sums 0).val + (limb x 0).val * y.val := hw0
    have h1' : (w 1).val = (limb s.sums 1).val + (limb x 1).val * y.val := hw1
    have h2' : (w 2).val = (limb s.sums 2).val + (limb x 2).val * y.val := hw2
    have h3' : (w 3).val = (limb s.sums 3).val + (limb x 3).val * y.val := hw3
    have h4' : (w 4).val = (limb s.sums 4).val + (limb x 4).val * y.val := hw4
    rw [h0', h1', h2', h3', h4']
    simp only [absF, eval5, absM31, Nat.cast_add, Nat.cast_mul, map_add, map_mul]
    ring
  obtain ⟨a0, ea0, ga0_eq, ga0_ne⟩ := array_update_ok s.sums 0#usize (w 0) (by decide)
  have hsm (k : ℕ) (hk : k < 5) : s.sums.val[k]? = some (limb s.sums k) := by
    have hlt : k < s.sums.val.length := by rw [s.sums.property]; exact hk
    rw [List.getElem?_eq_getElem hlt]
    simp [limb, List.getElem?_eq_getElem hlt]
  have r1 : Array.index_usize a0 1#usize = Result.ok (limb s.sums 1) :=
    array_index_of_getElem? a0 1#usize
      (by simp only [UScalar.ofNatCore_val_eq]; rw [ga0_ne 1 (by decide)]; exact hsm 1 (by decide))
  obtain ⟨a1, ea1, ga1_eq, ga1_ne⟩ := array_update_ok a0 1#usize (w 1) (by decide)
  have r2 : Array.index_usize a1 2#usize = Result.ok (limb s.sums 2) :=
    array_index_of_getElem? a1 2#usize
      (by simp only [UScalar.ofNatCore_val_eq]
          rw [ga1_ne 2 (by decide), ga0_ne 2 (by decide)]; exact hsm 2 (by decide))
  obtain ⟨a2, ea2, ga2_eq, ga2_ne⟩ := array_update_ok a1 2#usize (w 2) (by decide)
  have r3 : Array.index_usize a2 3#usize = Result.ok (limb s.sums 3) :=
    array_index_of_getElem? a2 3#usize
      (by simp only [UScalar.ofNatCore_val_eq]
          rw [ga2_ne 3 (by decide), ga1_ne 3 (by decide), ga0_ne 3 (by decide)]
          exact hsm 3 (by decide))
  obtain ⟨a3, ea3, ga3_eq, ga3_ne⟩ := array_update_ok a2 3#usize (w 3) (by decide)
  have r4 : Array.index_usize a3 4#usize = Result.ok (limb s.sums 4) :=
    array_index_of_getElem? a3 4#usize
      (by simp only [UScalar.ofNatCore_val_eq]
          rw [ga3_ne 4 (by decide), ga2_ne 4 (by decide), ga1_ne 4 (by decide), ga0_ne 4 (by decide)]
          exact hsm 4 (by decide))
  obtain ⟨_, back, him, _, hback⟩ := array_index_mut_ok a3 4#usize (by decide)
  let a4 := back (w 4)
  have ha4_0 : a4.val[0]? = some (w 0) := by
    rw [(hback (w 4)).2 0 (by decide), ga3_ne 0 (by decide), ga2_ne 0 (by decide),
      ga1_ne 0 (by decide)]; exact ga0_eq
  have ha4_1 : a4.val[1]? = some (w 1) := by
    rw [(hback (w 4)).2 1 (by decide), ga3_ne 1 (by decide), ga2_ne 1 (by decide)]; exact ga1_eq
  have ha4_2 : a4.val[2]? = some (w 2) := by
    rw [(hback (w 4)).2 2 (by decide), ga3_ne 2 (by decide)]; exact ga2_eq
  have ha4_3 : a4.val[3]? = some (w 3) := by
    rw [(hback (w 4)).2 3 (by decide)]; exact ga3_eq
  have ha4_4 : a4.val[4]? = some (w 4) := (hback (w 4)).1
  have hpush_step :
      ScalarDot.push s x y = (
        if ((Usize.wrapping_add s.count 1#usize) &&& 3#usize) = 0#usize then do
          let i27 ← Array.index_usize a4 0#usize
          let i28 ← fold_m31 i27
          let a5 ← Array.update a4 0#usize i28
          let i29 ← Array.index_usize a5 1#usize
          let i30 ← fold_m31 i29
          let a6 ← Array.update a5 1#usize i30
          let i31 ← Array.index_usize a6 2#usize
          let i32 ← fold_m31 i31
          let a7 ← Array.update a6 2#usize i32
          let i33 ← Array.index_usize a7 3#usize
          let i34 ← fold_m31 i33
          let a8 ← Array.update a7 3#usize i34
          let i35 ← Array.index_usize a8 4#usize
          let i36 ← fold_m31 i35
          let a9 ← Array.update a8 4#usize i36
          Result.ok ({ sums := a9, count := Usize.wrapping_add s.count 1#usize } : ScalarDot)
        else
          Result.ok ({ sums := a4, count := Usize.wrapping_add s.count 1#usize } : ScalarDot)) := by
    simp only [ScalarDot.push, idx0, idx1, idx2, idx3, idx4,
      u64_array5_read (a := s.sums) 0#usize (by decide), UScalar.ofNatCore_val_eq,
      bind_lift, bind_ok]
    have hl1 : limb a0 1 = limb s.sums 1 := limb_eq_of_getElem? (by rw [ga0_ne 1 (by decide)]; exact hsm 1 (by decide))
    have hl2 : limb a1 2 = limb s.sums 2 := limb_eq_of_getElem? (by rw [ga1_ne 2 (by decide), ga0_ne 2 (by decide)]; exact hsm 2 (by decide))
    have hl3 : limb a2 3 = limb s.sums 3 := limb_eq_of_getElem? (by rw [ga2_ne 3 (by decide), ga1_ne 3 (by decide), ga0_ne 3 (by decide)]; exact hsm 3 (by decide))
    have hl4 : limb a3 4 = limb s.sums 4 := limb_eq_of_getElem? (by rw [ga3_ne 4 (by decide), ga2_ne 4 (by decide), ga1_ne 4 (by decide), ga0_ne 4 (by decide)]; exact hsm 4 (by decide))
    rw [show Array.update s.sums 0#usize
        (U64.wrapping_add (limb s.sums 0)
          (U64.wrapping_mul (UScalar.cast .U64 (limb x 0)) (UScalar.cast .U64 y))) =
        Result.ok a0 from ea0, bind_ok, hl1,
      show Array.update a0 1#usize
        (U64.wrapping_add (limb s.sums 1)
          (U64.wrapping_mul (UScalar.cast .U64 (limb x 1)) (UScalar.cast .U64 y))) =
        Result.ok a1 from ea1, bind_ok, hl2,
      show Array.update a1 2#usize
        (U64.wrapping_add (limb s.sums 2)
          (U64.wrapping_mul (UScalar.cast .U64 (limb x 2)) (UScalar.cast .U64 y))) =
        Result.ok a2 from ea2, bind_ok, hl3,
      show Array.update a2 3#usize
        (U64.wrapping_add (limb s.sums 3)
          (U64.wrapping_mul (UScalar.cast .U64 (limb x 3)) (UScalar.cast .U64 y))) =
        Result.ok a3 from ea3, bind_ok, hl4, him, bind_ok]
    rfl
  by_cases hmod : (n + 1) % 4 = 0
  · have hcond : ((Usize.wrapping_add s.count 1#usize) &&& 3#usize) = 0#usize :=
      UScalar.eq_of_val_eq (hmask.trans hmod)
    rw [ite_eq_left hcond] at hpush_step
    have hf (k : Fin 5) : fold_m31 (w k) = Result.ok (fold64 (w k)) ∧
        (fold64 (w k)).val ≤ 10737418238 ∧ ((fold64 (w k)).val : M) = ((w k).val : M) := by
      refine ⟨fold_eq (w k), ?_, ?_⟩
      · rw [fold_val]
        exact mersenneFold_u64_bound (w k).val (by have := U64.le_max (w k); omega)
      · rw [fold_val, mersenneFold_residue]
    obtain ⟨ef0, bf0, vf0⟩ := hf 0
    obtain ⟨ef1, bf1, vf1⟩ := hf 1
    obtain ⟨ef2, bf2, vf2⟩ := hf 2
    obtain ⟨ef3, bf3, vf3⟩ := hf 3
    obtain ⟨ef4, bf4, vf4⟩ := hf 4
    obtain ⟨a5, ea5, ga5_eq, ga5_ne⟩ := array_update_ok a4 0#usize (fold64 (w 0)) (by decide)
    obtain ⟨a6, ea6, ga6_eq, ga6_ne⟩ := array_update_ok a5 1#usize (fold64 (w 1)) (by decide)
    obtain ⟨a7, ea7, ga7_eq, ga7_ne⟩ := array_update_ok a6 2#usize (fold64 (w 2)) (by decide)
    obtain ⟨a8, ea8, ga8_eq, ga8_ne⟩ := array_update_ok a7 3#usize (fold64 (w 3)) (by decide)
    obtain ⟨a9, ea9, ga9_eq, ga9_ne⟩ := array_update_ok a8 4#usize (fold64 (w 4)) (by decide)
    have ha9_0 : limb a9 0 = fold64 (w 0) := limb_eq_of_getElem? (by
      rw [ga9_ne 0 (by decide), ga8_ne 0 (by decide), ga7_ne 0 (by decide),
        ga6_ne 0 (by decide)]; exact ga5_eq)
    have ha9_1 : limb a9 1 = fold64 (w 1) := limb_eq_of_getElem? (by
      rw [ga9_ne 1 (by decide), ga8_ne 1 (by decide), ga7_ne 1 (by decide)]; exact ga6_eq)
    have ha9_2 : limb a9 2 = fold64 (w 2) := limb_eq_of_getElem? (by
      rw [ga9_ne 2 (by decide), ga8_ne 2 (by decide)]; exact ga7_eq)
    have ha9_3 : limb a9 3 = fold64 (w 3) := limb_eq_of_getElem? (by
      rw [ga9_ne 3 (by decide)]; exact ga8_eq)
    have ha9_4 : limb a9 4 = fold64 (w 4) := limb_eq_of_getElem? ga9_eq
    have hr5 : Array.index_usize a5 1#usize = Result.ok (w 1) :=
      array_index_of_getElem? a5 1#usize
        (by simp only [UScalar.ofNatCore_val_eq]; rw [ga5_ne 1 (by decide)]; exact ha4_1)
    have hr6 : Array.index_usize a6 2#usize = Result.ok (w 2) :=
      array_index_of_getElem? a6 2#usize
        (by simp only [UScalar.ofNatCore_val_eq]
            rw [ga6_ne 2 (by decide), ga5_ne 2 (by decide)]; exact ha4_2)
    have hr7 : Array.index_usize a7 3#usize = Result.ok (w 3) :=
      array_index_of_getElem? a7 3#usize
        (by simp only [UScalar.ofNatCore_val_eq]
            rw [ga7_ne 3 (by decide), ga6_ne 3 (by decide), ga5_ne 3 (by decide)]; exact ha4_3)
    have hr8 : Array.index_usize a8 4#usize = Result.ok (w 4) :=
      array_index_of_getElem? a8 4#usize
        (by simp only [UScalar.ofNatCore_val_eq]
            rw [ga8_ne 4 (by decide), ga7_ne 4 (by decide), ga6_ne 4 (by decide), ga5_ne 4 (by decide)]
            exact ha4_4)
    refine ⟨{ sums := a9, count := Usize.wrapping_add s.count 1#usize }, ?_, hcnt1, ?_, ?_⟩
    · rw [hpush_step]
      simp only [array_index_of_getElem? a4 0#usize ha4_0, ef0, ea5, hr5, ef1, ea6,
        hr6, ef2, ea7, hr7, ef3, ea8, hr8, ef4, ea9, bind_ok]
    · intro i hi
      rw [hmod]
      interval_cases i
      · rw [ha9_0]; omega
      · rw [ha9_1]; omega
      · rw [ha9_2]; omega
      · rw [ha9_3]; omega
      · rw [ha9_4]; omega
    · rw [ha9_0, ha9_1, ha9_2, ha9_3, ha9_4, vf0, vf1, vf2, vf3, vf4, heval_w]
  · have hcond : ¬ ((Usize.wrapping_add s.count 1#usize) &&& 3#usize) = 0#usize := by
      intro heq
      exact hmod (hmask.symm.trans (congrArg UScalar.val heq))
    rw [ite_eq_right hcond] at hpush_step
    have hrem1 : (n + 1) % 4 = n % 4 + 1 := by omega
    have hl0 : limb a4 0 = w 0 := limb_eq_of_getElem? ha4_0
    have hl1 : limb a4 1 = w 1 := limb_eq_of_getElem? ha4_1
    have hl2 : limb a4 2 = w 2 := limb_eq_of_getElem? ha4_2
    have hl3 : limb a4 3 = w 3 := limb_eq_of_getElem? ha4_3
    have hl4 : limb a4 4 = w 4 := limb_eq_of_getElem? ha4_4
    refine ⟨{ sums := a4, count := Usize.wrapping_add s.count 1#usize }, hpush_step, hcnt1, ?_, ?_⟩
    · intro i hi
      rw [hrem1]
      interval_cases i
      · rw [hl0]; exact hb0
      · rw [hl1]; exact hb1
      · rw [hl2]; exact hb2
      · rw [hl3]; exact hb3
      · rw [hl4]; exact hb4
    · rw [hl0, hl1, hl2, hl3, hl4]; exact heval_w

theorem scalar_dot_finish {s : ScalarDot} {n : ℕ} {v : F} (hs : ScalarDotVal s n v) :
    ∃ z, ScalarDot.finish s = Result.ok z ∧ CanonF z ∧ absF z = v := by
  obtain ⟨_, _, hval⟩ := hs
  obtain ⟨z0, e0, cz0, vz0⟩ := reduce_twice (limb s.sums 0)
  obtain ⟨z1, e1, cz1, vz1⟩ := reduce_twice (limb s.sums 1)
  obtain ⟨z2, e2, cz2, vz2⟩ := reduce_twice (limb s.sums 2)
  obtain ⟨z3, e3, cz3, vz3⟩ := reduce_twice (limb s.sums 3)
  obtain ⟨z4, e4, cz4, vz4⟩ := reduce_twice (limb s.sums 4)
  let z : Quintic := Array.make 5#usize [z0, z1, z2, z3, z4]
  refine ⟨z, ?_, ?_, ?_⟩
  · simp only [ScalarDot.finish, u64_array5_read (a := s.sums) 0#usize (by decide),
      u64_array5_read (a := s.sums) 1#usize (by decide),
      u64_array5_read (a := s.sums) 2#usize (by decide),
      u64_array5_read (a := s.sums) 3#usize (by decide),
      u64_array5_read (a := s.sums) 4#usize (by decide),
      UScalar.ofNatCore_val_eq, e0, e1, e2, e3, e4, bind_ok, z]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simpa [z, limb]
  · simp only [absF, z, limb]
    change eval5 (absM31 z0) (absM31 z1) (absM31 z2) (absM31 z3) (absM31 z4) = v
    rw [vz0, vz1, vz2, vz3, vz4]
    exact hval

/-! ### 3. `Selectors24.expand`, `boxed_at_point`, `row`, `terminal_f5w24_loop0` -/

def SelectorsOK (sel : Selectors24) (x : Fin 10 → F) : Prop :=
  (∀ b : Fin 64, ∃ q, sel.high.val[b.val]? = some q ∧ CanonF q ∧
    absF q = Payment.blockSelector x b.val) ∧
  (∀ l : Fin 16, ∃ q, sel.low.val[l.val]? = some q ∧ CanonF q ∧
    absF q = Payment.localSelector x l.val)

private def expandSpec (k : ℕ) (f : ℕ → F) (r : ℕ) : F :=
  ∏ j : Fin k, if r.testBit (k - 1 - j.val) then f j.val else 1 - f j.val

private theorem expandSpec_zero (f : ℕ → F) (r : ℕ) : expandSpec 0 f r = 1 := by
  simp [expandSpec]

private theorem expandSpec_succ (k : ℕ) (f : ℕ → F) (r : ℕ) (b : Bool) :
    expandSpec (k + 1) f (2 * r + if b then 1 else 0) =
      expandSpec k f r * (if b then f k else 1 - f k) := by
  unfold expandSpec
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have hpos : k + 1 - 1 - j.val = (k - 1 - j.val) + 1 := by omega
    rw [Fin.val_castSucc, hpos]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.testBit_succ]
      rw [show (2 * r) / 2 = r by omega]
    · simp only [↓reduceIte, Nat.testBit_succ]
      rw [show (2 * r + 1) / 2 = r by omega]
  · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self]
    cases b
    · simp [Nat.testBit_zero]
    · simp [Nat.testBit_zero]

private theorem expand_inner_refines {N : Usize} (hN : N.val ≤ 64)
    (m : Multiplier) (hm : built m)
    (out : Array Quintic N) (old : ℕ → F) (len : ℕ) (hlen : 2 * len ≤ N.val)
    (idx : Usize) (hidx : idx.val ≤ len)
    (hpre_old : ∀ r < idx.val, ∃ q, out.val[r]? = some q ∧ CanonF q ∧ absF q = old r)
    (hpre_new : ∀ r, idx.val ≤ r → r < len →
      (∃ q0, out.val[2 * r]? = some q0 ∧ CanonF q0 ∧ absF q0 = old r * (1 - absF m.value)) ∧
      (∃ q1, out.val[2 * r + 1]? = some q1 ∧ CanonF q1 ∧ absF q1 = old r * absF m.value)) :
    ∃ out', Selectors24.expand_loop0_loop0 out m idx = Result.ok out' ∧
      ∀ r < len,
        (∃ q0, out'.val[2 * r]? = some q0 ∧ CanonF q0 ∧ absF q0 = old r * (1 - absF m.value)) ∧
        (∃ q1, out'.val[2 * r + 1]? = some q1 ∧ CanonF q1 ∧ absF q1 = old r * absF m.value) := by
  have hS := usize_size_ge
  induction hn : idx.val generalizing out idx with
  | zero =>
    have hz : idx = 0#usize := UScalar.eq_of_val_eq hn
    refine ⟨out, ?_, fun r hr => hpre_new r (by omega) hr⟩
    unfold Selectors24.expand_loop0_loop0
    rw [loop]
    simp [Selectors24.expand_loop0_loop0.body, hz]
  | succ k ih =>
    have hgt : idx > 0#usize := by
      change (0#usize).val < idx.val
      simp only [UScalar.ofNatCore_val_eq]; omega
    have hidx1 : (Usize.wrapping_sub idx 1#usize).val = k := by
      rw [usize_sub_val_le (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [hn, UScalar.ofNatCore_val_eq]; omega
    obtain ⟨par, hpar, cpar, vpar⟩ := hpre_old k (by omega)
    have hread : Array.index_usize out (Usize.wrapping_sub idx 1#usize) = Result.ok par :=
      array_index_of_getElem? out _ (by rw [hidx1]; exact hpar)
    obtain ⟨right, eright, cright, vright⟩ := prepared_mul m par hm cpar
    obtain ⟨left, eleft, cleft, vleft⟩ := f_sub par right cpar cright
    have hi0 : (Usize.wrapping_mul 2#usize (Usize.wrapping_sub idx 1#usize)).val = 2 * k := by
      rw [usize_mul_val_lt (by simp only [hidx1, UScalar.ofNatCore_val_eq]; omega), hidx1]; rfl
    have hi1 : (Usize.wrapping_add (Usize.wrapping_mul 2#usize (Usize.wrapping_sub idx 1#usize))
        1#usize).val = 2 * k + 1 := by
      rw [usize_add_val_lt (by simp only [hi0, UScalar.ofNatCore_val_eq]; omega), hi0]; rfl
    obtain ⟨out1, eup0, hup0_eq, hup0_ne⟩ :=
      array_update_ok out (Usize.wrapping_mul 2#usize (Usize.wrapping_sub idx 1#usize)) left
        (by rw [hi0]; omega)
    obtain ⟨out2, eup1, hup1_eq, hup1_ne⟩ :=
      array_update_ok out1
        (Usize.wrapping_add (Usize.wrapping_mul 2#usize (Usize.wrapping_sub idx 1#usize)) 1#usize)
        right (by rw [hi1]; omega)
    have hold2 : ∀ r < (Usize.wrapping_sub idx 1#usize).val,
        ∃ q, out2.val[r]? = some q ∧ CanonF q ∧ absF q = old r := by
      intro r hr
      rw [hidx1] at hr
      rw [hup1_ne r (by rw [hi1]; omega), hup0_ne r (by rw [hi0]; omega)]
      exact hpre_old r (by omega)
    have hnew2 : ∀ r, (Usize.wrapping_sub idx 1#usize).val ≤ r → r < len →
        (∃ q0, out2.val[2 * r]? = some q0 ∧ CanonF q0 ∧ absF q0 = old r * (1 - absF m.value)) ∧
        (∃ q1, out2.val[2 * r + 1]? = some q1 ∧ CanonF q1 ∧ absF q1 = old r * absF m.value) := by
      intro r hkr hrl
      rw [hidx1] at hkr
      by_cases heq : r = k
      · subst heq
        constructor
        · refine ⟨left, ?_, cleft, ?_⟩
          · rw [hup1_ne (2 * r) (by rw [hi1]; omega), ← hi0]; exact hup0_eq
          · rw [vleft, vright, vpar]; ring
        · refine ⟨right, ?_, cright, ?_⟩
          · rw [← hi1]; exact hup1_eq
          · rw [vright, vpar]
      · obtain ⟨h0, h1⟩ := hpre_new r (by omega) hrl
        constructor
        · rw [hup1_ne (2 * r) (by rw [hi1]; omega), hup0_ne (2 * r) (by rw [hi0]; omega)]
          exact h0
        · rw [hup1_ne (2 * r + 1) (by rw [hi1]; omega), hup0_ne (2 * r + 1) (by rw [hi0]; omega)]
          exact h1
    obtain ⟨out', hrun', hout'⟩ := ih out2 (Usize.wrapping_sub idx 1#usize) (by omega) hold2 hnew2 hidx1
    refine ⟨out', ?_, hout'⟩
    have hbody : Selectors24.expand_loop0_loop0.body m out idx =
        Result.ok (ControlFlow.cont (out2, Usize.wrapping_sub idx 1#usize)) := by
      simp only [Selectors24.expand_loop0_loop0.body, hgt, ↓reduceIte, bind_lift, hread, eright,
        eleft, eup0, eup1, bind_ok]
    unfold Selectors24.expand_loop0_loop0
    rw [loop]
    simp only [hbody, bind_ok]
    exact hrun'

private theorem expand_outer_refines {N : Usize} (hN : N.val ≤ 64)
    (coords : Slice Quintic) (k : ℕ) (hk : coords.val.length = k) (hpow : 2 ^ k = N.val)
    (f : ℕ → F)
    (hcoords : ∀ j < k, ∃ q, coords.val[j]? = some q ∧ CanonF q ∧ absF q = f j)
    (out : Array Quintic N) (bit len : Usize) (hbit : bit.val ≤ k) (hlen : len.val = 2 ^ bit.val)
    (hinv : ∀ r < 2 ^ bit.val, ∃ q, out.val[r]? = some q ∧ CanonF q ∧
      absF q = expandSpec bit.val f r) :
    ∃ out', Selectors24.expand_loop0 coords out len bit = Result.ok out' ∧
      ∀ r < 2 ^ k, ∃ q, out'.val[r]? = some q ∧ CanonF q ∧ absF q = expandSpec k f r := by
  have hS := usize_size_ge
  induction hd : k - bit.val generalizing out bit len with
  | zero =>
    have hbk : bit.val = k := by omega
    have hnot : ¬ (bit < Slice.len coords) := by
      change ¬ (bit.val < coords.val.length); omega
    refine ⟨out, ?_, ?_⟩
    · unfold Selectors24.expand_loop0
      rw [loop]
      simp [Selectors24.expand_loop0.body, hnot]
    · intro r hr
      have hr' : r < 2 ^ bit.val := by rw [hbk]; exact hr
      obtain ⟨q, hq, cq, vq⟩ := hinv r hr'
      exact ⟨q, hq, cq, by rw [vq, hbk]⟩
  | succ rem ih =>
    have hlt : bit.val < k := by omega
    have hcond : bit < Slice.len coords := by
      change bit.val < coords.val.length; omega
    obtain ⟨c, hc, cc, vc⟩ := hcoords bit.val hlt
    have hread : Slice.index_usize coords bit = Result.ok c := slice_index_of_getElem? coords bit hc
    obtain ⟨m, em, hmv, hm⟩ := build_multiplier c cc
    have h2len : 2 * len.val ≤ N.val := by
      rw [hlen, ← hpow]
      have : 2 ^ (bit.val + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      simpa [Nat.pow_succ, Nat.mul_comm] using this
    obtain ⟨out1, e1, hout1⟩ := expand_inner_refines hN m hm out
      (fun r => expandSpec bit.val f r) len.val h2len len le_rfl
      (by intro r hr; exact hinv r (by omega)) (by intro r h1 h2; omega)
    have hlen1 : (Usize.wrapping_shl len 1#u32).val = 2 ^ (bit.val + 1) := by
      rw [usize_shl1_val (by omega), hlen, Nat.pow_succ]
    have hbit1 : (Usize.wrapping_add bit 1#usize).val = bit.val + 1 := by
      have hbit64 : bit.val < 64 := by
        have := Nat.lt_two_pow_self (n := bit.val); omega
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    have hinv1 : ∀ r < 2 ^ (Usize.wrapping_add bit 1#usize).val,
        ∃ q, out1.val[r]? = some q ∧ CanonF q ∧
          absF q = expandSpec (Usize.wrapping_add bit 1#usize).val f r := by
      intro r hr
      rw [hbit1] at hr ⊢
      have hqlt : r / 2 < len.val := by
        rw [hlen]
        have : 2 ^ (bit.val + 1) = 2 * 2 ^ bit.val := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      obtain ⟨h0, h1⟩ := hout1 (r / 2) hqlt
      by_cases hpar : r % 2 = 0
      · have hr_eq : 2 * (r / 2) = r := by omega
        obtain ⟨q0, hq0, cq0, vq0⟩ := h0
        refine ⟨q0, hr_eq ▸ hq0, cq0, ?_⟩
        rw [vq0, hmv, vc]
        have hspec := expandSpec_succ bit.val f (r / 2) false
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hr_eq] at hspec
        exact hspec.symm
      · have hr_eq : 2 * (r / 2) + 1 = r := by omega
        obtain ⟨q1, hq1, cq1, vq1⟩ := h1
        refine ⟨q1, hr_eq ▸ hq1, cq1, ?_⟩
        rw [vq1, hmv, vc]
        have hspec := expandSpec_succ bit.val f (r / 2) true
        simp only [↓reduceIte, hr_eq] at hspec
        exact hspec.symm
    obtain ⟨out', e2, hout'⟩ := ih out1 (Usize.wrapping_add bit 1#usize)
      (Usize.wrapping_shl len 1#u32) (by omega) (by rw [hbit1]; exact hlen1) hinv1 (by omega)
    refine ⟨out', ?_, hout'⟩
    have hbody : Selectors24.expand_loop0.body coords out len bit =
        Result.ok (ControlFlow.cont (out1, Usize.wrapping_shl len 1#u32, Usize.wrapping_add bit 1#usize)) := by
      simp only [Selectors24.expand_loop0.body, hcond, ↓reduceIte, hread, em, e1, bind_ok, bind_lift]
    unfold Selectors24.expand_loop0
    rw [loop]
    simp only [hbody, bind_ok]
    exact e2

theorem expand_refines {N : Usize} (hN : N.val ≤ 64)
    (coords : Slice Quintic) (k : ℕ) (hk : coords.val.length = k) (hpow : 2 ^ k = N.val)
    (f : ℕ → F)
    (hcoords : ∀ j < k, ∃ q, coords.val[j]? = some q ∧ CanonF q ∧ absF q = f j) :
    ∃ out, Selectors24.expand N coords = Result.ok out ∧
      ∀ r < 2 ^ k, ∃ q, out.val[r]? = some q ∧ CanonF q ∧ absF q = expandSpec k f r := by
  have hNpos : 0 < N.val := by rw [← hpow]; exact Nat.two_pow_pos k
  obtain ⟨a, ea, ha_eq, _⟩ := array_update_ok (Array.repeat N Quintic.ZERO) 0#usize Quintic.ONE hNpos
  have hinv0 : ∀ r < 2 ^ (0#usize).val, ∃ q, a.val[r]? = some q ∧ CanonF q ∧
      absF q = expandSpec (0#usize).val f r := by
    intro r hr
    have hr0 : r = 0 := by change r < 1 at hr; omega
    subst hr0
    refine ⟨Quintic.ONE, ha_eq, canon_quintic_one, ?_⟩
    rw [absF_one]; exact (expandSpec_zero f 0).symm
  obtain ⟨out, eout, hout⟩ := expand_outer_refines hN coords k hk hpow f hcoords a 0#usize 1#usize
    (Nat.zero_le k) rfl hinv0
  refine ⟨out, ?_, hout⟩
  simp only [Selectors24.expand, ea, bind_ok]
  exact eout

theorem boxed_at_point_refines (alpha : Array Quintic 10#usize) (x : Fin 10 → F)
    (halpha : ∀ i : Fin 10, ∃ q, alpha.val[i.val]? = some q ∧ CanonF q ∧ absF q = x i) :
    ∃ sel, Selectors24.boxed_at_point alpha = Result.ok sel ∧ SelectorsOK sel x := by
  obtain ⟨s0, es0, hs0_val⟩ := array_range_to_ok alpha 6#usize (by decide)
  obtain ⟨s1, es1, hs1_val⟩ := array_range_from_ok alpha 6#usize (by decide)
  let f0 : ℕ → F := fun j => if h : j < 10 then x ⟨j, h⟩ else 0
  let f1 : ℕ → F := fun j => if h : 6 + j < 10 then x ⟨6 + j, h⟩ else 0
  obtain ⟨high, ehigh, hhigh⟩ := expand_refines (N := 64#usize) (by decide) s0 6
    (by rw [hs0_val, List.length_take, alpha.property]; decide) (by decide) f0
    (by
      intro j hj
      obtain ⟨q, hq, cq, vq⟩ := halpha ⟨j, by omega⟩
      refine ⟨q, ?_, cq, ?_⟩
      · rw [hs0_val]; simp only [UScalar.ofNatCore_val_eq]; rw [List.getElem?_take_of_lt hj]; exact hq
      · simp [f0, show j < 10 by omega, vq])
  obtain ⟨low, elow, hlow⟩ := expand_refines (N := 16#usize) (by decide) s1 4
    (by rw [hs1_val, List.length_drop, alpha.property]; decide) (by decide) f1
    (by
      intro j hj
      obtain ⟨q, hq, cq, vq⟩ := halpha ⟨6 + j, by omega⟩
      refine ⟨q, ?_, cq, ?_⟩
      · rw [hs1_val]; simp only [UScalar.ofNatCore_val_eq]; rw [List.getElem?_drop]; exact hq
      · simp [f1, show 6 + j < 10 by omega, vq])
  refine ⟨{ high, low }, ?_, ?_, ?_⟩
  · simp only [Selectors24.boxed_at_point, es0, ehigh, es1, elow, bind_ok]
  · intro b
    obtain ⟨q, hq, cq, vq⟩ := hhigh b.val b.isLt
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]; unfold expandSpec Payment.blockSelector
    apply Finset.prod_congr rfl; intro j _
    simp [f0, show j.val < 10 by omega]
  · intro l
    obtain ⟨q, hq, cq, vq⟩ := hlow l.val l.isLt
    refine ⟨q, hq, cq, ?_⟩
    rw [vq]; unfold expandSpec Payment.localSelector
    apply Finset.prod_congr rfl; intro j _
    simp [f1, show 6 + j.val < 10 by omega]

theorem selector_eq_mul (x : Fin 10 → F) (r : ℕ) :
    Payment.selector x r = Payment.blockSelector x (r / 16) * Payment.localSelector x (r % 16) := by
  unfold Payment.selector Payment.blockSelector Payment.localSelector
  have hsplit : (∏ i : Fin 10, if r.testBit (9 - i.val) then x i else 1 - x i) =
      (∏ i : Fin 6, if r.testBit (9 - i.val) then x ⟨i.val, by omega⟩ else 1 - x ⟨i.val, by omega⟩) *
      (∏ i : Fin 4, if r.testBit (9 - (6 + i.val)) then x ⟨6 + i.val, by omega⟩
        else 1 - x ⟨6 + i.val, by omega⟩) := by
    let g : Fin 10 → F := fun i => if r.testBit (9 - i.val) then x i else 1 - x i
    change (∏ i : Fin 10, g i) = (∏ i : Fin 6, g ⟨i.val, by omega⟩) *
      (∏ i : Fin 4, g ⟨6 + i.val, by omega⟩)
    rw [Fin.prod_univ_add (a := 6) (b := 4)]
    rfl
  rw [hsplit]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have hbit : r.testBit (9 - i.val) = (r / 16).testBit (5 - i.val) := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_div_two_pow, show 5 - i.val + 4 = 9 - i.val by omega]
    rw [hbit]
  · apply Finset.prod_congr rfl
    intro i _
    have hbit : r.testBit (9 - (6 + i.val)) = (r % 16).testBit (3 - i.val) := by
      have hidx : 9 - (6 + i.val) = 3 - i.val := by omega
      have hlt : 3 - i.val < 4 := by omega
      rw [hidx, show (16 : ℕ) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]
      simp [hlt]
    rw [hbit]

theorem selectors_row_refines {sel : Selectors24} {x : Fin 10 → F} (hsel : SelectorsOK sel x)
    (row : Usize) (hrow : row.val < 1024) :
    ∃ q, Selectors24.row sel row = Result.ok q ∧ CanonF q ∧ absF q = Payment.selector x row.val := by
  have hshr := usize_shr4_val row
  have hand := usize_and_15 row
  obtain ⟨qh, hqh, cqh, vqh⟩ := hsel.1 ⟨row.val / 16, by omega⟩
  obtain ⟨ql, hql, cql, vql⟩ := hsel.2 ⟨row.val % 16, by omega⟩
  have hr_h : Array.index_usize sel.high (Usize.wrapping_shr row 4#u32) = Result.ok qh :=
    array_index_of_getElem? sel.high _ (by rw [hshr]; exact hqh)
  have hr_l : Array.index_usize sel.low (row &&& 15#usize) = Result.ok ql :=
    array_index_of_getElem? sel.low _ (by rw [hand]; exact hql)
  obtain ⟨q, eq, cq, vq⟩ := f_mul qh ql cqh cql
  refine ⟨q, ?_, cq, ?_⟩
  · simp only [Selectors24.row, bind_lift, hr_h, hr_l, bind_ok]
    exact eq
  · rw [vq, vqh, vql, selector_eq_mul]

private theorem poseidon_block_loop_refines {sel : Selectors24} {x : Fin 10 → F}
    (hsel : SelectorsOK sel x) (acc : Quintic) (cacc : CanonF acc) (b : Usize) (hb : b.val ≤ 57) :
    ∃ out, terminal_f5w24_loop0 sel acc b = Result.ok (sel, out) ∧ CanonF out ∧
      absF out = absF acc + ∑ j : Fin 57, if b.val ≤ j.val then Payment.blockSelector x j.val else 0 := by
  have hS := usize_size_ge
  induction hd : 57 - b.val generalizing acc b with
  | zero =>
    have hb57 : b.val = 57 := by omega
    have hnot : ¬ (b < 57#usize) := by change ¬ (b.val < 57); omega
    refine ⟨acc, ?_, cacc, ?_⟩
    · unfold terminal_f5w24_loop0
      rw [loop]
      simp [terminal_f5w24_loop0.body, hnot]
    · have hzero : ∀ j : Fin 57, ¬ (b.val ≤ j.val) := by intro j; omega
      simp [hzero]
  | succ rem ih =>
    have hlt : b.val < 57 := by omega
    have hcond : b < 57#usize := hlt
    obtain ⟨q, hq, cq, vq⟩ := hsel.1 ⟨b.val, by omega⟩
    have hread : Array.index_usize sel.high b = Result.ok q := array_index_of_getElem? sel.high b hq
    obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := f_add acc q cacc cq
    have hb1 : (Usize.wrapping_add b 1#usize).val = b.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨out, eout, cout, vout⟩ := ih acc1 cacc1 (Usize.wrapping_add b 1#usize) (by omega) (by omega)
    refine ⟨out, ?_, cout, ?_⟩
    · have hbody : terminal_f5w24_loop0.body sel acc b =
          Result.ok (ControlFlow.cont (acc1, Usize.wrapping_add b 1#usize)) := by
        simp only [terminal_f5w24_loop0.body, hcond, ↓reduceIte, hread, eacc1, bind_ok, bind_lift]
      unfold terminal_f5w24_loop0
      rw [loop]
      simp only [hbody, bind_ok]
      exact eout
    · rw [vout, vacc1, vq, hb1]
      have hsplit : (∑ j : Fin 57, if b.val ≤ j.val then Payment.blockSelector x j.val else 0) =
          Payment.blockSelector x b.val +
          (∑ j : Fin 57, if b.val + 1 ≤ j.val then Payment.blockSelector x j.val else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨b.val, hlt⟩ : Fin 57))]
        simp only [le_refl, ↓reduceIte]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨b.val, hlt⟩ : Fin 57))]
        simp only [show ¬ (b.val + 1 ≤ b.val) by omega, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j.val ≠ b.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hle : b.val ≤ j.val
        · rw [if_pos hle, if_pos (by omega)]
        · rw [if_neg hle, if_neg (by omega)]
      rw [hsplit]; ring

theorem poseidon_block_refines {sel : Selectors24} {x : Fin 10 → F} (hsel : SelectorsOK sel x) :
    ∃ blk, terminal_f5w24_loop0 sel Quintic.ZERO 0#usize = Result.ok (sel, blk) ∧
      CanonF blk ∧ absF blk = Payment.block x := by
  obtain ⟨blk, eblk, cblk, vblk⟩ :=
    poseidon_block_loop_refines hsel Quintic.ZERO canon_quintic_zero 0#usize (by decide)
  refine ⟨blk, eblk, cblk, ?_⟩
  rw [vblk, absF_zero, zero_add]
  unfold Payment.block
  apply Finset.sum_congr rfl
  intro j _
  simp

/-! ### 4. `Selectors24.active` refinement (V2-PIN-5) -/

private def activeClass (b : ℕ) : ℕ :=
  if b == 63 then 1
  else if b == 53 || b == 56 then 2
  else if b == 0 || b == 1 || b == 25 || b == 27 || b == 30 then 3
  else if b == 2 || (4 ≤ b && b ≤ 24) || b == 26 || b == 28 || b == 31 || (33 ≤ b && b ≤ 52) || b == 54 || b == 55 then 4
  else if 57 ≤ b && b ≤ 62 then 5
  else if b == 29 || b == 32 then 6
  else 0

private def activeLow (cls l : ℕ) : Bool :=
  match cls with
  | 1 => l == 0 || l == 2 || l == 4 || l == 6 || l == 7 || l == 9
  | 2 => l == 0 || l == 12
  | 3 => l == 11 || l == 12
  | 4 => l == 0 || l == 11 || l == 12
  | 5 => l == 1 || l == 2 || l == 5 || l == 6 || l == 9 || l == 10 || l == 13 || l == 14
  | 6 => l == 0 || l == 11
  | _ => false

private theorem activeClass_eq_not_inactive (b : Fin 64) (l : Fin 16) :
    (!Payment.Pin3.inactive (V2.ZK.Concrete.row (16 * b.val + l.val))) =
      activeLow (activeClass b.val) l.val := by
  have h : ∀ b : Fin 64, ∀ l : Fin 16,
      (!Payment.Pin3.inactive (V2.ZK.Concrete.row (16 * b.val + l.val))) =
        activeLow (activeClass b.val) l.val := by
    decide
  exact h b l

private theorem activeLow_sum (L : Fin 16 → F) (cls : ℕ) :
    (∑ l : Fin 16, if activeLow cls l.val then L l else 0) =
    match cls with
    | 1 => L 0 + L 2 + L 4 + L 6 + L 7 + L 9
    | 2 => L 0 + L 12
    | 3 => L 11 + L 12
    | 4 => L 0 + L 11 + L 12
    | 5 => L 1 + L 2 + L 5 + L 6 + L 9 + L 10 + L 13 + L 14
    | 6 => L 0 + L 11
    | _ => 0 := by
  have hlow (p : Fin 16 → Bool) : (∑ l : Fin 16, if p l then L l else 0) =
      (if p 0 then L 0 else 0) + (if p 1 then L 1 else 0) + (if p 2 then L 2 else 0) +
      (if p 3 then L 3 else 0) + (if p 4 then L 4 else 0) + (if p 5 then L 5 else 0) +
      (if p 6 then L 6 else 0) + (if p 7 then L 7 else 0) + (if p 8 then L 8 else 0) +
      (if p 9 then L 9 else 0) + (if p 10 then L 10 else 0) + (if p 11 then L 11 else 0) +
      (if p 12 then L 12 else 0) + (if p 13 then L 13 else 0) + (if p 14 then L 14 else 0) +
      (if p 15 then L 15 else 0) := by
    simp [Fin.sum_univ_succ]; ring
  rw [hlow]
  rcases cls with _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [activeLow]

private def grp4List : List ℕ :=
  [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   26, 28, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52,
   54, 55]

private theorem activeAt_eq_five_terms (x : Fin 10 → F) :
    Payment.Pin3.activeAt x =
      Payment.blockSelector x 63 *
        (Payment.localSelector x 0 + Payment.localSelector x 2 + Payment.localSelector x 4 +
         Payment.localSelector x 6 + Payment.localSelector x 7 + Payment.localSelector x 9) +
      (Payment.blockSelector x 29 + Payment.blockSelector x 32) *
        (Payment.localSelector x 0 + Payment.localSelector x 11) +
      (Payment.blockSelector x 53 + Payment.blockSelector x 56) *
        (Payment.localSelector x 0 + Payment.localSelector x 12) +
      (Payment.blockSelector x 0 + Payment.blockSelector x 1 + Payment.blockSelector x 25 +
       Payment.blockSelector x 27 + Payment.blockSelector x 30) *
        (Payment.localSelector x 11 + Payment.localSelector x 12) +
      (grp4List.map (Payment.blockSelector x)).sum *
        (Payment.localSelector x 0 + Payment.localSelector x 11 + Payment.localSelector x 12) +
      (Payment.blockSelector x 57 + Payment.blockSelector x 58 + Payment.blockSelector x 59 +
       Payment.blockSelector x 60 + Payment.blockSelector x 61 + Payment.blockSelector x 62) *
        (Payment.localSelector x 1 + Payment.localSelector x 2 + Payment.localSelector x 5 +
         Payment.localSelector x 6 + Payment.localSelector x 9 + Payment.localSelector x 10 +
         Payment.localSelector x 13 + Payment.localSelector x 14) := by
  let H : Fin 64 → F := fun b => Payment.blockSelector x b.val
  let L : Fin 16 → F := fun l => Payment.localSelector x l.val
  have h1024 : Payment.Pin3.activeAt x =
      ∑ b : Fin 64, H b * ∑ l : Fin 16, if activeLow (activeClass b.val) l.val then L l else 0 := by
    unfold Payment.Pin3.activeAt
    let e : Fin 64 × Fin 16 ≃ Fin 1024 := finProdFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have he : (e (b, l)).val = 16 * b.val + l.val := by
      simp only [e, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      omega
    rw [he]
    have hact := activeClass_eq_not_inactive b l
    have hmul : Payment.selector x (16 * b.val + l.val) = H b * L l := by
      rw [selector_eq_mul]
      have hd : (16 * b.val + l.val) / 16 = b.val := by omega
      have hm : (16 * b.val + l.val) % 16 = l.val := by omega
      rw [hd, hm]
    cases hin : Payment.Pin3.inactive (V2.ZK.Concrete.row (16 * b.val + l.val)) <;>
      simp [hin] at hact <;> simp [hact, hmul]
  rw [h1024]
  let l1 := L 0 + L 2 + L 4 + L 6 + L 7 + L 9
  let l2 := L 0 + L 12
  let l3 := L 11 + L 12
  let l4 := L 0 + L 11 + L 12
  let l5 := L 1 + L 2 + L 5 + L 6 + L 9 + L 10 + L 13 + L 14
  let l6 := L 0 + L 11
  have hsum_eq : (∑ b : Fin 64, H b * ∑ l : Fin 16, if activeLow (activeClass b.val) l.val then L l else 0) =
      (∑ b : Fin 64, if activeClass b.val = 1 then H b else 0) * l1 +
      (∑ b : Fin 64, if activeClass b.val = 6 then H b else 0) * l6 +
      (∑ b : Fin 64, if activeClass b.val = 2 then H b else 0) * l2 +
      (∑ b : Fin 64, if activeClass b.val = 3 then H b else 0) * l3 +
      (∑ b : Fin 64, if activeClass b.val = 4 then H b else 0) * l4 +
      (∑ b : Fin 64, if activeClass b.val = 5 then H b else 0) * l5 := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    rw [activeLow_sum]
    have hbd : activeClass b.val ≤ 6 := by
      unfold activeClass; split_ifs <;> omega
    rcases h : activeClass b.val with _ | _ | _ | _ | _ | _ | _ | k
    · simp [l1, l2, l3, l4, l5, l6]
    · simp [l1, l2, l3, l4, l5, l6]
    · simp [l1, l2, l3, l4, l5, l6]
    · simp [l1, l2, l3, l4, l5, l6]
    · simp [l1, l2, l3, l4, l5, l6]
    · simp [l1, l2, l3, l4, l5, l6]
    · simp [l1, l2, l3, l4, l5, l6]
    · omega
  rw [hsum_eq]
  have hpt (k : Fin 64) : H k = ∑ b : Fin 64, if b.val = k.val then H b else 0 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [show b.val ≠ k.val from fun h => hb (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hc1 : ∀ b : Fin 64, (activeClass b.val = 1) ↔ (b.val = 63) := by decide
  have hc2 : ∀ b : Fin 64, (activeClass b.val = 2) ↔ (b.val = 53 ∨ b.val = 56) := by decide
  have hc3 : ∀ b : Fin 64, (activeClass b.val = 3) ↔
      (b.val = 0 ∨ b.val = 1 ∨ b.val = 25 ∨ b.val = 27 ∨ b.val = 30) := by decide
  have hc4 : ∀ b : Fin 64, (activeClass b.val = 4) ↔ (b.val ∈ grp4List) := by decide
  have hc5 : ∀ b : Fin 64, (activeClass b.val = 5) ↔ (57 ≤ b.val ∧ b.val ≤ 62) := by decide
  have hc6 : ∀ b : Fin 64, (activeClass b.val = 6) ↔ (b.val = 29 ∨ b.val = 32) := by decide
  have hs1 : (∑ b : Fin 64, if activeClass b.val = 1 then H b else 0) = H 63 := by
    rw [hpt 63]; apply Finset.sum_congr rfl; intro b _; simp [hc1 b]
  have hs6 : (∑ b : Fin 64, if activeClass b.val = 6 then H b else 0) = H 29 + H 32 := by
    rw [hpt 29, hpt 32, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; simp only [hc6 b]
    by_cases h1 : b.val = 29 <;> by_cases h2 : b.val = 32 <;> simp [h1, h2]
  have hs2 : (∑ b : Fin 64, if activeClass b.val = 2 then H b else 0) = H 53 + H 56 := by
    rw [hpt 53, hpt 56, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; simp only [hc2 b]
    by_cases h1 : b.val = 53 <;> by_cases h2 : b.val = 56 <;> simp [h1, h2]
  have hs3 : (∑ b : Fin 64, if activeClass b.val = 3 then H b else 0) =
      H 0 + H 1 + H 25 + H 27 + H 30 := by
    rw [hpt 0, hpt 1, hpt 25, hpt 27, hpt 30]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; simp only [hc3 b]
    by_cases h0 : b.val = 0 <;> by_cases h1 : b.val = 1 <;> by_cases h25 : b.val = 25 <;>
      by_cases h27 : b.val = 27 <;> by_cases h30 : b.val = 30 <;>
      simp [h0, h1, h25, h27, h30]
  have hs4 : (∑ b : Fin 64, if activeClass b.val = 4 then H b else 0) =
      (grp4List.map (Payment.blockSelector x)).sum := by
    have hnd : grp4List.Nodup := by decide
    have hlt : ∀ n ∈ grp4List, n < 64 := by decide
    have hfin : (∑ b : Fin 64, if activeClass b.val = 4 then H b else 0) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin 64 => b.val ∈ grp4List), Payment.blockSelector x b.val := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      simp only [hc4 b, H]
    rw [hfin, ← List.sum_toFinset _ hnd]
    refine Finset.sum_bij (fun (b : Fin 64) _ => b.val) ?_ ?_ ?_ ?_
    · intro b hb; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hb).2
    · intro a _ b _ h; exact Fin.ext h
    · intro n hn
      have hmem := List.mem_toFinset.mp hn
      exact ⟨⟨n, hlt n hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
    · intro b _; rfl
  have hs5 : (∑ b : Fin 64, if activeClass b.val = 5 then H b else 0) =
      H 57 + H 58 + H 59 + H 60 + H 61 + H 62 := by
    conv_rhs => rw [hpt 57, hpt 58, hpt 59, hpt 60, hpt 61, hpt 62]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; simp only [hc5 b]
    by_cases h57 : b.val = 57 <;> by_cases h58 : b.val = 58 <;> by_cases h59 : b.val = 59 <;>
      by_cases h60 : b.val = 60 <;> by_cases h61 : b.val = 61 <;> by_cases h62 : b.val = 62 <;>
      simp [h57, h58, h59, h60, h61, h62] <;> omega
  rw [hs1, hs6, hs2, hs3, hs4, hs5]
  rfl

theorem selectors_active_refines {sel : Selectors24} {x : Fin 10 → F} (hsel : SelectorsOK sel x) :
    ∃ q, Selectors24.active sel = Result.ok q ∧ CanonF q ∧ absF q = Payment.Pin3.activeAt x := by
  have rh (k : Usize) (hk : k.val < 64) :
      ∃ q, Array.index_usize sel.high k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.blockSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.1 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.high k hq, cq, vq⟩
  have rl (k : Usize) (hk : k.val < 16) :
      ∃ q, Array.index_usize sel.low k = Result.ok q ∧ CanonF q ∧
        absF q = Payment.localSelector x k.val := by
    obtain ⟨q, hq, cq, vq⟩ := hsel.2 ⟨k.val, hk⟩
    exact ⟨q, array_index_of_getElem? sel.low k hq, cq, vq⟩
  obtain ⟨dot0, edot0, hdot0⟩ := dense_init
  obtain ⟨h63, eh63, ch63, vh63⟩ := rh 63#usize (by decide)
  obtain ⟨l0, el0, cl0, vl0⟩ := rl 0#usize (by decide)
  obtain ⟨l2, el2, cl2, vl2⟩ := rl 2#usize (by decide)
  obtain ⟨l4, el4, cl4, vl4⟩ := rl 4#usize (by decide)
  obtain ⟨l6, el6, cl6, vl6⟩ := rl 6#usize (by decide)
  obtain ⟨l7, el7, cl7, vl7⟩ := rl 7#usize (by decide)
  obtain ⟨l9, el9, cl9, vl9⟩ := rl 9#usize (by decide)
  obtain ⟨l10, el10, cl10, vl10⟩ := rl 10#usize (by decide)
  obtain ⟨l11, el11, cl11, vl11⟩ := rl 11#usize (by decide)
  obtain ⟨s1, es1, cs1, vs1⟩ := f_add l0 l2 cl0 cl2
  obtain ⟨s2, es2, cs2, vs2⟩ := f_add s1 l4 cs1 cl4
  obtain ⟨s3, es3, cs3, vs3⟩ := f_add s2 l6 cs2 cl6
  obtain ⟨s4, es4, cs4, vs4⟩ := f_add s3 l7 cs3 cl7
  obtain ⟨s5, es5, cs5, vs5⟩ := f_add s4 l9 cs4 cl9
  obtain ⟨dot1, edot1, hdot1⟩ := dense_step hdot0 (by decide) ch63 cs5
  obtain ⟨h29, eh29, ch29, vh29⟩ := rh 29#usize (by decide)
  obtain ⟨h32, eh32, ch32, vh32⟩ := rh 32#usize (by decide)
  obtain ⟨b29, eb29, cb29, vb29⟩ := f_add h29 h32 ch29 ch32
  obtain ⟨ls29, els29, cls29, vls29⟩ := f_add l0 l11 cl0 cl11
  obtain ⟨dot2, edot2, hdot2⟩ := dense_step hdot1 (by decide) cb29 cls29
  obtain ⟨h53, eh53, ch53, vh53⟩ := rh 53#usize (by decide)
  obtain ⟨h56, eh56, ch56, vh56⟩ := rh 56#usize (by decide)
  obtain ⟨b53, eb53, cb53, vb53⟩ := f_add h53 h56 ch53 ch56
  obtain ⟨l12, el12, cl12, vl12⟩ := rl 12#usize (by decide)
  obtain ⟨ls53, els53, cls53, vls53⟩ := f_add l0 l12 cl0 cl12
  obtain ⟨dot3, edot3, hdot3⟩ := dense_step hdot2 (by decide) cb53 cls53
  obtain ⟨h0, eh0, ch0, vh0⟩ := rh 0#usize (by decide)
  obtain ⟨h1, eh1, ch1, vh1⟩ := rh 1#usize (by decide)
  obtain ⟨b0a, eb0a, cb0a, vb0a⟩ := f_add h0 h1 ch0 ch1
  obtain ⟨h25, eh25, ch25, vh25⟩ := rh 25#usize (by decide)
  obtain ⟨b0b, eb0b, cb0b, vb0b⟩ := f_add b0a h25 cb0a ch25
  obtain ⟨h27, eh27, ch27, vh27⟩ := rh 27#usize (by decide)
  obtain ⟨b0c, eb0c, cb0c, vb0c⟩ := f_add b0b h27 cb0b ch27
  obtain ⟨h30, eh30, ch30, vh30⟩ := rh 30#usize (by decide)
  obtain ⟨b0, eb0, cb0, vb0⟩ := f_add b0c h30 cb0c ch30
  obtain ⟨ls0, els0, cls0, vls0⟩ := f_add l11 l12 cl11 cl12
  obtain ⟨dot4, edot4, hdot4⟩ := dense_step hdot3 (by decide) cb0 cls0
  -- Group 4: 47 blocks summed in exact order of `Selectors24.active`.
  obtain ⟨h2, eh2, ch2, vh2⟩ := rh 2#usize (by decide)
  obtain ⟨h4, eh4, ch4, vh4⟩ := rh 4#usize (by decide)
  obtain ⟨g1, eg1, cg1, vg1⟩ := f_add h2 h4 ch2 ch4
  obtain ⟨h5, eh5, ch5, vh5⟩ := rh 5#usize (by decide)
  obtain ⟨g2, eg2, cg2, vg2⟩ := f_add g1 h5 cg1 ch5
  obtain ⟨h6, eh6, ch6, vh6⟩ := rh 6#usize (by decide)
  obtain ⟨g3, eg3, cg3, vg3⟩ := f_add g2 h6 cg2 ch6
  obtain ⟨h7, eh7, ch7, vh7⟩ := rh 7#usize (by decide)
  obtain ⟨g4, eg4, cg4, vg4⟩ := f_add g3 h7 cg3 ch7
  obtain ⟨h8, eh8, ch8, vh8⟩ := rh 8#usize (by decide)
  obtain ⟨g5, eg5, cg5, vg5⟩ := f_add g4 h8 cg4 ch8
  obtain ⟨h9, eh9, ch9, vh9⟩ := rh 9#usize (by decide)
  obtain ⟨g6, eg6, cg6, vg6⟩ := f_add g5 h9 cg5 ch9
  obtain ⟨h10, eh10, ch10, vh10⟩ := rh 10#usize (by decide)
  obtain ⟨g7, eg7, cg7, vg7⟩ := f_add g6 h10 cg6 ch10
  obtain ⟨h11, eh11, ch11, vh11⟩ := rh 11#usize (by decide)
  obtain ⟨g8, eg8, cg8, vg8⟩ := f_add g7 h11 cg7 ch11
  obtain ⟨h12, eh12, ch12, vh12⟩ := rh 12#usize (by decide)
  obtain ⟨g9, eg9, cg9, vg9⟩ := f_add g8 h12 cg8 ch12
  obtain ⟨h13, eh13, ch13, vh13⟩ := rh 13#usize (by decide)
  obtain ⟨g10, eg10, cg10, vg10⟩ := f_add g9 h13 cg9 ch13
  obtain ⟨h14, eh14, ch14, vh14⟩ := rh 14#usize (by decide)
  obtain ⟨g11, eg11, cg11, vg11⟩ := f_add g10 h14 cg10 ch14
  obtain ⟨h15, eh15, ch15, vh15⟩ := rh 15#usize (by decide)
  obtain ⟨g12, eg12, cg12, vg12⟩ := f_add g11 h15 cg11 ch15
  obtain ⟨h16, eh16, ch16, vh16⟩ := rh 16#usize (by decide)
  obtain ⟨g13, eg13, cg13, vg13⟩ := f_add g12 h16 cg12 ch16
  obtain ⟨h17, eh17, ch17, vh17⟩ := rh 17#usize (by decide)
  obtain ⟨g14, eg14, cg14, vg14⟩ := f_add g13 h17 cg13 ch17
  obtain ⟨h18, eh18, ch18, vh18⟩ := rh 18#usize (by decide)
  obtain ⟨g15, eg15, cg15, vg15⟩ := f_add g14 h18 cg14 ch18
  obtain ⟨h19, eh19, ch19, vh19⟩ := rh 19#usize (by decide)
  obtain ⟨g16, eg16, cg16, vg16⟩ := f_add g15 h19 cg15 ch19
  obtain ⟨h20, eh20, ch20, vh20⟩ := rh 20#usize (by decide)
  obtain ⟨g17, eg17, cg17, vg17⟩ := f_add g16 h20 cg16 ch20
  obtain ⟨h21, eh21, ch21, vh21⟩ := rh 21#usize (by decide)
  obtain ⟨g18, eg18, cg18, vg18⟩ := f_add g17 h21 cg17 ch21
  obtain ⟨h22, eh22, ch22, vh22⟩ := rh 22#usize (by decide)
  obtain ⟨g19, eg19, cg19, vg19⟩ := f_add g18 h22 cg18 ch22
  obtain ⟨h23, eh23, ch23, vh23⟩ := rh 23#usize (by decide)
  obtain ⟨g20, eg20, cg20, vg20⟩ := f_add g19 h23 cg19 ch23
  obtain ⟨h24, eh24, ch24, vh24⟩ := rh 24#usize (by decide)
  obtain ⟨g21, eg21, cg21, vg21⟩ := f_add g20 h24 cg20 ch24
  obtain ⟨h26, eh26, ch26, vh26⟩ := rh 26#usize (by decide)
  obtain ⟨g22, eg22, cg22, vg22⟩ := f_add g21 h26 cg21 ch26
  obtain ⟨h28, eh28, ch28, vh28⟩ := rh 28#usize (by decide)
  obtain ⟨g23, eg23, cg23, vg23⟩ := f_add g22 h28 cg22 ch28
  obtain ⟨h31, eh31, ch31, vh31⟩ := rh 31#usize (by decide)
  obtain ⟨g24, eg24, cg24, vg24⟩ := f_add g23 h31 cg23 ch31
  obtain ⟨h33, eh33, ch33, vh33⟩ := rh 33#usize (by decide)
  obtain ⟨g25, eg25, cg25, vg25⟩ := f_add g24 h33 cg24 ch33
  obtain ⟨h34, eh34, ch34, vh34⟩ := rh 34#usize (by decide)
  obtain ⟨g26, eg26, cg26, vg26⟩ := f_add g25 h34 cg25 ch34
  obtain ⟨h35, eh35, ch35, vh35⟩ := rh 35#usize (by decide)
  obtain ⟨g27, eg27, cg27, vg27⟩ := f_add g26 h35 cg26 ch35
  obtain ⟨h36, eh36, ch36, vh36⟩ := rh 36#usize (by decide)
  obtain ⟨g28, eg28, cg28, vg28⟩ := f_add g27 h36 cg27 ch36
  obtain ⟨h37, eh37, ch37, vh37⟩ := rh 37#usize (by decide)
  obtain ⟨g29, eg29, cg29, vg29⟩ := f_add g28 h37 cg28 ch37
  obtain ⟨h38, eh38, ch38, vh38⟩ := rh 38#usize (by decide)
  obtain ⟨g30, eg30, cg30, vg30⟩ := f_add g29 h38 cg29 ch38
  obtain ⟨h39, eh39, ch39, vh39⟩ := rh 39#usize (by decide)
  obtain ⟨g31, eg31, cg31, vg31⟩ := f_add g30 h39 cg30 ch39
  obtain ⟨h40, eh40, ch40, vh40⟩ := rh 40#usize (by decide)
  obtain ⟨g32, eg32, cg32, vg32⟩ := f_add g31 h40 cg31 ch40
  obtain ⟨h41, eh41, ch41, vh41⟩ := rh 41#usize (by decide)
  obtain ⟨g33, eg33, cg33, vg33⟩ := f_add g32 h41 cg32 ch41
  obtain ⟨h42, eh42, ch42, vh42⟩ := rh 42#usize (by decide)
  obtain ⟨g34, eg34, cg34, vg34⟩ := f_add g33 h42 cg33 ch42
  obtain ⟨h43, eh43, ch43, vh43⟩ := rh 43#usize (by decide)
  obtain ⟨g35, eg35, cg35, vg35⟩ := f_add g34 h43 cg34 ch43
  obtain ⟨h44, eh44, ch44, vh44⟩ := rh 44#usize (by decide)
  obtain ⟨g36, eg36, cg36, vg36⟩ := f_add g35 h44 cg35 ch44
  obtain ⟨h45, eh45, ch45, vh45⟩ := rh 45#usize (by decide)
  obtain ⟨g37, eg37, cg37, vg37⟩ := f_add g36 h45 cg36 ch45
  obtain ⟨h46, eh46, ch46, vh46⟩ := rh 46#usize (by decide)
  obtain ⟨g38, eg38, cg38, vg38⟩ := f_add g37 h46 cg37 ch46
  obtain ⟨h47, eh47, ch47, vh47⟩ := rh 47#usize (by decide)
  obtain ⟨g39, eg39, cg39, vg39⟩ := f_add g38 h47 cg38 ch47
  obtain ⟨h48, eh48, ch48, vh48⟩ := rh 48#usize (by decide)
  obtain ⟨g40, eg40, cg40, vg40⟩ := f_add g39 h48 cg39 ch48
  obtain ⟨h49, eh49, ch49, vh49⟩ := rh 49#usize (by decide)
  obtain ⟨g41, eg41, cg41, vg41⟩ := f_add g40 h49 cg40 ch49
  obtain ⟨h50, eh50, ch50, vh50⟩ := rh 50#usize (by decide)
  obtain ⟨g42, eg42, cg42, vg42⟩ := f_add g41 h50 cg41 ch50
  obtain ⟨h51, eh51, ch51, vh51⟩ := rh 51#usize (by decide)
  obtain ⟨g43, eg43, cg43, vg43⟩ := f_add g42 h51 cg42 ch51
  obtain ⟨h52, eh52, ch52, vh52⟩ := rh 52#usize (by decide)
  obtain ⟨g44, eg44, cg44, vg44⟩ := f_add g43 h52 cg43 ch52
  obtain ⟨h54, eh54, ch54, vh54⟩ := rh 54#usize (by decide)
  obtain ⟨g45, eg45, cg45, vg45⟩ := f_add g44 h54 cg44 ch54
  obtain ⟨h55, eh55, ch55, vh55⟩ := rh 55#usize (by decide)
  obtain ⟨g46, eg46, cg46, vg46⟩ := f_add g45 h55 cg45 ch55
  obtain ⟨lm, elm, clm, vlm⟩ := f_add ls29 l12 cls29 cl12
  obtain ⟨dot5, edot5, hdot5⟩ := dense_step hdot4 (by decide) cg46 clm
  obtain ⟨h57, eh57, ch57, vh57⟩ := rh 57#usize (by decide)
  obtain ⟨h58, eh58, ch58, vh58⟩ := rh 58#usize (by decide)
  obtain ⟨p1, ep1, cp1, vp1⟩ := f_add h57 h58 ch57 ch58
  obtain ⟨h59, eh59, ch59, vh59⟩ := rh 59#usize (by decide)
  obtain ⟨p2, ep2, cp2, vp2⟩ := f_add p1 h59 cp1 ch59
  obtain ⟨h60, eh60, ch60, vh60⟩ := rh 60#usize (by decide)
  obtain ⟨p3, ep3, cp3, vp3⟩ := f_add p2 h60 cp2 ch60
  obtain ⟨h61, eh61, ch61, vh61⟩ := rh 61#usize (by decide)
  obtain ⟨p4, ep4, cp4, vp4⟩ := f_add p3 h61 cp3 ch61
  obtain ⟨h62, eh62, ch62, vh62⟩ := rh 62#usize (by decide)
  obtain ⟨p5, ep5, cp5, vp5⟩ := f_add p4 h62 cp4 ch62
  obtain ⟨l1, el1, cl1, vl1⟩ := rl 1#usize (by decide)
  obtain ⟨l5, el5, cl5, vl5⟩ := rl 5#usize (by decide)
  obtain ⟨l13, el13, cl13, vl13⟩ := rl 13#usize (by decide)
  obtain ⟨l14, el14, cl14, vl14⟩ := rl 14#usize (by decide)
  obtain ⟨lp1, elp1, clp1, vlp1⟩ := f_add l1 l2 cl1 cl2
  obtain ⟨lp2, elp2, clp2, vlp2⟩ := f_add lp1 l5 clp1 cl5
  obtain ⟨lp3, elp3, clp3, vlp3⟩ := f_add lp2 l6 clp2 cl6
  obtain ⟨lp4, elp4, clp4, vlp4⟩ := f_add lp3 l9 clp3 cl9
  obtain ⟨lp5, elp5, clp5, vlp5⟩ := f_add lp4 l10 clp4 cl10
  obtain ⟨lp6, elp6, clp6, vlp6⟩ := f_add lp5 l13 clp5 cl13
  obtain ⟨lp7, elp7, clp7, vlp7⟩ := f_add lp6 l14 clp6 cl14
  obtain ⟨dot6, edot6, hdot6⟩ := dense_step hdot5 (by decide) cp5 clp7
  obtain ⟨out, eout, cout, vout⟩ := dense_done hdot6
  refine ⟨out, ?_, cout, ?_⟩
  · simp only [Selectors24.active, edot0, eh63, el0, el2, es1, el4, es2, el6, es3, el7, es4,
      el9, es5, edot1, eh29, eh32, eb29, el11, els29, edot2, eh53, eh56, eb53, el12, els53, edot3,
      eh0, eh1, eb0a, eh25, eb0b, eh27, eb0c, eh30, eb0, els0, edot4,
      eh2, eh4, eg1, eh5, eg2, eh6, eg3, eh7, eg4, eh8, eg5, eh9, eg6, eh10, eg7, eh11, eg8,
      eh12, eg9, eh13, eg10, eh14, eg11, eh15, eg12, eh16, eg13, eh17, eg14, eh18, eg15, eh19, eg16,
      eh20, eg17, eh21, eg18, eh22, eg19, eh23, eg20, eh24, eg21, eh26, eg22, eh28, eg23, eh31, eg24,
      eh33, eg25, eh34, eg26, eh35, eg27, eh36, eg28, eh37, eg29, eh38, eg30, eh39, eg31, eh40, eg32,
      eh41, eg33, eh42, eg34, eh43, eg35, eh44, eg36, eh45, eg37, eh46, eg38, eh47, eg39, eh48, eg40,
      eh49, eg41, eh50, eg42, eh51, eg43, eh52, eg44, eh54, eg45, eh55, eg46,
      elm, edot5, eh57, eh58, ep1, eh59, ep2, eh60, ep3, eh61, ep4, eh62, ep5,
      el1, elp1, el5, elp2, elp3, elp4, el10, elp5, el13, elp6, el14, elp7, edot6, eout, bind_ok]
  · rw [vout, activeAt_eq_five_terms, vh63, vs5, vs4, vs3, vs2, vs1, vl0, vl2, vl4, vl6,
      vl7, vl9, vb29, vh29, vh32, vls29, vb53, vh53, vh56, vls53, vl0, vl12, vb0, vb0c, vb0b, vb0a, vh0, vh1,
      vh25, vh27, vh30, vls0, vl11, vl12,
      vg46, vg45, vg44, vg43, vg42, vg41, vg40, vg39, vg38, vg37, vg36, vg35, vg34, vg33, vg32,
      vg31, vg30, vg29, vg28, vg27, vg26, vg25, vg24, vg23, vg22, vg21, vg20, vg19, vg18, vg17,
      vg16, vg15, vg14, vg13, vg12, vg11, vg10, vg9, vg8, vg7, vg6, vg5, vg4, vg3, vg2, vg1,
      vh2, vh4, vh5, vh6, vh7, vh8, vh9, vh10, vh11, vh12, vh13, vh14, vh15, vh16, vh17, vh18,
      vh19, vh20, vh21, vh22, vh23, vh24, vh26, vh28, vh31, vh33, vh34, vh35, vh36, vh37, vh38,
      vh39, vh40, vh41, vh42, vh43, vh44, vh45, vh46, vh47, vh48, vh49, vh50, vh51, vh52, vh54, vh55,
      vlm, vls29, vl0, vl11, vl12, vp5, vp4, vp3, vp2, vp1, vh57, vh58, vh59, vh60, vh61, vh62,
      vlp7, vlp6, vlp5, vlp4, vlp3, vlp2, vlp1, vl1, vl2, vl5, vl6, vl9, vl10, vl13, vl14]
    simp only [grp4List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      UScalar.ofNatCore_val_eq]
    ring

/-! ### 5. `equality_value_24` refinement -/

private theorem equality_value_loop_refines (left right : Array Quintic 10#usize)
    (y x : Fin 10 → F)
    (hl : ∀ i : Fin 10, ∃ q, left.val[i.val]? = some q ∧ CanonF q ∧ absF q = y i)
    (hr : ∀ i : Fin 10, ∃ q, right.val[i.val]? = some q ∧ CanonF q ∧ absF q = x i)
    (acc : Quintic) (cacc : CanonF acc) (i : Usize) (hi : i.val ≤ 10) :
    ∃ out, equality_value_24_loop left right acc i = Result.ok out ∧ CanonF out ∧
      absF out = absF acc * ∏ j : Fin 10,
        if i.val ≤ j.val then ((1 - y j) * (1 - x j) + y j * x j) else 1 := by
  have hS := usize_size_ge
  induction hd : 10 - i.val generalizing acc i with
  | zero =>
    have hi10 : i.val = 10 := by omega
    have hnot : ¬ (i < 10#usize) := by change ¬ (i.val < 10); omega
    refine ⟨acc, ?_, cacc, ?_⟩
    · unfold equality_value_24_loop
      rw [loop]
      simp [equality_value_24_loop.body, hnot]
    · have h1 : ∀ j : Fin 10, ¬ (i.val ≤ j.val) := by intro j; omega
      simp [h1]
  | succ rem ih =>
    have hlt : i.val < 10 := by omega
    have hcond : i < 10#usize := hlt
    obtain ⟨ql, hql, cql, vql⟩ := hl ⟨i.val, hlt⟩
    obtain ⟨qr, hqr, cqr, vqr⟩ := hr ⟨i.val, hlt⟩
    have hrl : Array.index_usize left i = Result.ok ql := array_index_of_getElem? left i hql
    have hrr : Array.index_usize right i = Result.ok qr := array_index_of_getElem? right i hqr
    obtain ⟨pr, epr, cpr, vpr⟩ := f_mul ql qr cql cqr
    obtain ⟨q2, eq2, cq2, vq2⟩ := f_sub Quintic.ONE ql canon_quintic_one cql
    obtain ⟨q3, eq3, cq3, vq3⟩ := f_sub q2 qr cq2 cqr
    obtain ⟨q4, eq4, cq4, vq4⟩ := f_add pr pr cpr cpr
    obtain ⟨term, eterm, cterm, vterm⟩ := f_add q3 q4 cq3 cq4
    obtain ⟨acc1, eacc1, cacc1, vacc1⟩ := f_mul acc term cacc cterm
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [usize_add_val_lt (by simp only [UScalar.ofNatCore_val_eq]; omega)]; rfl
    obtain ⟨out, eout, cout, vout⟩ := ih acc1 cacc1 (Usize.wrapping_add i 1#usize) (by omega) (by omega)
    refine ⟨out, ?_, cout, ?_⟩
    · have hbody : equality_value_24_loop.body left right acc i =
          Result.ok (ControlFlow.cont (acc1, Usize.wrapping_add i 1#usize)) := by
        simp only [equality_value_24_loop.body, hcond, ↓reduceIte, hrl, hrr, epr, eq2, eq3, eq4,
          eterm, eacc1, bind_ok, bind_lift]
      unfold equality_value_24_loop
      rw [loop]
      simp only [hbody, bind_ok]
      exact eout
    · rw [vout, vacc1, vterm, vq3, vq2, vq4, vpr, absF_one, vql, vqr, hi1]
      have hsplit : (∏ j : Fin 10, if i.val ≤ j.val then ((1 - y j) * (1 - x j) + y j * x j) else 1) =
          ((1 - y ⟨i.val, hlt⟩) * (1 - x ⟨i.val, hlt⟩) + y ⟨i.val, hlt⟩ * x ⟨i.val, hlt⟩) *
          (∏ j : Fin 10, if i.val + 1 ≤ j.val then ((1 - y j) * (1 - x j) + y j * x j) else 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨i.val, hlt⟩ : Fin 10))]
        simp only [le_refl, ↓reduceIte]
        congr 1
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨i.val, hlt⟩ : Fin 10))]
        simp only [show ¬ (i.val + 1 ≤ i.val) by omega, ↓reduceIte, mul_one]
        apply Finset.prod_congr rfl
        intro j hj
        have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hle : i.val ≤ j.val
        · rw [if_pos hle, if_pos (by omega)]
        · rw [if_neg hle, if_neg (by omega)]
      rw [hsplit]; ring

theorem equality_value_24_refines (left right : Array Quintic 10#usize)
    (y x : Fin 10 → F)
    (hl : ∀ i : Fin 10, ∃ q, left.val[i.val]? = some q ∧ CanonF q ∧ absF q = y i)
    (hr : ∀ i : Fin 10, ∃ q, right.val[i.val]? = some q ∧ CanonF q ∧ absF q = x i) :
    ∃ out, equality_value_24 left right = Result.ok out ∧ CanonF out ∧
      absF out = ∏ i : Fin 10, ((1 - y i) * (1 - x i) + y i * x i) := by
  obtain ⟨out, eout, cout, vout⟩ :=
    equality_value_loop_refines left right y x hl hr Quintic.ONE canon_quintic_one 0#usize (by decide)
  refine ⟨out, eout, cout, ?_⟩
  rw [vout, absF_one, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  simp

/-! ### 6. Public statement match boundary for `terminal_f5w24` -/

def DigestM31Match (a : Array aspis_core.field.M31 10#usize) (d : Payment.Digest) : Prop :=
  ∀ k : Fin 10, ∃ m, a.val[k.val]? = some m ∧ CanonM31 m ∧ absM31 m = d k

structure StatementMatch (pub : PairForestTerminalStatement24) (s : Payment.Statement) : Prop where
  payment_variant :
    match pub.payment with
    | .PrivateTransfer p =>
        s.transfer = true ∧
        CanonM31 p.asset_id ∧ absM31 p.asset_id = s.asset ∧
        CanonM31 p.fee_amount ∧ absM31 p.fee_amount = s.fee ∧
        DigestM31Match p.anchor_root s.anchor ∧
        DigestM31Match p.nullifier s.nullifier ∧
        DigestM31Match p.recipient_commitment s.recipient ∧
        DigestM31Match p.change_commitment s.change
    | .Withdrawal w =>
        s.transfer = false ∧
        CanonM31 w.asset_id ∧ absM31 w.asset_id = s.asset ∧
        CanonM31 w.fee_amount ∧ absM31 w.fee_amount = s.fee ∧
        CanonM31 w.amount ∧ absM31 w.amount = s.amount ∧
        DigestM31Match w.anchor_root s.anchor ∧
        DigestM31Match w.nullifier s.nullifier ∧
        DigestM31Match w.change_commitment s.change
  append_index : pub.transition.live_snapshot.next_pair_index.val = s.appendIndex
  next_root : DigestM31Match pub.transition.candidate_afterstate.next_root s.nextRoot
  frontier : ∀ j : Fin 20, ∃ a, pub.transition.live_snapshot.frontier.val[j.val]? = some a ∧
    DigestM31Match a (s.frontier j.val)
  after : ∀ j : Fin 20, ∃ a, pub.transition.candidate_afterstate.next_frontier.val[j.val]? = some a ∧
    DigestM31Match a (s.after j.val)

#print axioms lift_m31_refines
#print axioms pack_base4_refines
#print axioms scalar_dot_init
#print axioms scalar_dot_push
#print axioms scalar_dot_finish
#print axioms expand_refines
#print axioms boxed_at_point_refines
#print axioms selectors_row_refines
#print axioms poseidon_block_refines
#print axioms selectors_active_refines
#print axioms equality_value_24_refines
end
end V2.Refine.OnlineProof
