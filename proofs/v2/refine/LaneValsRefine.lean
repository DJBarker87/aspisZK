import ProjectedRefine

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

theorem c1_leaf_bytes_ok : C1_LEAF_BYTES = Result.ok 512#usize := by
  simp only [C1_LEAF_BYTES, C1_POINT_BYTES, BASE_COLS, F_BYTES,
    usize_mul_result 27#usize 4#usize 108#usize (by decide),
    usize_add_result 108#usize 20#usize 128#usize (by decide),
    usize_mul_result 4#usize 128#usize 512#usize (by decide), bind_ok]

theorem c2_leaf_bytes_ok : C2_LEAF_BYTES = Result.ok 160#usize := by
  simp only [C2_LEAF_BYTES, C2_POINT_BYTES, F_BYTES,
    usize_mul_result 2#usize 20#usize 40#usize (by decide),
    usize_mul_result 4#usize 40#usize 160#usize (by decide), bind_ok]

theorem folded_leaf_bytes_ok : FOLDED_LEAF_BYTES = Result.ok 160#usize := by
  simp only [FOLDED_LEAF_BYTES, G_BYTES,
    usize_mul_result 4#usize 40#usize 160#usize (by decide)]

theorem opening_bytes_ok : OPENING_BYTES = Result.ok 928#usize := by
  simp only [OPENING_BYTES, c1_leaf_bytes_ok, c2_leaf_bytes_ok, folded_leaf_bytes_ok,
    usize_add_result 512#usize 160#usize 672#usize (by decide),
    usize_add_result 672#usize 32#usize 704#usize (by decide),
    usize_add_result 704#usize 32#usize 736#usize (by decide),
    usize_add_result 736#usize 160#usize 896#usize (by decide),
    usize_add_result 896#usize 32#usize 928#usize (by decide), bind_ok]

theorem openings_bytes_ok : OPENINGS_BYTES = Result.ok 19488#usize := by
  simp only [OPENINGS_BYTES, opening_bytes_ok, QUERIES,
    usize_mul_result 21#usize 928#usize 19488#usize (by decide), bind_ok]

theorem folded_off_ok : line_sums_half_g.FOLDED_OFF = Result.ok 736#usize := by
  simp only [line_sums_half_g.FOLDED_OFF, c1_leaf_bytes_ok, c2_leaf_bytes_ok,
    usize_add_result 512#usize 160#usize 672#usize (by decide),
    usize_add_result 672#usize 64#usize 736#usize (by decide), bind_ok]

def hadamardM (k : Fin 4) (v0 v1 v2 v3 : M) : M :=
  match k.val with
  | 0 => v0 + v1 + v2 + v3
  | 1 => v0 - v1 - v2 + v3
  | 2 => v0 + v1 - v2 - v3
  | _ => v0 - v1 + v2 - v3

def hadamardF (k : Fin 4) (v0 v1 v2 v3 : F) : F :=
  match k.val with
  | 0 => v0 + v1 + v2 + v3
  | 1 => v0 - v1 - v2 + v3
  | 2 => v0 + v1 - v2 - v3
  | _ => v0 - v1 + v2 - v3

def hadamardG (k : Fin 4) (v0 v1 v2 v3 : G) : G :=
  match k.val with
  | 0 => v0 + v1 + v2 + v3
  | 1 => v0 - v1 - v2 + v3
  | 2 => v0 + v1 - v2 - v3
  | _ => v0 - v1 + v2 - v3

theorem hadamardM_map_F (k : Fin 4) (v0 v1 v2 v3 : M) :
    algebraMap M F (hadamardM k v0 v1 v2 v3) =
      hadamardF k (algebraMap M F v0) (algebraMap M F v1) (algebraMap M F v2) (algebraMap M F v3) := by
  fin_cases k <;> simp [hadamardM, hadamardF]

theorem hadamardF_map_G (k : Fin 4) (v0 v1 v2 v3 : F) :
    algebraMap F G (hadamardF k v0 v1 v2 v3) =
      hadamardG k (algebraMap F G v0) (algebraMap F G v1) (algebraMap F G v2) (algebraMap F G v3) := by
  fin_cases k <;> simp [hadamardF, hadamardG]

theorem slice_index_u8_ok (s : Slice U8) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = Result.ok s.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem hi]

theorem le_u32_of_slice (s : Slice U8) (off : Usize) (hoff : off.val + 4 ≤ s.val.length) :
    let b0 := s.val[off.val]'(by omega)
    let b1 := s.val[off.val + 1]'(by omega)
    let b2 := s.val[off.val + 2]'(by omega)
    let b3 := s.val[off.val + 3]'(by omega)
    (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
      Payload.word (bytes s.val) off.val := by
  intro b0 b1 b2 b3
  rw [codec_u32_from_le_bytes]
  have hget : ∀ (k : ℕ) (hk : k < 4),
      ((bytes s.val)[off.val + k]?.getD 0).toNat = (s.val[off.val + k]'(by omega)).val := by
    intro k hk
    have hlt : off.val + k < s.val.length := by omega
    simp only [bytes, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some]
    exact byte_val _
  have h0 := hget 0 (by omega)
  have h1 := hget 1 (by omega)
  have h2 := hget 2 (by omega)
  have h3 := hget 3 (by omega)
  simp only [Nat.add_zero] at h0
  unfold Payload.word
  rw [h0, h1, h2, h3]
  simp [bytes, byte_val, b0, b1, b2, b3]

theorem cast_u64_u32_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  have h1 : x.val < 2 ^ 64 := by scalar_tac
  exact UScalar.cast_val_mod_pow_of_inBounds_eq .U64 x (by simpa [UScalarTy.numBits] using h1)

theorem cast_u32_u64_val (x : U64) (hx : x.val < 4294967296) : (UScalar.cast .U32 x).val = x.val := by
  change (BitVec.setWidth 32 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt hx

theorem fold_lt_4p (x : U64) (hx : x.val < 4 * p) :
    (fold64 x).val ≤ 2147483650 ∧ ((fold64 x).val : M) = (x.val : M) := by
  rw [fold_val]
  refine ⟨?_, mersenneFold_residue x.val⟩
  unfold mersenneFold
  change x.val < 4 * 2147483647 at hx
  omega

theorem u64_wrap_add_val (x y : U64) (h : x.val + y.val < 18446744073709551616) :
    (U64.wrapping_add x y).val = x.val + y.val :=
  u64_add_no_wrap x y h

theorem u64_wrap_sub_val (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val - y.val :=
  u64_sub_no_wrap x y h

theorem u64_wrap_mul_val (x y : U64) (h : x.val * y.val < 18446744073709551616) :
    (U64.wrapping_mul x y).val = x.val * y.val :=
  u64_mul_no_wrap x y h

theorem usize_wrap_mul_eq (x y : Usize) (h : x.val * y.val < UScalar.size .Usize) :
    (Usize.wrapping_mul x y).val = x.val * y.val := by
  rw [Usize.wrapping_mul_val_eq]
  exact Nat.mod_eq_of_lt h

theorem usize_wrap_add_eq (x y : Usize) (h : x.val + y.val < UScalar.size .Usize) :
    (Usize.wrapping_add x y).val = x.val + y.val := by
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt h

theorem p_u64_val : P_U64.val = p := by
  unfold P_U64; decide

theorem hadamard_step_arith (w0 w1 w2 w3 : U32)
    (h0 : w0.val < p) (h1 : w1.val < p) (h2 : w2.val < p) (h3 : w3.val < p) :
    let v0 := UScalar.cast .U64 w0
    let v1 := UScalar.cast .U64 w1
    let v2 := UScalar.cast .U64 w2
    let v3 := UScalar.cast .U64 w3
    let u := U64.wrapping_add v0 v1
    let w := U64.wrapping_add v2 v3
    let x := U64.wrapping_sub (U64.wrapping_add v0 P_U64) v1
    let y := U64.wrapping_sub (U64.wrapping_add v3 P_U64) v2
    let r0 := UScalar.cast .U32 (fold64 (U64.wrapping_add u w))
    let r1 := UScalar.cast .U32 (fold64 (U64.wrapping_add x y))
    let r2 := UScalar.cast .U32 (fold64 (U64.wrapping_sub (U64.wrapping_add u (U64.wrapping_mul 2#u64 P_U64)) w))
    let r3 := UScalar.cast .U32 (fold64 (U64.wrapping_sub (U64.wrapping_add x (U64.wrapping_mul 2#u64 P_U64)) y))
    r0.val ≤ 2147483650 ∧ (r0.val : M) = hadamardM 0 (w0.val : M) (w1.val : M) (w2.val : M) (w3.val : M) ∧
    r1.val ≤ 2147483650 ∧ (r1.val : M) = hadamardM 1 (w0.val : M) (w1.val : M) (w2.val : M) (w3.val : M) ∧
    r2.val ≤ 2147483650 ∧ (r2.val : M) = hadamardM 2 (w0.val : M) (w1.val : M) (w2.val : M) (w3.val : M) ∧
    r3.val ≤ 2147483650 ∧ (r3.val : M) = hadamardM 3 (w0.val : M) (w1.val : M) (w2.val : M) (w3.val : M) := by
  intro v0 v1 v2 v3 u w x y r0 r1 r2 r3
  have hv0 : v0.val = w0.val := cast_u64_u32_val w0
  have hv1 : v1.val = w1.val := cast_u64_u32_val w1
  have hv2 : v2.val = w2.val := cast_u64_u32_val w2
  have hv3 : v3.val = w3.val := cast_u64_u32_val w3
  have hp : p = 2147483647 := rfl
  have hu : u.val = w0.val + w1.val := by
    rw [u64_wrap_add_val _ _ (by omega), hv0, hv1]
  have hw : w.val = w2.val + w3.val := by
    rw [u64_wrap_add_val _ _ (by omega), hv2, hv3]
  have hvp0 : (U64.wrapping_add v0 P_U64).val = w0.val + p := by
    rw [u64_wrap_add_val _ _ (by rw [hv0, p_u64_val]; omega), hv0, p_u64_val]
  have hx : x.val = w0.val + p - w1.val := by
    rw [u64_wrap_sub_val _ _ (by omega), hvp0, hv1]
  have hvp3 : (U64.wrapping_add v3 P_U64).val = w3.val + p := by
    rw [u64_wrap_add_val _ _ (by rw [hv3, p_u64_val]; omega), hv3, p_u64_val]
  have hy : y.val = w3.val + p - w2.val := by
    rw [u64_wrap_sub_val _ _ (by omega), hvp3, hv2]
  have h2p : (U64.wrapping_mul 2#u64 P_U64).val = 2 * p := by
    rw [u64_wrap_mul_val _ _ (by rw [p_u64_val]; decide), p_u64_val]; rfl
  have ha0 : (U64.wrapping_add u w).val = u.val + w.val := u64_wrap_add_val _ _ (by omega)
  have ha1 : (U64.wrapping_add x y).val = x.val + y.val := u64_wrap_add_val _ _ (by omega)
  have hu2p : (U64.wrapping_add u (U64.wrapping_mul 2#u64 P_U64)).val = u.val + 2 * p := by
    rw [u64_wrap_add_val _ _ (by omega), h2p]
  have ha2 : (U64.wrapping_sub (U64.wrapping_add u (U64.wrapping_mul 2#u64 P_U64)) w).val =
      u.val + 2 * p - w.val := by
    rw [u64_wrap_sub_val _ _ (by omega), hu2p]
  have hx2p : (U64.wrapping_add x (U64.wrapping_mul 2#u64 P_U64)).val = x.val + 2 * p := by
    rw [u64_wrap_add_val _ _ (by omega), h2p]
  have ha3 : (U64.wrapping_sub (U64.wrapping_add x (U64.wrapping_mul 2#u64 P_U64)) y).val =
      x.val + 2 * p - y.val := by
    rw [u64_wrap_sub_val _ _ (by omega), hx2p]
  obtain ⟨b0, e0⟩ := fold_lt_4p _ (by rw [ha0]; omega)
  obtain ⟨b1, e1⟩ := fold_lt_4p _ (by rw [ha1]; omega)
  obtain ⟨b2, e2⟩ := fold_lt_4p _ (by rw [ha2]; omega)
  obtain ⟨b3, e3⟩ := fold_lt_4p _ (by rw [ha3]; omega)
  have hr0 : r0.val = (fold64 (U64.wrapping_add u w)).val := cast_u32_u64_val _ (by omega)
  have hr1 : r1.val = (fold64 (U64.wrapping_add x y)).val := cast_u32_u64_val _ (by omega)
  have hr2 : r2.val = (fold64 _).val := cast_u32_u64_val _ (by omega)
  have hr3 : r3.val = (fold64 _).val := cast_u32_u64_val _ (by omega)
  have hpM : (p : M) = 0 := ZMod.natCast_self p
  refine ⟨by omega, ?_, by omega, ?_, by omega, ?_, by omega, ?_⟩
  · rw [hr0, e0, ha0, hu, hw]; change _ = (w0.val : M) + (w1.val : M) + (w2.val : M) + (w3.val : M); push_cast; ring
  · rw [hr1, e1, ha1]
    have hsub1 : ((x.val : ℕ) : M) = (w0.val : M) - (w1.val : M) := by
      rw [hx, Nat.cast_sub (by omega), Nat.cast_add, hpM, add_zero]
    have hsub2 : ((y.val : ℕ) : M) = (w3.val : M) - (w2.val : M) := by
      rw [hy, Nat.cast_sub (by omega), Nat.cast_add, hpM, add_zero]
    rw [Nat.cast_add, hsub1, hsub2]; change _ = (w0.val : M) - (w1.val : M) - (w2.val : M) + (w3.val : M); ring
  · rw [hr2, e2, ha2, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, hpM, mul_zero, add_zero, hu, hw]
    change _ = (w0.val : M) + (w1.val : M) - (w2.val : M) - (w3.val : M); push_cast; ring
  · rw [hr3, e3, ha3, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, hpM, mul_zero, add_zero]
    have hsub1 : ((x.val : ℕ) : M) = (w0.val : M) - (w1.val : M) := by
      rw [hx, Nat.cast_sub (by omega), Nat.cast_add, hpM, add_zero]
    have hsub2 : ((y.val : ℕ) : M) = (w3.val : M) - (w2.val : M) := by
      rw [hy, Nat.cast_sub (by omega), Nat.cast_add, hpM, add_zero]
    rw [hsub1, hsub2]; change _ = (w0.val : M) - (w1.val : M) + (w2.val : M) - (w3.val : M); ring

def LaneWordOK (STRIDE : Usize) (openings : Slice U8) (atOff : Usize)
    (m0 m1 m2 m3 : Array U32 21#usize) (n : ℕ) : Prop :=
  ∀ i : Fin 21, i.val < n →
    let base := 928 * i.val + atOff.val
    let v0 : M := Payload.word (bytes openings.val) base
    let v1 : M := Payload.word (bytes openings.val) (base + STRIDE.val)
    let v2 : M := Payload.word (bytes openings.val) (base + 2 * STRIDE.val)
    let v3 : M := Payload.word (bytes openings.val) (base + 3 * STRIDE.val)
    ∃ u0 u1 u2 u3,
      m0.val[i.val]? = some u0 ∧ u0.val ≤ 2147483650 ∧ (u0.val : M) = hadamardM 0 v0 v1 v2 v3 ∧
      m1.val[i.val]? = some u1 ∧ u1.val ≤ 2147483650 ∧ (u1.val : M) = hadamardM 1 v0 v1 v2 v3 ∧
      m2.val[i.val]? = some u2 ∧ u2.val ≤ 2147483650 ∧ (u2.val : M) = hadamardM 2 v0 v1 v2 v3 ∧
      m3.val[i.val]? = some u3 ∧ u3.val ≤ 2147483650 ∧ (u3.val : M) = hadamardM 3 v0 v1 v2 v3

theorem word_of_slice_eq (bs : Bytes) (s : Slice U8) (off len : ℕ) (k : ℕ)
    (hs : bytes s.val = slice bs off len) (hk : k + 4 ≤ len) :
    Payload.word (bytes s.val) k = Payload.word bs (off + k) := by
  have hget : ∀ d < 4, (bytes s.val)[k + d]? = bs[off + k + d]? := by
    intro d hd
    rw [hs, slice, List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_assoc]
  have h0 : (bytes s.val)[k]? = bs[off + k]? := by simpa using hget 0 (by omega)
  simp only [Payload.word, h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]

theorem lane_vals_f_loop0_refines (STRIDE : Usize) (openings : Slice U8) (atOff : Usize)
    (hlen : openings.val.length = 19488)
    (hbound : atOff.val + 3 * STRIDE.val + 4 ≤ 928)
    (hcanon : ∀ i < 21, ∀ l < 4,
      Payload.word (bytes openings.val) (928 * i + atOff.val + l * STRIDE.val) < p) :
    ∀ k (start : Usize) (m0 m1 m2 m3 : Array U32 21#usize),
      start.val + k = 21 →
      LaneWordOK STRIDE openings atOff m0 m1 m2 m3 start.val →
      ∃ m0' m1' m2' m3',
        lane_vals_f_loop0 STRIDE 928#usize { start := start, «end» := 21#usize } openings atOff
          m0 m1 m2 m3 = Result.ok (m0', m1', m2', m3') ∧
        LaneWordOK STRIDE openings atOff m0' m1' m2' m3' 21 := by
  intro k
  induction k with
  | zero =>
    intro start m0 m1 m2 m3 hsk hok
    have hnext := range_next_ge start 21#usize (by change 21 ≤ start.val; omega)
    have hbody : lane_vals_f_loop0.body STRIDE 928#usize openings atOff
        { start := start, «end» := 21#usize } m0 m1 m2 m3 =
        Result.ok (ControlFlow.done (m0, m1, m2, m3)) := by
      simp only [lane_vals_f_loop0.body, hnext, Aeneas.Std.uncurry, bind_ok]
    unfold lane_vals_f_loop0
    rw [loop]
    simp only [hbody, bind_ok]
    exact ⟨m0, m1, m2, m3, rfl, by simpa [show start.val = 21 by omega] using hok⟩
  | succ k ih =>
    intro start m0 m1 m2 m3 hsk hok
    have hlt : start.val < 21 := by omega
    have hnext := range_next_lt start 21#usize (by change start.val < 21; omega)
    have hsz : 19488 < UScalar.size .Usize := by
      simpa [UScalar.ofNatCore_val_eq] using UScalar.hSize 19488#usize
    have hinc : (inc start).val = start.val + 1 := by
      rw [inc, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    let i2 := Usize.wrapping_mul start 928#usize
    let i3 := Usize.wrapping_add start 1#usize
    let i4 := Usize.wrapping_mul i3 928#usize
    have hi2 : i2.val = start.val * 928 := by
      rw [usize_wrap_mul_eq start 928#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have hi3 : i3.val = start.val + 1 := by
      rw [usize_wrap_add_eq start 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have hi4 : i4.val = (start.val + 1) * 928 := by
      rw [usize_wrap_mul_eq i3 928#usize (by simp only [UScalar.ofNatCore_val_eq, hi3]; omega), hi3]
      simp only [UScalar.ofNatCore_val_eq]
    obtain ⟨chunk, echunk, bchunk⟩ := leaf_slice openings i2 i4 (by omega) (by rw [hlen]; omega)
    have hchunk_len : chunk.val.length = 928 := by
      have := congrArg List.length bchunk
      simp only [bytes_length, slice, List.length_take, List.length_drop, hlen] at this
      omega
    let i5 := Usize.wrapping_mul 3#usize STRIDE
    let i6 := Usize.wrapping_add atOff i5
    let i7 := Usize.wrapping_add i6 4#usize
    have hi5 : i5.val = 3 * STRIDE.val := by
      rw [usize_wrap_mul_eq 3#usize STRIDE (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have hi6 : i6.val = atOff.val + 3 * STRIDE.val := by
      rw [usize_wrap_add_eq atOff i5 (by omega), hi5]
    have hi7 : i7.val = atOff.val + 3 * STRIDE.val + 4 := by
      rw [usize_wrap_add_eq i6 4#usize (by simp only [UScalar.ofNatCore_val_eq, hi6]; omega), hi6]
      simp only [UScalar.ofNatCore_val_eq]
    obtain ⟨q, eq, bq⟩ := leaf_slice chunk atOff i7 (by omega) (by rw [hchunk_len]; omega)
    have hq_len : q.val.length = 3 * STRIDE.val + 4 := by
      have := congrArg List.length bq
      simp only [bytes_length, slice, List.length_take, List.length_drop, hchunk_len] at this
      omega
    have bq_full : bytes q.val = slice (bytes openings.val) (928 * start.val + atOff.val) (3 * STRIDE.val + 4) := by
      rw [bq, bchunk]
      simp only [slice, List.drop_take, List.drop_drop, List.take_take]
      rw [show i7.val - atOff.val = 3 * STRIDE.val + 4 by omega,
        show i4.val - i2.val = 928 by omega,
        show i2.val + atOff.val = 928 * start.val + atOff.val by omega,
        Nat.min_eq_left (by omega)]
    have h_s1 : (Usize.wrapping_add STRIDE 1#usize).val = STRIDE.val + 1 := by
      rw [usize_wrap_add_eq STRIDE 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have h_s2 : (Usize.wrapping_add STRIDE 2#usize).val = STRIDE.val + 2 := by
      rw [usize_wrap_add_eq STRIDE 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have h_s3 : (Usize.wrapping_add STRIDE 3#usize).val = STRIDE.val + 3 := by
      rw [usize_wrap_add_eq STRIDE 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    let twoS := Usize.wrapping_mul 2#usize STRIDE
    have h_2s : twoS.val = 2 * STRIDE.val := by
      rw [usize_wrap_mul_eq 2#usize STRIDE (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have h_2s1 : (Usize.wrapping_add twoS 1#usize).val = 2 * STRIDE.val + 1 := by
      rw [usize_wrap_add_eq twoS 1#usize (by simp only [UScalar.ofNatCore_val_eq, h_2s]; omega), h_2s]
      simp only [UScalar.ofNatCore_val_eq]
    have h_2s2 : (Usize.wrapping_add twoS 2#usize).val = 2 * STRIDE.val + 2 := by
      rw [usize_wrap_add_eq twoS 2#usize (by simp only [UScalar.ofNatCore_val_eq, h_2s]; omega), h_2s]
      simp only [UScalar.ofNatCore_val_eq]
    have h_2s3 : (Usize.wrapping_add twoS 3#usize).val = 2 * STRIDE.val + 3 := by
      rw [usize_wrap_add_eq twoS 3#usize (by simp only [UScalar.ofNatCore_val_eq, h_2s]; omega), h_2s]
      simp only [UScalar.ofNatCore_val_eq]
    let threeS := Usize.wrapping_mul 3#usize STRIDE
    have h_3s : threeS.val = 3 * STRIDE.val := hi5
    have h_3s1 : (Usize.wrapping_add threeS 1#usize).val = 3 * STRIDE.val + 1 := by
      rw [usize_wrap_add_eq threeS 1#usize (by simp only [UScalar.ofNatCore_val_eq, h_3s]; omega), h_3s]
      simp only [UScalar.ofNatCore_val_eq]
    have h_3s2 : (Usize.wrapping_add threeS 2#usize).val = 3 * STRIDE.val + 2 := by
      rw [usize_wrap_add_eq threeS 2#usize (by simp only [UScalar.ofNatCore_val_eq, h_3s]; omega), h_3s]
      simp only [UScalar.ofNatCore_val_eq]
    have h_3s3 : (Usize.wrapping_add threeS 3#usize).val = 3 * STRIDE.val + 3 := by
      rw [usize_wrap_add_eq threeS 3#usize (by simp only [UScalar.ofNatCore_val_eq, h_3s]; omega), h_3s]
      simp only [UScalar.ofNatCore_val_eq]
    have hq0 := slice_index_u8_ok q 0#usize (by change 0 < _; omega)
    have hq1 := slice_index_u8_ok q 1#usize (by change 1 < _; omega)
    have hq2 := slice_index_u8_ok q 2#usize (by change 2 < _; omega)
    have hq3 := slice_index_u8_ok q 3#usize (by change 3 < _; omega)
    have hqs0 := slice_index_u8_ok q STRIDE (by omega)
    have hqs1 := slice_index_u8_ok q (Usize.wrapping_add STRIDE 1#usize) (by omega)
    have hqs2 := slice_index_u8_ok q (Usize.wrapping_add STRIDE 2#usize) (by omega)
    have hqs3 := slice_index_u8_ok q (Usize.wrapping_add STRIDE 3#usize) (by omega)
    have hq20 := slice_index_u8_ok q twoS (by omega)
    have hq21 := slice_index_u8_ok q (Usize.wrapping_add twoS 1#usize) (by omega)
    have hq22 := slice_index_u8_ok q (Usize.wrapping_add twoS 2#usize) (by omega)
    have hq23 := slice_index_u8_ok q (Usize.wrapping_add twoS 3#usize) (by omega)
    have hq30 := slice_index_u8_ok q threeS (by omega)
    have hq31 := slice_index_u8_ok q (Usize.wrapping_add threeS 1#usize) (by omega)
    have hq32 := slice_index_u8_ok q (Usize.wrapping_add threeS 2#usize) (by omega)
    have hq33 := slice_index_u8_ok q (Usize.wrapping_add threeS 3#usize) (by omega)
    let w0 := core.num.U32.from_le_bytes (Array.make 4#usize
      [q.val[(0#usize).val]'(by simp only [UScalar.ofNatCore_val_eq]; omega),
       q.val[(1#usize).val]'(by simp only [UScalar.ofNatCore_val_eq]; omega),
       q.val[(2#usize).val]'(by simp only [UScalar.ofNatCore_val_eq]; omega),
       q.val[(3#usize).val]'(by simp only [UScalar.ofNatCore_val_eq]; omega)])
    let w1 := core.num.U32.from_le_bytes (Array.make 4#usize
      [q.val[STRIDE.val]'(by omega), q.val[(Usize.wrapping_add STRIDE 1#usize).val]'(by omega),
       q.val[(Usize.wrapping_add STRIDE 2#usize).val]'(by omega),
       q.val[(Usize.wrapping_add STRIDE 3#usize).val]'(by omega)])
    let w2 := core.num.U32.from_le_bytes (Array.make 4#usize
      [q.val[twoS.val]'(by omega), q.val[(Usize.wrapping_add twoS 1#usize).val]'(by omega),
       q.val[(Usize.wrapping_add twoS 2#usize).val]'(by omega),
       q.val[(Usize.wrapping_add twoS 3#usize).val]'(by omega)])
    let w3 := core.num.U32.from_le_bytes (Array.make 4#usize
      [q.val[threeS.val]'(by omega), q.val[(Usize.wrapping_add threeS 1#usize).val]'(by omega),
       q.val[(Usize.wrapping_add threeS 2#usize).val]'(by omega),
       q.val[(Usize.wrapping_add threeS 3#usize).val]'(by omega)])
    have hw0_val : w0.val = Payload.word (bytes openings.val) (928 * start.val + atOff.val) := by
      have h1 := le_u32_of_slice q 0#usize (by change 0 + 4 ≤ _; omega)
      have h2 := word_of_slice_eq (bytes openings.val) q (928 * start.val + atOff.val) (3 * STRIDE.val + 4) 0 bq_full (by omega)
      simpa [w0] using h1.trans h2
    have hw1_val : w1.val = Payload.word (bytes openings.val) (928 * start.val + atOff.val + STRIDE.val) := by
      have h1 := le_u32_of_slice q STRIDE (by omega)
      have h2 := word_of_slice_eq (bytes openings.val) q (928 * start.val + atOff.val) (3 * STRIDE.val + 4) STRIDE.val bq_full (by omega)
      have h1' : w1.val = Payload.word (bytes q.val) STRIDE.val := by
        simpa [w1, h_s1, h_s2, h_s3] using h1
      exact h1'.trans h2
    have hw2_val : w2.val = Payload.word (bytes openings.val) (928 * start.val + atOff.val + 2 * STRIDE.val) := by
      have h1 := le_u32_of_slice q twoS (by omega)
      have h2 := word_of_slice_eq (bytes openings.val) q (928 * start.val + atOff.val) (3 * STRIDE.val + 4) (2 * STRIDE.val) bq_full (by omega)
      have h1' : w2.val = Payload.word (bytes q.val) (2 * STRIDE.val) := by
        simpa [w2, h_2s, h_2s1, h_2s2, h_2s3] using h1
      exact h1'.trans h2
    have hw3_val : w3.val = Payload.word (bytes openings.val) (928 * start.val + atOff.val + 3 * STRIDE.val) := by
      have h1 := le_u32_of_slice q threeS (by omega)
      have h2 := word_of_slice_eq (bytes openings.val) q (928 * start.val + atOff.val) (3 * STRIDE.val + 4) (3 * STRIDE.val) bq_full (by omega)
      have h1' : w3.val = Payload.word (bytes q.val) (3 * STRIDE.val) := by
        simpa [w3, h_3s, h_3s1, h_3s2, h_3s3] using h1
      exact h1'.trans h2
    have hc0 : w0.val < p := by rw [hw0_val]; simpa using hcanon start.val hlt 0 (by omega)
    have hc1 : w1.val < p := by rw [hw1_val]; simpa using hcanon start.val hlt 1 (by omega)
    have hc2 : w2.val < p := by rw [hw2_val]; simpa using hcanon start.val hlt 2 (by omega)
    have hc3 : w3.val < p := by rw [hw3_val]; simpa using hcanon start.val hlt 3 (by omega)
    have harith := hadamard_step_arith w0 w1 w2 w3 hc0 hc1 hc2 hc3
    let v0 := UScalar.cast .U64 w0
    let v1 := UScalar.cast .U64 w1
    let v2 := UScalar.cast .U64 w2
    let v3 := UScalar.cast .U64 w3
    let u := U64.wrapping_add v0 v1
    let w := U64.wrapping_add v2 v3
    let x := U64.wrapping_sub (U64.wrapping_add v0 P_U64) v1
    let y := U64.wrapping_sub (U64.wrapping_add v3 P_U64) v2
    let r0 := UScalar.cast .U32 (fold64 (U64.wrapping_add u w))
    let r1 := UScalar.cast .U32 (fold64 (U64.wrapping_add x y))
    let r2 := UScalar.cast .U32 (fold64 (U64.wrapping_sub (U64.wrapping_add u (U64.wrapping_mul 2#u64 P_U64)) w))
    let r3 := UScalar.cast .U32 (fold64 (U64.wrapping_sub (U64.wrapping_add x (U64.wrapping_mul 2#u64 P_U64)) y))
    obtain ⟨m0', em0', hm0_eq, hm0_ne⟩ := array_update_ok m0 start r0 hlt
    obtain ⟨m1', em1', hm1_eq, hm1_ne⟩ := array_update_ok m1 start r1 hlt
    obtain ⟨m2', em2', hm2_eq, hm2_ne⟩ := array_update_ok m2 start r2 hlt
    obtain ⟨m3', em3', hm3_eq, hm3_ne⟩ := array_update_ok m3 start r3 hlt
    have hok' : LaneWordOK STRIDE openings atOff m0' m1' m2' m3' (inc start).val := by
      intro j hj
      by_cases hjs : j.val = start.val
      · refine ⟨r0, r1, r2, r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hjs]; exact hm0_eq
        · exact harith.1
        · rw [hjs, ← hw0_val, ← hw1_val, ← hw2_val, ← hw3_val]; exact harith.2.1
        · rw [hjs]; exact hm1_eq
        · exact harith.2.2.1
        · rw [hjs, ← hw0_val, ← hw1_val, ← hw2_val, ← hw3_val]; exact harith.2.2.2.1
        · rw [hjs]; exact hm2_eq
        · exact harith.2.2.2.2.1
        · rw [hjs, ← hw0_val, ← hw1_val, ← hw2_val, ← hw3_val]; exact harith.2.2.2.2.2.1
        · rw [hjs]; exact hm3_eq
        · exact harith.2.2.2.2.2.2.1
        · rw [hjs, ← hw0_val, ← hw1_val, ← hw2_val, ← hw3_val]; exact harith.2.2.2.2.2.2.2
      · obtain ⟨u0, u1, u2, u3, hu0, bu0, eu0, hu1, bu1, eu1, hu2, bu2, eu2, hu3, bu3, eu3⟩ :=
          hok j (by omega)
        exact ⟨u0, u1, u2, u3, by rw [hm0_ne j.val hjs, hu0], bu0, eu0,
          by rw [hm1_ne j.val hjs, hu1], bu1, eu1,
          by rw [hm2_ne j.val hjs, hu2], bu2, eu2,
          by rw [hm3_ne j.val hjs, hu3], bu3, eu3⟩
    obtain ⟨m0f, m1f, m2f, m3f, hrec, hfin⟩ := ih (inc start) m0' m1' m2' m3' (by omega) hok'
    have hbody : lane_vals_f_loop0.body STRIDE 928#usize openings atOff
        { start := start, «end» := 21#usize } m0 m1 m2 m3 =
        Result.ok (ControlFlow.cont ({ start := inc start, «end» := 21#usize }, m0', m1', m2', m3')) := by
      simp only [lane_vals_f_loop0.body, hnext, Aeneas.Std.uncurry, bind_ok, bind_lift,
        echunk, eq, hq0, hq1, hq2, hq3, hqs0, hqs1, hqs2, hqs3, hq20, hq21, hq22, hq23,
        hq30, hq31, hq32, hq33, fold_eq, em0', em1', em2', em3',
        i2, i3, i4, i5, i6, i7, twoS, threeS, w0, w1, w2, w3, v0, v1, v2, v3, u, w, x, y, r0, r1, r2, r3]
    refine ⟨m0f, m1f, m2f, m3f, ?_, hfin⟩
    unfold lane_vals_f_loop0
    rw [loop]
    simp only [hbody, bind_ok]
    exact hrec

theorem group3_fold_step (s : U64) (a0 a1 a2 b0 b1 b2 : U32)
    (hs : s.val ≤ 8589934600)
    (ha0 : CanonM31 a0) (ha1 : CanonM31 a1) (ha2 : CanonM31 a2)
    (hb0 : b0.val ≤ 2147483650) (hb1 : b1.val ≤ 2147483650) (hb2 : b2.val ≤ 2147483650) :
    let t0 := U64.wrapping_add s (U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b0))
    let t1 := U64.wrapping_add t0 (U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b1))
    let t2 := U64.wrapping_add t1 (U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b2))
    (fold64 t2).val ≤ 8589934600 ∧
    ((fold64 t2).val : M) =
      (s.val : M) + absM31 a0 * (b0.val : M) + absM31 a1 * (b1.val : M) + absM31 a2 * (b2.val : M) := by
  intro t0 t1 t2
  have ha0' : a0.val ≤ 2147483646 := by unfold CanonM31 at ha0; change a0.val < 2147483647 at ha0; omega
  have ha1' : a1.val ≤ 2147483646 := by unfold CanonM31 at ha1; change a1.val < 2147483647 at ha1; omega
  have ha2' : a2.val ≤ 2147483646 := by unfold CanonM31 at ha2; change a2.val < 2147483647 at ha2; omega
  have hp0 : a0.val * b0.val ≤ 2147483646 * 2147483650 := Nat.mul_le_mul ha0' hb0
  have hp1 : a1.val * b1.val ≤ 2147483646 * 2147483650 := Nat.mul_le_mul ha1' hb1
  have hp2 : a2.val * b2.val ≤ 2147483646 * 2147483650 := Nat.mul_le_mul ha2' hb2
  have hm0 : (U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 b0)).val = a0.val * b0.val := by
    rw [u64_wrap_mul_val, cast_u64_u32_val, cast_u64_u32_val]
    rw [cast_u64_u32_val, cast_u64_u32_val]; omega
  have hm1 : (U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 b1)).val = a1.val * b1.val := by
    rw [u64_wrap_mul_val, cast_u64_u32_val, cast_u64_u32_val]
    rw [cast_u64_u32_val, cast_u64_u32_val]; omega
  have hm2 : (U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 b2)).val = a2.val * b2.val := by
    rw [u64_wrap_mul_val, cast_u64_u32_val, cast_u64_u32_val]
    rw [cast_u64_u32_val, cast_u64_u32_val]; omega
  have ht0 : t0.val = s.val + a0.val * b0.val := by
    rw [u64_wrap_add_val _ _ (by omega), hm0]
  have ht1 : t1.val = s.val + a0.val * b0.val + a1.val * b1.val := by
    rw [u64_wrap_add_val _ _ (by omega), ht0, hm1]
  have ht2 : t2.val = s.val + a0.val * b0.val + a1.val * b1.val + a2.val * b2.val := by
    rw [u64_wrap_add_val _ _ (by omega), ht1, hm2]
  rw [fold_val]
  refine ⟨?_, ?_⟩
  · unfold mersenneFold; rw [ht2]; omega
  · rw [mersenneFold_residue, ht2]
    simp only [absM31]; push_cast; ring

theorem array_slice_range_ok {α : Type} {N : Usize} (a : Array α N) (lo hi : Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ N.val) :
    ∃ s : Slice α,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice α)) a { start := lo, «end» := hi } =
        Result.ok s ∧
      s.val = (a.val.drop lo.val).take (hi.val - lo.val) := by
  have hlen : a.val.length = N.val := a.property
  simp [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index, Array.to_slice, Slice.length,
    List.slice, hlen, h1, h2]

theorem lane_vals_f_loop1_loop0_refines (ck : Array Quintic 21#usize) (mk : Array U32 21#usize)
    (hck : ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q)
    (hmk : ∀ i < 21, ∃ u, mk.val[i]? = some u ∧ u.val ≤ 2147483650) :
    ∀ rem (grp : Usize) (s0 s1 s2 s3 s4 : U64),
      grp.val + rem = 7 →
      s0.val ≤ 8589934600 → s1.val ≤ 8589934600 → s2.val ≤ 8589934600 →
      s3.val ≤ 8589934600 → s4.val ≤ 8589934600 →
      ∃ r0 r1 r2 r3 r4,
        lane_vals_f_loop1_loop0 { start := grp, «end» := 7#usize } ck mk s0 s1 s2 s3 s4 =
          Result.ok (r0, r1, r2, r3, r4) ∧
        eval5 (r0.val : M) (r1.val : M) (r2.val : M) (r3.val : M) (r4.val : M) =
          eval5 (s0.val : M) (s1.val : M) (s2.val : M) (s3.val : M) (s4.val : M) +
          ∑ j ∈ Finset.range (3 * rem),
            let idx := 3 * grp.val + j
            match ck.val[idx]?, mk.val[idx]? with
            | some q, some u => absF q * algebraMap M F (u.val : M)
            | _, _ => 0 := by
  intro rem
  induction rem with
  | zero =>
    intro grp s0 s1 s2 s3 s4 hgr hs0 hs1 hs2 hs3 hs4
    have hnext := range_next_ge grp 7#usize (by change 7 ≤ grp.val; omega)
    have hbody : lane_vals_f_loop1_loop0.body ck mk { start := grp, «end» := 7#usize }
        s0 s1 s2 s3 s4 = Result.ok (ControlFlow.done (s0, s1, s2, s3, s4)) := by
      simp only [lane_vals_f_loop1_loop0.body, hnext, Aeneas.Std.uncurry, bind_ok]
    unfold lane_vals_f_loop1_loop0
    rw [loop]
    simp only [hbody, bind_ok]
    exact ⟨s0, s1, s2, s3, s4, rfl, by simp⟩
  | succ rem ih =>
    intro grp s0 s1 s2 s3 s4 hgr hs0 hs1 hs2 hs3 hs4
    have hlt : grp.val < 7 := by omega
    have hnext := range_next_lt grp 7#usize (by change grp.val < 7; omega)
    have hsz : 21 < UScalar.size .Usize := by
      simpa [UScalar.ofNatCore_val_eq] using UScalar.hSize 21#usize
    have hinc : (inc grp).val = grp.val + 1 := by
      rw [inc, Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, Nat.mod_eq_of_lt (by omega)]
    let lo := Usize.wrapping_mul grp 3#usize
    let hi := Usize.wrapping_add lo 3#usize
    have hlo : lo.val = grp.val * 3 := by
      rw [usize_wrap_mul_eq grp 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)]
      simp only [UScalar.ofNatCore_val_eq]
    have hhi : hi.val = grp.val * 3 + 3 := by
      rw [usize_wrap_add_eq lo 3#usize (by simp only [UScalar.ofNatCore_val_eq, hlo]; omega), hlo]
      simp only [UScalar.ofNatCore_val_eq]
    obtain ⟨cc, ecc, hcc⟩ := array_slice_range_ok ck lo hi (by omega) (by change hi.val ≤ 21; omega)
    obtain ⟨mm, emm, hmm⟩ := array_slice_range_ok mk lo hi (by omega) (by change hi.val ≤ 21; omega)
    obtain ⟨q0, hq0, cq0⟩ := hck (3 * grp.val) (by omega)
    obtain ⟨q1, hq1, cq1⟩ := hck (3 * grp.val + 1) (by omega)
    obtain ⟨q2, hq2, cq2⟩ := hck (3 * grp.val + 2) (by omega)
    obtain ⟨u0, hu0, bu0⟩ := hmk (3 * grp.val) (by omega)
    obtain ⟨u1, hu1, bu1⟩ := hmk (3 * grp.val + 1) (by omega)
    obtain ⟨u2, hu2, bu2⟩ := hmk (3 * grp.val + 2) (by omega)
    have hcc_get : ∀ d < 3, cc.val[d]? = ck.val[3 * grp.val + d]? := by
      intro d hd
      rw [hcc, List.getElem?_take_of_lt (by omega), List.getElem?_drop, hlo, Nat.mul_comm]
    have hmm_get : ∀ d < 3, mm.val[d]? = mk.val[3 * grp.val + d]? := by
      intro d hd
      rw [hmm, List.getElem?_take_of_lt (by omega), List.getElem?_drop, hlo, Nat.mul_comm]
    have hcc0 : Slice.index_usize cc 0#usize = Result.ok q0 := by
      simp [Slice.index_usize, hcc_get 0 (by omega), hq0]
    have hcc1 : Slice.index_usize cc 1#usize = Result.ok q1 := by
      simp [Slice.index_usize, hcc_get 1 (by omega), hq1]
    have hcc2 : Slice.index_usize cc 2#usize = Result.ok q2 := by
      simp [Slice.index_usize, hcc_get 2 (by omega), hq2]
    have hmm0 : Slice.index_usize mm 0#usize = Result.ok u0 := by
      simp [Slice.index_usize, hmm_get 0 (by omega), hu0]
    have hmm1 : Slice.index_usize mm 1#usize = Result.ok u1 := by
      simp [Slice.index_usize, hmm_get 1 (by omega), hu1]
    have hmm2 : Slice.index_usize mm 2#usize = Result.ok u2 := by
      simp [Slice.index_usize, hmm_get 2 (by omega), hu2]
    have hs0' := group3_fold_step s0 (limb q0 0) (limb q1 0) (limb q2 0) u0 u1 u2 hs0 cq0.1 cq1.1 cq2.1 bu0 bu1 bu2
    have hs1' := group3_fold_step s1 (limb q0 1) (limb q1 1) (limb q2 1) u0 u1 u2 hs1 cq0.2.1 cq1.2.1 cq2.2.1 bu0 bu1 bu2
    have hs2' := group3_fold_step s2 (limb q0 2) (limb q1 2) (limb q2 2) u0 u1 u2 hs2 cq0.2.2.1 cq1.2.2.1 cq2.2.2.1 bu0 bu1 bu2
    have hs3' := group3_fold_step s3 (limb q0 3) (limb q1 3) (limb q2 3) u0 u1 u2 hs3 cq0.2.2.2.1 cq1.2.2.2.1 cq2.2.2.2.1 bu0 bu1 bu2
    have hs4' := group3_fold_step s4 (limb q0 4) (limb q1 4) (limb q2 4) u0 u1 u2 hs4 cq0.2.2.2.2 cq1.2.2.2.2 cq2.2.2.2.2 bu0 bu1 bu2
    let stepL (s : U64) (l : ℕ) : U64 :=
      fold64 (U64.wrapping_add (U64.wrapping_add (U64.wrapping_add s
        (U64.wrapping_mul (UScalar.cast .U64 (limb q0 l)) (UScalar.cast .U64 u0)))
        (U64.wrapping_mul (UScalar.cast .U64 (limb q1 l)) (UScalar.cast .U64 u1)))
        (U64.wrapping_mul (UScalar.cast .U64 (limb q2 l)) (UScalar.cast .U64 u2)))
    let s0n := stepL s0 0; let s1n := stepL s1 1; let s2n := stepL s2 2
    let s3n := stepL s3 3; let s4n := stepL s4 4
    obtain ⟨r0, r1, r2, r3, r4, hrec, hval⟩ :=
      ih (inc grp) s0n s1n s2n s3n s4n (by omega) hs0'.1 hs1'.1 hs2'.1 hs3'.1 hs4'.1
    have hbody : lane_vals_f_loop1_loop0.body ck mk { start := grp, «end» := 7#usize }
        s0 s1 s2 s3 s4 =
        Result.ok (ControlFlow.cont ({ start := inc grp, «end» := 7#usize }, s0n, s1n, s2n, s3n, s4n)) := by
      simp only [lane_vals_f_loop1_loop0.body, hnext, Aeneas.Std.uncurry, bind_ok, bind_lift,
        ecc, emm, hcc0, hcc1, hcc2, hmm0, hmm1, hmm2,
        idx0, idx1, idx2, idx3, idx4, fold_eq, lo, hi, s0n, s1n, s2n, s3n, s4n, stepL]
    refine ⟨r0, r1, r2, r3, r4, ?_, ?_⟩
    · unfold lane_vals_f_loop1_loop0
      rw [loop]
      simp only [hbody, bind_ok]
      exact hrec
    · have heval_step :
          eval5 (s0n.val : M) (s1n.val : M) (s2n.val : M) (s3n.val : M) (s4n.val : M) =
          eval5 (s0.val : M) (s1.val : M) (s2.val : M) (s3.val : M) (s4.val : M) +
          absF q0 * algebraMap M F (u0.val : M) +
          absF q1 * algebraMap M F (u1.val : M) +
          absF q2 * algebraMap M F (u2.val : M) := by
        rw [hs0'.2, hs1'.2, hs2'.2, hs3'.2, hs4'.2]
        simp only [eval5, absF, map_add, map_mul]
        ring
      rw [hval, heval_step]
      have hsplit : 3 * (rem + 1) = 3 + 3 * rem := by omega
      rw [hsplit, Finset.sum_range_add]
      have h3 : (∑ j ∈ Finset.range 3,
          match ck.val[3 * grp.val + j]?, mk.val[3 * grp.val + j]? with
          | some q, some u => absF q * algebraMap M F (u.val : M)
          | _, _ => 0) =
          absF q0 * algebraMap M F (u0.val : M) +
          absF q1 * algebraMap M F (u1.val : M) +
          absF q2 * algebraMap M F (u2.val : M) := by
        simp [Finset.sum_range_succ, hq0, hq1, hq2, hu0, hu1, hu2]
      have hshift : (∑ j ∈ Finset.range (3 * rem),
          match ck.val[3 * (inc grp).val + j]?, mk.val[3 * (inc grp).val + j]? with
          | some q, some u => absF q * algebraMap M F (u.val : M)
          | _, _ => 0) =
          (∑ j ∈ Finset.range (3 * rem),
          match ck.val[3 * grp.val + (3 + j)]?, mk.val[3 * grp.val + (3 + j)]? with
          | some q, some u => absF q * algebraMap M F (u.val : M)
          | _, _ => 0) := by
        apply Finset.sum_congr rfl; intro j _
        rw [show 3 * (inc grp).val + j = 3 * grp.val + (3 + j) by omega]
      rw [h3, hshift]
      ring

theorem lane_vals_f_loop1_refines
    (circle : Array (Array Quintic 21#usize) 4#usize)
    (ms : Array (Array U32 21#usize) 4#usize)
    (hcircle : ∀ k < 4, ∃ ck, circle.val[k]? = some ck ∧ ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q)
    (hms : ∀ k < 4, ∃ mk, ms.val[k]? = some mk ∧ ∀ i < 21, ∃ u, mk.val[i]? = some u ∧ u.val ≤ 2147483650) :
    ∀ rem (k : Usize) (out : Array Quintic 4#usize),
      k.val + rem = 4 →
      (∀ j < k.val, ∃ q ck mk, out.val[j]? = some q ∧ circle.val[j]? = some ck ∧ ms.val[j]? = some mk ∧
        CanonF q ∧
        absF q = ∑ i : Fin 21,
          match ck.val[i.val]?, mk.val[i.val]? with
          | some c, some u => absF c * algebraMap M F (u.val : M)
          | _, _ => 0) →
      ∃ out', lane_vals_f_loop1 circle ms out k = Result.ok out' ∧
        ∀ j < 4, ∃ q ck mk, out'.val[j]? = some q ∧ circle.val[j]? = some ck ∧ ms.val[j]? = some mk ∧
          CanonF q ∧
          absF q = ∑ i : Fin 21,
            match ck.val[i.val]?, mk.val[i.val]? with
            | some c, some u => absF c * algebraMap M F (u.val : M)
            | _, _ => 0 := by
  intro rem
  induction rem with
  | zero =>
    intro k out hkr hpre
    have hge : ¬ k < 4#usize := by change ¬ k.val < 4; omega
    unfold lane_vals_f_loop1
    rw [loop]
    simp only [lane_vals_f_loop1.body, hge, ↓reduceIte, bind_ok]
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
    obtain ⟨ck, hck_eq, hck_c⟩ := hcircle k.val hlt
    obtain ⟨mk, hmk_eq, hmk_b⟩ := hms k.val hlt
    have hck_idx := array_index_of_getElem? circle k hck_eq
    have hmk_idx := array_index_of_getElem? ms k hmk_eq
    obtain ⟨r0, r1, r2, r3, r4, hinner, hval⟩ :=
      lane_vals_f_loop1_loop0_refines ck mk hck_c hmk_b 7 0#usize 0#u64 0#u64 0#u64 0#u64 0#u64
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨z0, ez0, cz0, vz0⟩ := reduce_twice r0
    obtain ⟨z1, ez1, cz1, vz1⟩ := reduce_twice r1
    obtain ⟨z2, ez2, cz2, vz2⟩ := reduce_twice r2
    obtain ⟨z3, ez3, cz3, vz3⟩ := reduce_twice r3
    obtain ⟨z4, ez4, cz4, vz4⟩ := reduce_twice r4
    let q := five z0 z1 z2 z3 z4
    have cq : CanonF q := ⟨cz0, cz1, cz2, cz3, cz4⟩
    have vq : absF q = ∑ i : Fin 21,
        match ck.val[i.val]?, mk.val[i.val]? with
        | some c, some u => absF c * algebraMap M F (u.val : M)
        | _, _ => 0 := by
      have hq_eval : absF q = eval5 (r0.val : M) (r1.val : M) (r2.val : M) (r3.val : M) (r4.val : M) := by
        simp [absF, q, five, limb, vz0, vz1, vz2, vz3, vz4]
      rw [hq_eval, hval]
      have hz : eval5 ((0#u64).val : M) ((0#u64).val : M) ((0#u64).val : M) ((0#u64).val : M) ((0#u64).val : M) = 0 := by
        simp [eval5, UScalar.ofNatCore_val_eq]
      rw [hz, zero_add]
      let f : ℕ → F := fun i =>
        match ck.val[i]?, mk.val[i]? with
        | some c, some u => absF c * algebraMap M F (u.val : M)
        | _, _ => 0
      have hfin : (∑ i : Fin 21, f i.val) = ∑ j ∈ Finset.range 21, f j :=
        Fin.sum_univ_eq_sum_range f 21
      rw [hfin]
      change (∑ j ∈ Finset.range 21, f (3 * (0#usize).val + j)) = ∑ j ∈ Finset.range 21, f j
      apply Finset.sum_congr rfl; intro i _; simp [UScalar.ofNatCore_val_eq]
    obtain ⟨out1, eout1, hout1_eq, hout1_ne⟩ := array_update_ok out k q hlt
    have hpre' : ∀ j < (Usize.wrapping_add k 1#usize).val,
        ∃ q' ck' mk', out1.val[j]? = some q' ∧ circle.val[j]? = some ck' ∧ ms.val[j]? = some mk' ∧
        CanonF q' ∧
        absF q' = ∑ i : Fin 21,
          match ck'.val[i.val]?, mk'.val[i.val]? with
          | some c, some u => absF c * algebraMap M F (u.val : M)
          | _, _ => 0 := by
      intro j hj
      by_cases hjk : j = k.val
      · subst hjk; exact ⟨q, ck, mk, hout1_eq, hck_eq, hmk_eq, cq, vq⟩
      · obtain ⟨q', ck', mk', hq', hck', hmk', cq', vq'⟩ := hpre j (by omega)
        exact ⟨q', ck', mk', by rw [hout1_ne j hjk, hq'], hck', hmk', cq', vq'⟩
    obtain ⟨out', hrec, hfin⟩ := ih (Usize.wrapping_add k 1#usize) out1 (by omega) hpre'
    have hbody : lane_vals_f_loop1.body circle ms out k =
        Result.ok (ControlFlow.cont (out1, Usize.wrapping_add k 1#usize)) := by
      have eout1' : Array.update out k (Array.make 5#usize [z0, z1, z2, z3, z4]) = Result.ok out1 := eout1
      simp only [lane_vals_f_loop1.body, hlt', ↓reduceIte, hck_idx, hmk_idx, hinner,
        Aeneas.Std.uncurry, ez0, ez1, ez2, ez3, ez4, eout1', bind_ok, bind_lift]
    refine ⟨out', ?_, hfin⟩
    unfold lane_vals_f_loop1
    rw [loop]
    simp only [hbody, bind_ok]
    exact hrec

theorem lane_vals_f_refines (STRIDE : Usize) (openings : Slice U8) (atOff : Usize)
    (circle : Array (Array Quintic 21#usize) 4#usize)
    (hlen : openings.val.length = 19488)
    (hbound : atOff.val + 3 * STRIDE.val + 4 ≤ 928)
    (hcanon : ∀ i < 21, ∀ l < 4,
      Payload.word (bytes openings.val) (928 * i + atOff.val + l * STRIDE.val) < p)
    (hcircle : ∀ k < 4, ∃ ck, circle.val[k]? = some ck ∧ ∀ i < 21, ∃ q, ck.val[i]? = some q ∧ CanonF q) :
    ∃ out, lane_vals_f STRIDE openings atOff circle = Result.ok out ∧
      ∀ k : Fin 4, ∃ q ck, out.val[k.val]? = some q ∧ circle.val[k.val]? = some ck ∧
        CanonF q ∧
        absF q = ∑ i : Fin 21,
          let base := 928 * i.val + atOff.val
          let v0 : M := Payload.word (bytes openings.val) base
          let v1 : M := Payload.word (bytes openings.val) (base + STRIDE.val)
          let v2 : M := Payload.word (bytes openings.val) (base + 2 * STRIDE.val)
          let v3 : M := Payload.word (bytes openings.val) (base + 3 * STRIDE.val)
          match ck.val[i.val]? with
          | some c => absF c * algebraMap M F (hadamardM k v0 v1 v2 v3)
          | none => 0 := by
  have hdiv : Slice.len openings / 928#usize = Result.ok 21#usize := by
    obtain ⟨d, hd, hdv⟩ := usize_div_ok (Slice.len openings) 928#usize (by decide)
    have hlen' : (Slice.len openings).val = 19488 := by simp [Slice.len, hlen]
    have hdeq : d = 21#usize := UScalar.eq_of_val_eq (by
      rw [hdv, hlen']; decide)
    rwa [hdeq] at hd
  have hlt21 : ¬ (21#usize : Usize) < QUERIES := by
    change ¬ (21#usize : Usize).val < QUERIES.val
    unfold QUERIES; decide
  have h0 : LaneWordOK STRIDE openings atOff (Array.repeat 21#usize 0#u32)
      (Array.repeat 21#usize 0#u32) (Array.repeat 21#usize 0#u32) (Array.repeat 21#usize 0#u32) 0 := by
    intro i hi; omega
  obtain ⟨m0, m1, m2, m3, hloop0, hword⟩ :=
    lane_vals_f_loop0_refines STRIDE openings atOff hlen hbound hcanon 21 0#usize _ _ _ _ (by decide) h0
  let ms := Array.make 4#usize [m0, m1, m2, m3]
  have hms : ∀ k < 4, ∃ mk, ms.val[k]? = some mk ∧ ∀ i < 21, ∃ u, mk.val[i]? = some u ∧ u.val ≤ 2147483650 := by
    intro k hk
    interval_cases k
    · exact ⟨m0, rfl, fun i hi => by obtain ⟨u0, _, _, _, hu0, bu0, _⟩ := hword ⟨i, hi⟩ hi; exact ⟨u0, hu0, bu0⟩⟩
    · exact ⟨m1, rfl, fun i hi => by obtain ⟨_, u1, _, _, _, _, _, hu1, bu1, _⟩ := hword ⟨i, hi⟩ hi; exact ⟨u1, hu1, bu1⟩⟩
    · exact ⟨m2, rfl, fun i hi => by obtain ⟨_, _, u2, _, _, _, _, _, _, _, hu2, bu2, _⟩ := hword ⟨i, hi⟩ hi; exact ⟨u2, hu2, bu2⟩⟩
    · exact ⟨m3, rfl, fun i hi => by obtain ⟨_, _, _, u3, _, _, _, _, _, _, _, _, _, hu3, bu3, _⟩ := hword ⟨i, hi⟩ hi; exact ⟨u3, hu3, bu3⟩⟩
  obtain ⟨out, hloop1, hout⟩ :=
    lane_vals_f_loop1_refines circle ms hcircle hms 4 0#usize (Array.repeat 4#usize Quintic.ZERO)
      (by decide) (by intro j hj; simp at hj)
  refine ⟨out, ?_, ?_⟩
  · have hq21 : QUERIES = 21#usize := by unfold QUERIES; rfl
    simp only [lane_vals_f, opening_bytes_ok, hdiv, hq21, ite_self, bind_ok, hloop0,
      Aeneas.Std.uncurry]
    exact hloop1
  · intro k
    obtain ⟨q, ck, mk, hq, hck, hmk, cq, vq⟩ := hout k.val k.isLt
    refine ⟨q, ck, hq, hck, cq, ?_⟩
    rw [vq]
    apply Finset.sum_congr rfl; intro i _
    obtain ⟨u0, u1, u2, u3, hu0, _, eu0, hu1, _, eu1, hu2, _, eu2, hu3, _, eu3⟩ := hword i i.isLt
    fin_cases k
    · have hmk' : mk = m0 := Option.some.inj (hmk.symm.trans rfl)
      subst hmk'; simp only [hu0]; cases ck.val[i.val]? <;> simp [eu0]
    · have hmk' : mk = m1 := Option.some.inj (hmk.symm.trans rfl)
      subst hmk'; simp only [hu1]; cases ck.val[i.val]? <;> simp [eu1]
    · have hmk' : mk = m2 := Option.some.inj (hmk.symm.trans rfl)
      subst hmk'; simp only [hu2]; cases ck.val[i.val]? <;> simp [eu2]
    · have hmk' : mk = m3 := Option.some.inj (hmk.symm.trans rfl)
      subst hmk'; simp only [hu3]; cases ck.val[i.val]? <;> simp [eu3]

#print axioms opening_bytes_ok
#print axioms openings_bytes_ok
#print axioms lane_vals_f_refines
end
end V2.Refine.OnlineProof
