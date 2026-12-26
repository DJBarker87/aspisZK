import ProverBase
import ProverMerkle
import ProverTranscript
import QuinticArith
import LazyCoinsAndSetup
import ErrorSurface5
import AttemptRefine5
import Priv3.P9.Node

namespace V2.ProverRefine4
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## Shared Foundation for Pass 4 (`Prover4Base`)

Directly against `AspisV2Prover/Funs.lean` (`4dced9af`), this module provides:
1. Exact external-library specifications for every opaque Rust stdlib extern used in the tail of
   `prove_f5w24_attempt` (`TryReserveExactSpec`, `U32ReverseBitsExactSpec`,
   `SliceSortUnstableU32Spec`, `VecDedupU32Spec`, `VecClearSpec`, `VecTruncateSpec`,
   `OptionTrySpec`, `SliceEqArrayU8Spec`, reusing `CoreMemDropSpec` from Pass 3).
2. Base-field (`reduce_u64`, `M31.{mul, neg, double}`), circle-group (`CM31.{mul, square, pow}`
   refined to `V2.ZK3.Honest.Trial.Domain.{mul, power}`), quintic (`Quintic.{mul_add, double,
   to_le_bytes}`), and decic (`Decic.{add, add_f, sub, double, mul_m31, mul_f, mul_f_add, mul,
   mul_add, to_le_bytes}`) arithmetic refinements, mirroring `refine/DecicProduct.lean` and
   `refine/DecicScalars.lean`.
3. `encode_f_slice`, `encode_g_slice`, `aspis_core.r0.heap.filled`, and exact-value refinement
   of `SharedLoPoints.new` to `V2.ZK3.Honest.Trial.Domain.power (128 + 512 * (rev 11 lo * 1024))`.
-/

private theorem rbind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := bind_ok x f

theorem prod_bind_ok {α β γ : Type} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← Result.ok (x, y); f a b) = f x y := by
  simp only [bind_ok]; rfl

/-! ### 1. Exact stdlib external specifications -/

/-- Byte bound covering every `Vec::try_reserve_exact` call site in the V2-PIN-5 prover:
`TOP_LEAVES * size_of::<[u8; 32]>() = 8192 * 32 = 262,144 = 2^18` bytes (well under `2^31` on `wasm32`). -/
def reserveByteBound : ℕ := 2 ^ 18

/-- Exact Rust `core::mem::size_of` (in bytes, identical on 32-bit `wasm32` and 64-bit targets)
for every element type passed to `Vec::try_reserve_exact` by the V2-PIN-5 prover.
Note `aspis_core.field.M31` is definitionally `Std.U32`, so `ReserveElemSize.u32` covers both. -/
inductive ReserveElemSize : Type → ℕ → Prop where
  | u32 : ReserveElemSize U32 4
  | pointM31 : ReserveElemSize (aspis_core.r0.domain.Point aspis_core.field.M31) 8
  | copyLink : ReserveElemSize aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 8
  | quintic : ReserveElemSize aspis_core.field.quintic.Quintic 20
  | block32 : ReserveElemSize (Array U8 32#usize) 32

/-- Exact allocator-success specification for `alloc::vec::Vec::try_reserve_exact`
(`FunsExternal.lean:299`) restricted to the V2-PIN-5 prover element types and byte budget
`(v.len() + n) * size_of::<T>() ≤ 2^18` (`262,144` bytes, well under `isize::MAX` on `wasm32`). -/
def TryReserveExactSpec : Prop :=
  ∀ {T : Type} {sz : ℕ} (v : alloc.vec.Vec T) (n : Usize),
    ReserveElemSize T sz →
    (v.val.length + n.val) * sz ≤ reserveByteBound →
    alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v n =
      Result.ok (core.result.Result.Ok (), v)

/-- Pure 32-bit bit-reversal function matching Rust's `u32::reverse_bits`. -/
def bitRev32 (x : ℕ) : ℕ := V2.ZK3.Honest.Trial.Domain.rev 32 x

theorem domain_rev_lt (n u : ℕ) : V2.ZK3.Honest.Trial.Domain.rev n u < 2 ^ n := by
  induction n generalizing u with
  | zero => simp [V2.ZK3.Honest.Trial.Domain.rev]
  | succ n ih =>
    rw [V2.ZK3.Honest.Trial.Domain.rev]
    have h1 := ih (u / 2)
    have h2 : u % 2 * 2 ^ n ≤ 2 ^ n := by
      rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [h]
    have h3 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

theorem bitRev32_lt (x : ℕ) : bitRev32 x < 2 ^ 32 := domain_rev_lt 32 x

/-- Exact specification of `core::num::u32::reverse_bits` (`FunsExternal.lean:124`). -/
def U32ReverseBitsExactSpec : Prop :=
  ∀ x : U32, core.num.U32.reverse_bits x =
    Result.ok (UScalar.ofNatCore (ty := .U32) (bitRev32 x.val) (bitRev32_lt x.val))

theorem u32ReverseBitsSpec_of_exact (h : U32ReverseBitsExactSpec) : U32ReverseBitsSpec :=
  fun x => ⟨_, h x⟩

/-- Exact specification of `core::slice::sort_unstable` on `u32` (`FunsExternal.lean:189`). -/
def SliceSortUnstableU32Spec : Prop :=
  ∀ s : Slice U32, ∃ s' : Slice U32,
    core.slice.Slice.sort_unstable core.cmp.OrdU32 s = Result.ok s' ∧
    s'.val.Perm s.val ∧
    s'.val.Pairwise (fun a b => a.val ≤ b.val)

/-- Pure adjacent deduplication matching `alloc::vec::Vec::dedup` on sorted lists. -/
def listDedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then listDedup (b :: rest) else a :: listDedup (b :: rest)

/-- Exact specification of `alloc::vec::Vec::dedup` on `u32` (`FunsExternal.lean:334`). -/
def VecDedupU32Spec : Prop :=
  ∀ v : alloc.vec.Vec U32, ∃ v' : alloc.vec.Vec U32,
    alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU32 v = Result.ok v' ∧
    v'.val = listDedup v.val

/-- Exact specification of `alloc::vec::Vec::clear` (`FunsExternal.lean:326`). -/
def VecClearSpec : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T),
    alloc.vec.Vec.clear alloc.alloc.Global v = Result.ok (alloc.vec.Vec.new T)

/-- Exact specification of `alloc::vec::Vec::truncate` (`FunsExternal.lean:317`). -/
def VecTruncateSpec : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (len : Usize),
    ∃ v' : alloc.vec.Vec T,
      alloc.vec.Vec.truncate alloc.alloc.Global v len = Result.ok v' ∧
      v'.val = v.val.take len.val

/-- Exact specification of `core::option::Option` `Try` / `FromResidual`
(`FunsExternal.lean:153,164`). -/
def OptionTrySpec : Prop :=
  (∀ {T : Type} (x : T),
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue x)) ∧
  (∀ {T : Type},
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option T) =
      Result.ok (core.ops.control_flow.ControlFlow.Break none)) ∧
  (∀ {T : Type},
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T none =
      Result.ok none)

/-- Exact specification of `[u8]::ne(&[u8; 32])` (`FunsExternal.lean:29`). -/
def SliceEqArrayU8Spec : Prop :=
  ∀ (s : Slice U8) (a : Array U8 32#usize),
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s a =
      Result.ok (decide (s.val ≠ a.val))

/-! ### 2. Utility lemmas for `Usize`, `U64`, `Vec`, `Array` -/

theorem usize_lt_pow_big (n : ℕ) (hn : n ≤ 2 ^ 30) : n < 2 ^ UScalarTy.Usize.numBits := by
  cases System.Platform.numBits_eq with
  | inl h => rw [UScalarTy.numBits, h]; omega
  | inr h => rw [UScalarTy.numBits, h]; omega

theorem usize_max_ge_big (n : ℕ) (hn : n ≤ 2 ^ 30) : n ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]; omega
  | inr h => simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]; omega

theorem u64_val_lt (x : U64) : x.val < 2 ^ 64 := x.bv.isLt

theorem u32_val_lt (x : U32) : x.val < 2 ^ 32 := x.bv.isLt

theorem u64_add_no_wrap (x y : U64) (h : x.val + y.val < 2 ^ 64) :
    (U64.wrapping_add x y).val = x.val + y.val := by
  rw [U64.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

theorem u64_sub_no_wrap (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val - y.val := by
  rw [U64.wrapping_sub_val_eq, UScalar.size_def]
  have hx := u64_val_lt x
  have hy := u64_val_lt y
  have he : x.val + (2 ^ 64 - y.val) = (x.val - y.val) + 2 ^ 64 := by omega
  change (x.val + (2 ^ 64 - y.val)) % 2 ^ 64 = x.val - y.val
  rw [he, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem u64_mul_no_wrap (x y : U64) (h : x.val * y.val < 2 ^ 64) :
    (U64.wrapping_mul x y).val = x.val * y.val := by
  rw [U64.wrapping_mul_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

theorem u64_shr_val (x : U64) (k : U32) (hk : k.val < 64) :
    (U64.wrapping_shr x k).val = x.val >>> k.val := by
  change (x.bv >>> (k.val % 64)).toNat = x.val >>> k.val
  rw [Nat.mod_eq_of_lt hk, BitVec.toNat_ushiftRight]; rfl

theorem u64_and_mask_p (x : U64) :
    (x &&& 2147483647#u64).val = x.val % 2 ^ 31 := by
  change (x.bv &&& BitVec.ofNat 64 (2 ^ 31 - 1)).toNat = x.val % 2 ^ 31
  rw [BitVec.toNat_and]
  have hmask : (BitVec.ofNat 64 (2 ^ 31 - 1)).toNat = 2 ^ 31 - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem u64_shr_31 (x : U64) : (U64.wrapping_shr x 31#u32).val = x.val / 2 ^ 31 := by
  rw [u64_shr_val x 31#u32 (by decide), Nat.shiftRight_eq_div_pow]; rfl

theorem vec_extend_u8 (buf : alloc.vec.Vec U8) (s : Slice U8)
    (h : buf.val.length + s.val.length ≤ 2 ^ 30) :
    ∃ buf1 : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf s = Result.ok buf1 ∧
      buf1.val = buf.val ++ s.val := by
  have hle : buf.length + s.length ≤ Usize.max := by
    change buf.val.length + s.val.length ≤ Usize.max
    exact h.trans (usize_max_ge_big (2 ^ 30) le_rfl)
  have hcl : List.clone core.clone.CloneU8.clone s.val = Result.ok ⟨s.val, rfl⟩ := by
    unfold List.clone
    induction s.val with
    | nil => rfl
    | cons x xs ih =>
      unfold List.mapM_with_length; rw [ih, rbind_ok]; dsimp only
      rw [show liftFun1 core.clone.impls.CloneU8.clone x = Result.ok x from rfl, rbind_ok]; rfl
  refine ⟨alloc.vec.Vec.from (buf.val ++ s.val) (by simp only [List.length_append]; exact hle), ?_, ?_⟩
  · unfold alloc.vec.Vec.extend_from_slice
    rw [dite_eq_left hle, hcl, rbind_ok]
  · simp only [alloc.vec.Vec.from_val]

theorem heap_filled_ok {T : Type} {sz : ℕ} (inst : core.marker.Copy T)
    (htr : TryReserveExactSpec) (hsz : ReserveElemSize T sz)
    (n : Usize) (hn : n.val * sz ≤ reserveByteBound) (v : T)
    (hcl : inst.cloneInst.clone v = Result.ok v) :
    ∃ out : alloc.vec.Vec T,
      aspis_core.r0.heap.filled inst n v = Result.ok (core.result.Result.Ok out) ∧
      out.val = List.replicate n.val v := by
  have hres := htr (alloc.vec.Vec.new T) n hsz (by simp; exact hn)
  have hrz : ∃ out : alloc.vec.Vec T,
      alloc.vec.Vec.resize inst.cloneInst (alloc.vec.Vec.new T) n v = Result.ok out ∧
      out.val = List.replicate n.val v := by
    unfold alloc.vec.Vec.resize
    have h0 : (alloc.vec.Vec.new T).length = 0 := rfl
    have hnot : ¬ (n.val < (alloc.vec.Vec.new T).length) := by rw [h0]; omega
    rw [ite_eq_right hnot, hcl, rbind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [alloc.vec.Vec.from_val, alloc.vec.Vec.new]
    simp [List.resize]
  obtain ⟨out, hout, hval⟩ := hrz
  refine ⟨out, ?_, hval⟩
  unfold aspis_core.r0.heap.filled
  rw [hres, bind_ok]
  simp only [Aeneas.Std.uncurry]
  have hmap : core.result.Result.map_err
      (aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError inst)
      (core.result.Result.Ok ()) () = Result.ok (core.result.Result.Ok ()) := rfl
  have hbr : core.result.Result.Insts.CoreOpsTry.branch
      (E := aspis_core.r0.Error) (core.result.Result.Ok ()) =
      Result.ok (core.ops.control_flow.ControlFlow.Continue ()) := rfl
  rw [hmap, bind_ok, hbr, bind_ok]
  rw [hout, bind_ok]

/-! ### 3. `M31` and `CM31` arithmetic refinement -/

theorem reduce_u64_refines (x : U64) :
    ∃ r : M31, aspis_core.field.reduce_u64 x = Result.ok r ∧
      CanonM31 r ∧ absM31 r = (x.val : M) := by
  have hx_lt : x.val < 2 ^ 64 := u64_val_lt x
  have hp_cast : (UScalar.cast .U64 aspis_core.field.P) = 2147483647#u64 := by
    unfold aspis_core.field.P; decide
  have hmask1 : (x &&& 2147483647#u64).val = x.val % 2 ^ 31 := u64_and_mask_p x
  have hshr1 : (U64.wrapping_shr x 31#u32).val = x.val / 2 ^ 31 := u64_shr_31 x
  let x1 := U64.wrapping_add (x &&& 2147483647#u64) (U64.wrapping_shr x 31#u32)
  have hx1_val : x1.val = x.val % 2 ^ 31 + x.val / 2 ^ 31 := by
    rw [u64_add_no_wrap _ _ (by rw [hmask1, hshr1]; omega), hmask1, hshr1]
  have hx1_lt : x1.val < 2 ^ 33 + 2 ^ 31 := by rw [hx1_val]; omega
  have hmask2 : (x1 &&& 2147483647#u64).val = x1.val % 2 ^ 31 := u64_and_mask_p x1
  have hshr2 : (U64.wrapping_shr x1 31#u32).val = x1.val / 2 ^ 31 := u64_shr_31 x1
  let x2 := U64.wrapping_add (x1 &&& 2147483647#u64) (U64.wrapping_shr x1 31#u32)
  have hx2_val : x2.val = x1.val % 2 ^ 31 + x1.val / 2 ^ 31 := by
    rw [u64_add_no_wrap _ _ (by rw [hmask2, hshr2]; omega), hmask2, hshr2]
  have hx2_lt : x2.val < 2 * p := by rw [hx2_val]; unfold p; omega
  let x3 := UScalar.cast .U32 x2
  have hx3_val : x3.val = x2.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change x2.val < 2 ^ 32; unfold p at hx2_lt; omega)
  have h2pow31 : ((2 ^ 31 : ℕ) : M) = 1 := by decide
  have hmod1 : (x1.val : M) = (x.val : M) := by
    have hdiv := Nat.div_add_mod x.val (2 ^ 31)
    have hcast : ((2 ^ 31 * (x.val / 2 ^ 31) + x.val % 2 ^ 31 : ℕ) : M) = (x.val : M) := by
      rw [hdiv]
    rw [hx1_val, Nat.cast_add, add_comm]
    simpa only [Nat.cast_add, Nat.cast_mul, h2pow31, one_mul] using hcast
  have hmod2 : (x2.val : M) = (x1.val : M) := by
    have hdiv := Nat.div_add_mod x1.val (2 ^ 31)
    have hcast : ((2 ^ 31 * (x1.val / 2 ^ 31) + x1.val % 2 ^ 31 : ℕ) : M) = (x1.val : M) := by
      rw [hdiv]
    rw [hx2_val, Nat.cast_add, add_comm]
    simpa only [Nat.cast_add, Nat.cast_mul, h2pow31, one_mul] using hcast
  have hpx : aspis_core.field.P.val = p := emitted_P_val
  by_cases hge : x3 ≥ aspis_core.field.P
  · have hge' : p ≤ x3.val := by change aspis_core.field.P.val ≤ x3.val at hge; omega
    let r := U32.wrapping_sub x3 aspis_core.field.P
    have hr_val : r.val = x3.val - p := by
      rw [u32_sub_no_wrap _ _ (by omega), hpx]
    refine ⟨r, ?_, ?_, ?_⟩
    · unfold aspis_core.field.reduce_u64
      simp only [bind_lift, hp_cast]
      change (if x3 ≥ aspis_core.field.P then Result.ok r else Result.ok x3) = Result.ok r
      rw [ite_eq_left hge]
    · unfold CanonM31; rw [hr_val, hx3_val]; omega
    · unfold absM31; rw [hr_val, Nat.cast_sub hge', ZMod.natCast_self, sub_zero, hx3_val, hmod2, hmod1]
  · have hlt' : x3.val < p := by
      have : ¬ aspis_core.field.P.val ≤ x3.val := hge; omega
    refine ⟨x3, ?_, hlt', ?_⟩
    · unfold aspis_core.field.reduce_u64
      simp only [bind_lift, hp_cast]
      change (if x3 ≥ aspis_core.field.P then Result.ok (U32.wrapping_sub x3 aspis_core.field.P) else Result.ok x3) = Result.ok x3
      rw [ite_eq_right hge]
    · unfold absM31; rw [hx3_val, hmod2, hmod1]

theorem m31_mul_refines (x y : M31) (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z : M31, M31.mul x y = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x * absM31 y := by
  let x64 := UScalar.cast .U64 x
  let y64 := UScalar.cast .U64 y
  have hx64 : x64.val = x.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change x.val < 2 ^ 64; unfold CanonM31 p at hx; omega)
  have hy64 : y64.val = y.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change y.val < 2 ^ 64; unfold CanonM31 p at hy; omega)
  have hprod_lt : x64.val * y64.val < 2 ^ 64 := by
    rw [hx64, hy64]; unfold CanonM31 p at hx hy
    calc x.val * y.val < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' (by omega) (by omega)
      _ < 2 ^ 64 := by decide
  let prod := U64.wrapping_mul x64 y64
  have hprod_val : prod.val = x.val * y.val := by
    rw [u64_mul_no_wrap _ _ hprod_lt, hx64, hy64]
  obtain ⟨z, hz, hzc, hza⟩ := reduce_u64_refines prod
  refine ⟨z, ?_, hzc, ?_⟩
  · unfold M31.mul; simp only [bind_lift]; rw [hz, bind_ok]
  · rw [hza, hprod_val, Nat.cast_mul]; rfl

theorem m31_neg_refines (x : M31) (hx : CanonM31 x) :
    ∃ z : M31, M31.neg x = Result.ok z ∧ CanonM31 z ∧ absM31 z = -absM31 x := by
  by_cases h0 : x = 0#u32
  · subst h0
    refine ⟨0#u32, by unfold M31.neg; simp, by unfold CanonM31 p; decide, by unfold absM31; simp⟩
  · have hpos : 0 < x.val := by
      have : x.val ≠ 0 := fun h => h0 (UScalar.val_eq_imp _ _ h)
      omega
    have hxlt : x.val < p := hx
    let z := U32.wrapping_sub aspis_core.field.P x
    have hz_val : z.val = p - x.val := by
      rw [u32_sub_no_wrap _ _ (by rw [emitted_P_val]; omega), emitted_P_val]
    refine ⟨z, ?_, ?_, ?_⟩
    · unfold M31.neg; rw [ite_eq_right h0, bind_lift]
    · unfold CanonM31; rw [hz_val]; omega
    · unfold absM31; rw [hz_val, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]

theorem m31_double_refines (x : M31) (hx : CanonM31 x) :
    ∃ z : M31, M31.double x = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x + absM31 x :=
  m31_add_refines x x hx hx

/-- Canonical `CM31` pair `(a, b)` with both limbs `< p`. -/
def CanonCM31 (c : CM31) : Prop := CanonM31 c.a ∧ CanonM31 c.b

/-- Abstraction of `CM31` into `V2.ZK3.Honest.Trial.Domain.Point = M × M`. -/
def absCM31 (c : CM31) : V2.ZK3.Honest.Trial.Domain.Point := (absM31 c.a, absM31 c.b)

private theorem from_u64_u32_val (u : U32) : (core.convert.num.FromU64U32.from u).val = u.val := by
  change (UScalar.cast .U64 u).val = u.val
  have hu : u.val < 2 ^ 32 := u32_val_lt u
  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change u.val < 2 ^ 64; omega)

theorem cm31_mul_refines (x y : CM31) (hx : CanonCM31 x) (hy : CanonCM31 y) :
    ∃ z : CM31, CM31.mul x y = Result.ok z ∧ CanonCM31 z ∧
      absCM31 z = V2.ZK3.Honest.Trial.Domain.mul (absCM31 x) (absCM31 y) := by
  obtain ⟨m0, hm0, cm0, am0⟩ := m31_mul_refines x.a y.a hx.1 hy.1
  obtain ⟨m1, hm1, cm1, am1⟩ := m31_mul_refines x.b y.b hx.2 hy.2
  have hxa := from_u64_u32_val x.a
  have hxb := from_u64_u32_val x.b
  have hya := from_u64_u32_val y.a
  have hyb := from_u64_u32_val y.b
  have hx1 : x.a.val < p := hx.1
  have hx2 : x.b.val < p := hx.2
  have hy1 : y.a.val < p := hy.1
  have hy2 : y.b.val < p := hy.2
  let s1 := U64.wrapping_add (core.convert.num.FromU64U32.from x.a) (core.convert.num.FromU64U32.from x.b)
  let s2 := U64.wrapping_add (core.convert.num.FromU64U32.from y.a) (core.convert.num.FromU64U32.from y.b)
  have hs1 : s1.val = x.a.val + x.b.val := by rw [u64_add_no_wrap _ _ (by rw [hxa, hxb]; unfold p at *; omega), hxa, hxb]
  have hs2 : s2.val = y.a.val + y.b.val := by rw [u64_add_no_wrap _ _ (by rw [hya, hyb]; unfold p at *; omega), hya, hyb]
  have hprod_lt : s1.val * s2.val < 2 ^ 64 := by
    rw [hs1, hs2]; unfold p at *
    calc (x.a.val + x.b.val) * (y.a.val + y.b.val)
        < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (by omega) (by omega)
      _ = 2 ^ 64 := by decide
  let prod := U64.wrapping_mul s1 s2
  have hprod_val : prod.val = (x.a.val + x.b.val) * (y.a.val + y.b.val) := by
    rw [u64_mul_no_wrap _ _ hprod_lt, hs1, hs2]
  obtain ⟨m2, hm2, cm2, am2⟩ := reduce_u64_refines prod
  obtain ⟨re, hre, cre, are⟩ := m31_sub_refines m0 m1 cm0 cm1
  obtain ⟨im0, him0, cim0, aim0⟩ := m31_sub_refines m2 m0 cm2 cm0
  obtain ⟨im, him, cim, aim⟩ := m31_sub_refines im0 m1 cim0 cm1
  refine ⟨{ a := re, b := im }, ?_, ⟨cre, cim⟩, ?_⟩
  · unfold CM31.mul
    rw [hm0, bind_ok, hm1, bind_ok]
    simp only [bind_lift]
    change (do
      let m2' ← M31.reduce_u64 prod
      let m ← M31.sub m0 m1
      let m3 ← M31.sub m2' m0
      let m4 ← M31.sub m3 m1
      Result.ok ({ a := m, b := m4 } : CM31)) = _
    unfold M31.reduce_u64
    rw [hm2, bind_ok, rbind_ok, hre, rbind_ok, him0, rbind_ok, him, rbind_ok]
  · simp only [absCM31, V2.ZK3.Honest.Trial.Domain.mul, are, aim, aim0, am0, am1, am2, hprod_val,
      Nat.cast_mul, Nat.cast_add]
    apply Prod.ext
    · rfl
    · dsimp only; unfold absM31; ring

theorem cm31_square_refines (x : CM31) (hx : CanonCM31 x) :
    ∃ z : CM31, CM31.square x = Result.ok z ∧ CanonCM31 z ∧
      absCM31 z = V2.ZK3.Honest.Trial.Domain.mul (absCM31 x) (absCM31 x) := by
  have hxa := from_u64_u32_val x.a
  have hxb := from_u64_u32_val x.b
  have hxp : (core.convert.num.FromU64U32.from aspis_core.field.P).val = p := by
    rw [from_u64_u32_val, emitted_P_val]
  have hx1 : x.a.val < p := hx.1
  have hx2 : x.b.val < p := hx.2
  let s1 := U64.wrapping_add (core.convert.num.FromU64U32.from x.a) (core.convert.num.FromU64U32.from x.b)
  let ap := U64.wrapping_add (core.convert.num.FromU64U32.from x.a) (core.convert.num.FromU64U32.from aspis_core.field.P)
  let s2 := U64.wrapping_sub ap (core.convert.num.FromU64U32.from x.b)
  have hs1 : s1.val = x.a.val + x.b.val := by rw [u64_add_no_wrap _ _ (by rw [hxa, hxb]; unfold p at *; omega), hxa, hxb]
  have hap : ap.val = x.a.val + p := by rw [u64_add_no_wrap _ _ (by rw [hxa, hxp]; unfold p at *; omega), hxa, hxp]
  have hs2 : s2.val = x.a.val + p - x.b.val := by
    rw [u64_sub_no_wrap _ _ (by rw [hap, hxb]; omega), hap, hxb]
  have hs2_lt : s2.val < 2 ^ 32 := by rw [hs2]; unfold p at *; omega
  have hprod_lt : s1.val * s2.val < 2 ^ 64 := by
    calc s1.val * s2.val < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (by rw [hs1]; unfold p at *; omega) hs2_lt
      _ = 2 ^ 64 := by decide
  let prod := U64.wrapping_mul s1 s2
  have hprod_val : prod.val = (x.a.val + x.b.val) * (x.a.val + p - x.b.val) := by
    rw [u64_mul_no_wrap _ _ hprod_lt, hs1, hs2]
  obtain ⟨re, hre, cre, are⟩ := reduce_u64_refines prod
  obtain ⟨ab, hab, cab, aab⟩ := m31_mul_refines x.a x.b hx.1 hx.2
  obtain ⟨im, him, cim, aim⟩ := m31_double_refines ab cab
  refine ⟨{ a := re, b := im }, ?_, ⟨cre, cim⟩, ?_⟩
  · unfold CM31.square
    simp only [bind_lift]
    change (do
      let m ← M31.reduce_u64 prod
      let m1 ← M31.mul x.a x.b
      let m2 ← M31.double m1
      Result.ok ({ a := m, b := m2 } : CM31)) = _
    unfold M31.reduce_u64
    rw [hre, bind_ok, rbind_ok, hab, rbind_ok, him, rbind_ok]
  · simp only [absCM31, V2.ZK3.Honest.Trial.Domain.mul, are, aim, aab, hprod_val, Nat.cast_mul, Nat.cast_add]
    have hsub : ((x.a.val + p - x.b.val : ℕ) : M) = absM31 x.a - absM31 x.b := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]; rfl
    rw [hsub]
    ext <;> (dsimp only; unfold absM31; ring)

/-- Pure binary exponentiation in `V2.ZK3.Honest.Trial.Domain.Point`. -/
def ptPow (b : V2.ZK3.Honest.Trial.Domain.Point) : ℕ → V2.ZK3.Honest.Trial.Domain.Point
  | 0 => (1, 0)
  | n + 1 => V2.ZK3.Honest.Trial.Domain.mul (ptPow b n) b

theorem ptPow_add (b : V2.ZK3.Honest.Trial.Domain.Point) (m n : ℕ) :
    ptPow b (m + n) = V2.ZK3.Honest.Trial.Domain.mul (ptPow b m) (ptPow b n) := by
  induction n with
  | zero => simp [ptPow, V2.ZK3.Honest.Trial.Domain.mul]
  | succ n ih =>
    rw [Nat.add_succ, ptPow, ih, ptPow]
    ext <;> simp only [V2.ZK3.Honest.Trial.Domain.mul] <;> ring

theorem ptPow_mul_two (b : V2.ZK3.Honest.Trial.Domain.Point) (n : ℕ) :
    ptPow (V2.ZK3.Honest.Trial.Domain.mul b b) n = ptPow b (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ptPow, ih, Nat.mul_succ, ptPow_add]
    have h2 : ptPow b 2 = V2.ZK3.Honest.Trial.Domain.mul b b := by
      simp [ptPow, V2.ZK3.Honest.Trial.Domain.mul]
    rw [h2]

theorem ptPow_g_eq_power (n : ℕ) :
    ptPow V2.ZK3.Honest.Trial.Domain.g n = V2.ZK3.Honest.Trial.Domain.power n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ptPow, V2.ZK3.Honest.Trial.Domain.power, ih]

theorem cm31_pow_refines (x : CM31) (hx : CanonCM31 x) (exp : U64) :
    ∃ z : CM31, CM31.pow x exp = Result.ok z ∧ CanonCM31 z ∧
      absCM31 z = ptPow (absCM31 x) exp.val := by
  have hloop : ∀ (k : ℕ) (e : U64) (_ : e.val < 2 ^ k) (b a : CM31),
      CanonCM31 b → CanonCM31 a →
      ∃ z : CM31, CM31.pow_loop e b a = Result.ok z ∧ CanonCM31 z ∧
        absCM31 z = V2.ZK3.Honest.Trial.Domain.mul (absCM31 a) (ptPow (absCM31 b) e.val) := by
    intro k; induction k with
    | zero =>
      intro e he b a hb ha
      have he0 : e = 0#u64 := UScalar.val_eq_imp _ _ (by change e.val = 0; omega)
      subst he0
      refine ⟨a, ?_, ha, by simp [ptPow, V2.ZK3.Honest.Trial.Domain.mul]⟩
      unfold CM31.pow_loop; rw [loop]; dsimp only
      unfold CM31.pow_loop.body; simp
    | succ k ih =>
      intro e he b a hb ha
      by_cases hgt : e > 0#u64
      · have hand : (e &&& 1#u64).val = e.val % 2 := by
          change (e.bv &&& BitVec.ofNat 64 1).toNat = e.val % 2
          rw [BitVec.toNat_and]
          have h1 : (BitVec.ofNat 64 1).toNat = 2 ^ 1 - 1 := by decide
          rw [h1, Nat.and_two_pow_sub_one_eq_mod]; rfl
        have hshr : (U64.wrapping_shr e 1#u32).val = e.val / 2 := by
          rw [u64_shr_val e 1#u32 (by decide), Nat.shiftRight_eq_div_pow]; rfl
        have hshr_lt : (U64.wrapping_shr e 1#u32).val < 2 ^ k := by
          rw [hshr]; rw [pow_succ'] at he; omega
        obtain ⟨b2, hb2, cb2, ab2⟩ := cm31_square_refines b hb
        by_cases hbit : (e &&& 1#u64) = 1#u64
        · have hodd : e.val % 2 = 1 := by
            have := congrArg UScalar.val hbit; rw [hand] at this; exact this
          obtain ⟨a1, ha1, ca1, aa1⟩ := cm31_mul_refines a b ha hb
          obtain ⟨z, hz, cz, az⟩ := ih (U64.wrapping_shr e 1#u32) hshr_lt b2 a1 cb2 ca1
          refine ⟨z, ?_, cz, ?_⟩
          · unfold CM31.pow_loop at hz ⊢; rw [loop]; dsimp only
            unfold CM31.pow_loop.body
            rw [ite_eq_left hgt, bind_lift, ite_eq_left hbit, ha1, bind_ok, hb2, bind_ok, bind_lift, bind_ok]
            exact hz
          · rw [az, aa1, ab2, ptPow_mul_two, hshr]
            have he_eq : e.val = 2 * (e.val / 2) + 1 := by omega
            conv_rhs => rw [he_eq]
            rw [ptPow]
            ext <;> simp only [V2.ZK3.Honest.Trial.Domain.mul] <;> ring
        · have heven : e.val % 2 = 0 := by
            have hne : e.val % 2 ≠ 1 := fun h => hbit (UScalar.val_eq_imp _ _ (by rw [hand]; exact h))
            omega
          obtain ⟨z, hz, cz, az⟩ := ih (U64.wrapping_shr e 1#u32) hshr_lt b2 a cb2 ha
          refine ⟨z, ?_, cz, ?_⟩
          · unfold CM31.pow_loop at hz ⊢; rw [loop]; dsimp only
            unfold CM31.pow_loop.body
            rw [ite_eq_left hgt, bind_lift, ite_eq_right hbit, bind_ok, hb2, bind_ok, bind_lift, bind_ok]
            exact hz
          · rw [az, ab2, ptPow_mul_two, hshr]
            have he_eq : e.val = 2 * (e.val / 2) := by omega
            conv_rhs => rw [he_eq]
      · have he0 : e.val = 0 := by
          have : ¬ (0 < e.val) := hgt; omega
        refine ⟨a, ?_, ha, by rw [he0]; simp [ptPow, V2.ZK3.Honest.Trial.Domain.mul]⟩
        unfold CM31.pow_loop; rw [loop]; dsimp only
        unfold CM31.pow_loop.body; rw [ite_eq_right hgt, bind_ok]
  have hone_c : CanonCM31 CM31.ONE := ⟨by unfold CM31.ONE CanonM31 p; decide, by unfold CM31.ONE CanonM31 p; decide⟩
  have hone_a : absCM31 CM31.ONE = (1, 0) := by unfold CM31.ONE absCM31 absM31; rfl
  obtain ⟨z, hz, cz, az⟩ := hloop 64 exp (u64_val_lt exp) x CM31.ONE hx hone_c
  refine ⟨z, hz, cz, ?_⟩
  rw [az, hone_a]; ext <;> simp only [V2.ZK3.Honest.Trial.Domain.mul] <;> ring

/-! ### 4. Quintic & Decic arithmetic refinement -/

private def Fits64 (x : U64) (bound : ℕ) (a : M) : Prop :=
  x.val ≤ bound ∧ (x.val : M) = a

private def cap64 : ℕ := 64 * p

private theorem fold_m31_fit {x : U64} {n : ℕ} {a : M} (hx : Fits64 x n a)
    (hn : n ≤ 6 * p * p) :
    ∃ y, fold_m31 x = Result.ok y ∧ Fits64 y (p + n / 2 ^ 31) a := by
  have hp_eq : P_U64 = 2147483647#u64 := by unfold P_U64; decide
  have hm : (x &&& P_U64).val = x.val % 2 ^ 31 := by rw [hp_eq]; exact u64_and_mask_p x
  have hs : (U64.wrapping_shr x 31#u32).val = x.val / 2 ^ 31 := u64_shr_31 x
  have hle : (x &&& P_U64).val + (U64.wrapping_shr x 31#u32).val < 2 ^ 64 := by
    rw [hm, hs]; have := hx.1; unfold p at *; omega
  let y := U64.wrapping_add (x &&& P_U64) (U64.wrapping_shr x 31#u32)
  have hy_val : y.val = x.val % 2 ^ 31 + x.val / 2 ^ 31 := by rw [u64_add_no_wrap _ _ hle, hm, hs]
  have h2pow31 : ((2 ^ 31 : ℕ) : M) = 1 := by decide
  refine ⟨y, by unfold fold_m31; simp only [bind_lift]; rfl, ?_, ?_⟩
  · rw [hy_val]; have := hx.1; have hdiv := Nat.div_le_div_right (c := 2 ^ 31) this; unfold p; omega
  · have hdiv := Nat.div_add_mod x.val (2 ^ 31)
    have hcast : ((2 ^ 31 * (x.val / 2 ^ 31) + x.val % 2 ^ 31 : ℕ) : M) = (x.val : M) := by rw [hdiv]
    rw [hy_val, Nat.cast_add, add_comm, ← hx.2]
    simpa only [Nat.cast_add, Nat.cast_mul, h2pow31, one_mul] using hcast

private theorem red1_fit {x : U64} {n : ℕ} {a : M} (hx : Fits64 x n a)
    (hn : n ≤ 2 ^ 31 * p) :
    ∃ r : M31, red1 x = Result.ok r ∧ CanonM31 r ∧ absM31 r = a := by
  have hp_eq : P_U64 = 2147483647#u64 := by unfold P_U64; decide
  have hm : (x &&& P_U64).val = x.val % 2 ^ 31 := by rw [hp_eq]; exact u64_and_mask_p x
  have hs : (U64.wrapping_shr x 31#u32).val = x.val / 2 ^ 31 := u64_shr_31 x
  have hle : (x &&& P_U64).val + (U64.wrapping_shr x 31#u32).val < 2 ^ 64 := by
    rw [hm, hs]; have := hx.1; unfold p at *; omega
  let v := U64.wrapping_add (x &&& P_U64) (U64.wrapping_shr x 31#u32)
  have hv_val : v.val = x.val % 2 ^ 31 + x.val / 2 ^ 31 := by rw [u64_add_no_wrap _ _ hle, hm, hs]
  have hv_lt : v.val < 2 * p := by
    rw [hv_val]; have := hx.1; unfold p at *; omega
  have h2pow31 : ((2 ^ 31 : ℕ) : M) = 1 := by decide
  have hv_mod : (v.val : M) = a := by
    have hdiv := Nat.div_add_mod x.val (2 ^ 31)
    have hcast : ((2 ^ 31 * (x.val / 2 ^ 31) + x.val % 2 ^ 31 : ℕ) : M) = (x.val : M) := by rw [hdiv]
    rw [hv_val, Nat.cast_add, add_comm, ← hx.2]
    simpa only [Nat.cast_add, Nat.cast_mul, h2pow31, one_mul] using hcast
  have hfold : fold_m31 x = Result.ok v := by unfold fold_m31; simp only [bind_lift]; rfl
  have hp_val : P_U64.val = p := by unfold P_U64 p; decide
  by_cases hge : v ≥ P_U64
  · have hge' : p ≤ v.val := by change P_U64.val ≤ v.val at hge; omega
    let v1 := U64.wrapping_sub v P_U64
    have hv1_val : v1.val = v.val - p := by rw [u64_sub_no_wrap _ _ (by omega), hp_val]
    let r := UScalar.cast .U32 v1
    have hr_val : r.val = v.val - p := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change v1.val < 2 ^ 32; rw [hv1_val]; unfold p at *; omega), hv1_val]
    refine ⟨r, ?_, ?_, ?_⟩
    · unfold red1; rw [hfold, bind_ok, ite_eq_left hge, bind_ok]
    · unfold CanonM31; rw [hr_val]; omega
    · unfold absM31; rw [hr_val, Nat.cast_sub hge', ZMod.natCast_self, sub_zero, hv_mod]
  · have hlt' : v.val < p := by have : ¬ P_U64.val ≤ v.val := hge; omega
    let r := UScalar.cast .U32 v
    have hr_val : r.val = v.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change v.val < 2 ^ 32; unfold p at *; omega)
    refine ⟨r, ?_, ?_, ?_⟩
    · unfold red1; rw [hfold, bind_ok, ite_eq_right hge, bind_ok]
    · unfold CanonM31; rw [hr_val]; exact hlt'
    · unfold absM31; rw [hr_val, hv_mod]

private theorem eval5_mul_raw (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : M) :
    let c5 := a1*b4 + a2*b3 + a3*b2 + a4*b1
    let c6 := a2*b4 + a3*b3 + a4*b2
    let c7 := a3*b4 + a4*b3
    let c8 := a4*b4
    eval5 (a0*b0 + 6*c5) (a0*b1 + a1*b0 + c5 + 6*c6)
      (a0*b2 + a1*b1 + a2*b0 + c6 + 6*c7)
      (a0*b3 + a1*b2 + a2*b1 + a3*b0 + c7 + 6*c8)
      (a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0 + c8) =
    eval5 a0 a1 a2 a3 a4 * eval5 b0 b1 b2 b3 b4 := by
  have h5 : (AdjoinRoot.root quintic) ^ 5 = AdjoinRoot.root quintic + 6 := by
    have hr : Polynomial.aeval (AdjoinRoot.root quintic) quintic = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    have he : Polynomial.aeval (AdjoinRoot.root quintic) quintic =
        (AdjoinRoot.root quintic) ^ 5 - AdjoinRoot.root quintic - 6 := by
      unfold quintic; simp [map_ofNat]
    rw [he] at hr
    linear_combination hr
  have h6 : (AdjoinRoot.root quintic) ^ 6 = (AdjoinRoot.root quintic) ^ 2 + 6 * AdjoinRoot.root quintic := by
    linear_combination (AdjoinRoot.root quintic) * h5
  have h7 : (AdjoinRoot.root quintic) ^ 7 = (AdjoinRoot.root quintic) ^ 3 + 6 * (AdjoinRoot.root quintic) ^ 2 := by
    linear_combination (AdjoinRoot.root quintic) ^ 2 * h5
  have h8 : (AdjoinRoot.root quintic) ^ 8 = (AdjoinRoot.root quintic) ^ 4 + 6 * (AdjoinRoot.root quintic) ^ 3 := by
    linear_combination (AdjoinRoot.root quintic) ^ 3 * h5
  simp only [eval5, map_add, map_mul, map_ofNat]
  linear_combination
    -(algebraMap M F a1 * algebraMap M F b4 + algebraMap M F a2 * algebraMap M F b3 +
      algebraMap M F a3 * algebraMap M F b2 + algebraMap M F a4 * algebraMap M F b1) * h5 -
     (algebraMap M F a2 * algebraMap M F b4 + algebraMap M F a3 * algebraMap M F b3 +
      algebraMap M F a4 * algebraMap M F b2) * h6 -
     (algebraMap M F a3 * algebraMap M F b4 + algebraMap M F a4 * algebraMap M F b3) * h7 -
     (algebraMap M F a4 * algebraMap M F b4) * h8

theorem f_mul_raw (x y : Quintic) (hx : CanonF x) (hy : CanonF y) :
    ∃ r : Array U64 5#usize, Quintic.mul_raw x y = Result.ok r ∧
      ∃ a b c d e : M,
        Fits64 (limb r 0) cap64 a ∧ Fits64 (limb r 1) cap64 b ∧
        Fits64 (limb r 2) cap64 c ∧ Fits64 (limb r 3) cap64 d ∧
        Fits64 (limb r 4) cap64 e ∧
        eval5 a b c d e = absF x * absF y := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  obtain ⟨y0, y1, y2, y3, y4⟩ := hy
  have prod_f : ∀ {u v : M31}, CanonM31 u → CanonM31 v →
      Fits64 (U64.wrapping_mul (UScalar.cast .U64 u) (UScalar.cast .U64 v)) (p * p) (absM31 u * absM31 v) := by
    intro u v hu hv
    have hu64 : (UScalar.cast .U64 u).val = u.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change u.val < 2 ^ 64; unfold CanonM31 p at hu; omega)
    have hv64 : (UScalar.cast .U64 v).val = v.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change v.val < 2 ^ 64; unfold CanonM31 p at hv; omega)
    have hlt : (UScalar.cast .U64 u).val * (UScalar.cast .U64 v).val < 2 ^ 64 := by
      rw [hu64, hv64]; unfold CanonM31 p at hu hv
      calc u.val * v.val < 2 ^ 31 * 2 ^ 31 := Nat.mul_lt_mul'' (by omega) (by omega)
        _ < 2 ^ 64 := by decide
    refine ⟨?_, ?_⟩
    · rw [u64_mul_no_wrap _ _ hlt, hu64, hv64]; exact Nat.mul_le_mul (Nat.le_of_lt hu) (Nat.le_of_lt hv)
    · rw [u64_mul_no_wrap _ _ hlt, hu64, hv64, Nat.cast_mul]; rfl
  have add_f : ∀ {u v : U64} {m n : ℕ} {a b : M}, Fits64 u m a → Fits64 v n b → m + n < 2 ^ 64 →
      Fits64 (U64.wrapping_add u v) (m + n) (a + b) := by
    intro u v m n a b hu hv hlt
    have hv' := u64_add_no_wrap u v (by have := hu.1; have := hv.1; omega)
    exact ⟨by rw [hv']; have := hu.1; have := hv.1; omega, by rw [hv', Nat.cast_add, hu.2, hv.2]⟩
  have six_f : ∀ {u : U64} {m : ℕ} {a : M}, Fits64 u m a → 6 * m < 2 ^ 64 →
      Fits64 (U64.wrapping_mul 6#u64 u) (6 * m) (6 * a) := by
    intro u m a hu hlt
    have hv' := u64_mul_no_wrap 6#u64 u (by change 6 * u.val < 2 ^ 64; have := hu.1; omega)
    exact ⟨by rw [hv']; change 6 * u.val ≤ 6 * m; have := hu.1; omega,
           by rw [hv']; change ((6 * u.val : ℕ) : M) = 6 * a; rw [Nat.cast_mul, hu.2]; rfl⟩
  have wid : ∀ {u : U64} {m n : ℕ} {a : M}, Fits64 u m a → m ≤ n → Fits64 u n a :=
    fun h hle => ⟨h.1.trans hle, h.2⟩
  obtain ⟨c5, ec5, fc5⟩ := fold_m31_fit
    (add_f (add_f (add_f (prod_f x1 y4) (prod_f x2 y3) (by unfold p; decide)) (prod_f x3 y2) (by unfold p; decide)) (prod_f x4 y1) (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨c6, ec6, fc6⟩ := fold_m31_fit
    (add_f (add_f (prod_f x2 y4) (prod_f x3 y3) (by unfold p; decide)) (prod_f x4 y2) (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨c7, ec7, fc7⟩ := fold_m31_fit
    (add_f (prod_f x3 y4) (prod_f x4 y3) (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨c8, ec8, fc8⟩ := fold_m31_fit (prod_f x4 y4) (by unfold p; decide)
  obtain ⟨t0, et0, ft0⟩ := fold_m31_fit (prod_f x0 y0) (by unfold p; decide)
  obtain ⟨t1, et1, ft1⟩ := fold_m31_fit (add_f (prod_f x0 y1) (prod_f x1 y0) (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨t2, et2, ft2⟩ := fold_m31_fit (add_f (add_f (prod_f x0 y2) (prod_f x1 y1) (by unfold p; decide)) (prod_f x2 y0) (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨t3, et3, ft3⟩ := fold_m31_fit (add_f (add_f (add_f (prod_f x0 y3) (prod_f x1 y2) (by unfold p; decide)) (prod_f x2 y1) (by unfold p; decide)) (prod_f x3 y0) (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨t4a, et4a, ft4a⟩ := fold_m31_fit (add_f (add_f (add_f (prod_f x0 y4) (prod_f x1 y3) (by unfold p; decide)) (prod_f x2 y2) (by unfold p; decide)) (prod_f x3 y1) (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨t4, et4, ft4⟩ := fold_m31_fit (add_f ft4a (prod_f x4 y0) (by unfold p; decide)) (by unfold p; decide)
  let z0 := U64.wrapping_add t0 (U64.wrapping_mul 6#u64 c5)
  let z1 := U64.wrapping_add (U64.wrapping_add t1 c5) (U64.wrapping_mul 6#u64 c6)
  let z2 := U64.wrapping_add (U64.wrapping_add t2 c6) (U64.wrapping_mul 6#u64 c7)
  let z3 := U64.wrapping_add (U64.wrapping_add t3 c7) (U64.wrapping_mul 6#u64 c8)
  let z4 := U64.wrapping_add t4 c8
  have r0 := wid (n := cap64) (add_f ft0 (six_f fc5 (by unfold p; decide)) (by unfold p; decide)) (by unfold cap64 p; decide)
  have r1 := wid (n := cap64) (add_f (add_f ft1 fc5 (by unfold p; decide)) (six_f fc6 (by unfold p; decide)) (by unfold p; decide)) (by unfold cap64 p; decide)
  have r2 := wid (n := cap64) (add_f (add_f ft2 fc6 (by unfold p; decide)) (six_f fc7 (by unfold p; decide)) (by unfold p; decide)) (by unfold cap64 p; decide)
  have r3 := wid (n := cap64) (add_f (add_f ft3 fc7 (by unfold p; decide)) (six_f fc8 (by unfold p; decide)) (by unfold p; decide)) (by unfold cap64 p; decide)
  have r4 := wid (n := cap64) (add_f ft4 fc8 (by unfold p; decide)) (by unfold cap64 p; decide)
  refine ⟨five z0 z1 z2 z3 z4, ?_, _, _, _, _, _, r0, r1, r2, r3, r4, ?_⟩
  · unfold Quintic.mul_raw
    simp only [idx0, idx1, idx2, idx3, idx4, bind_lift, bind_ok,
      ec5, ec6, ec7, ec8, et0, et1, et2, et3, et4a, et4, five, z0, z1, z2, z3, z4]
  · have h := eval5_mul_raw (absM31 (limb x 0)) (absM31 (limb x 1)) (absM31 (limb x 2))
      (absM31 (limb x 3)) (absM31 (limb x 4)) (absM31 (limb y 0)) (absM31 (limb y 1))
      (absM31 (limb y 2)) (absM31 (limb y 3)) (absM31 (limb y 4))
    dsimp only at h
    convert h using 2 <;> rfl

theorem f_mul_add (x y add : Quintic) (hx : CanonF x) (hy : CanonF y) (hadd : CanonF add) :
    ∃ z, Quintic.mul_add x y add = Result.ok z ∧ CanonF z ∧ absF z = absF x * absF y + absF add := by
  obtain ⟨r, er, a0, a1, a2, a3, a4, h0, h1, h2, h3, h4, eq⟩ := f_mul_raw x y hx hy
  obtain ⟨c0, c1, c2, c3, c4⟩ := hadd
  have step : ∀ {u : U64} {v : M31} {a : M}, Fits64 u cap64 a → CanonM31 v →
      Fits64 (U64.wrapping_add u (UScalar.cast .U64 v)) (cap64 + p) (a + absM31 v) := by
    intro u v a hu hv
    have hv64 : (UScalar.cast .U64 v).val = v.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change v.val < 2 ^ 64; unfold CanonM31 p at hv; omega)
    have hlt : u.val + (UScalar.cast .U64 v).val < 2 ^ 64 := by
      rw [hv64]; have hu1 : u.val ≤ cap64 := hu.1; have hv1 : v.val < p := hv; unfold cap64 p at *; omega
    refine ⟨by rw [u64_add_no_wrap _ _ hlt, hv64]; have hu1 : u.val ≤ cap64 := hu.1; have hv1 : v.val < p := hv; omega,
            by rw [u64_add_no_wrap _ _ hlt, hv64, Nat.cast_add, hu.2]; rfl⟩
  obtain ⟨z0, ez0, cz0, az0⟩ := red1_fit (step h0 c0) (by unfold cap64 p; decide)
  obtain ⟨z1, ez1, cz1, az1⟩ := red1_fit (step h1 c1) (by unfold cap64 p; decide)
  obtain ⟨z2, ez2, cz2, az2⟩ := red1_fit (step h2 c2) (by unfold cap64 p; decide)
  obtain ⟨z3, ez3, cz3, az3⟩ := red1_fit (step h3 c3) (by unfold cap64 p; decide)
  obtain ⟨z4, ez4, cz4, az4⟩ := red1_fit (step h4 c4) (by unfold cap64 p; decide)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨cz0, cz1, cz2, cz3, cz4⟩, ?_⟩
  · simp only [Quintic.mul_add, er, idx0, idx1, idx2, idx3, idx4, bind_lift, bind_ok,
      ez0, ez1, ez2, ez3, ez4, five]
  · rw [abs_five, az0, az1, az2, az3, az4, eval5_add, eq]; rfl

theorem f_double (x : Quintic) (hx : CanonF x) :
    ∃ z, Quintic.double x = Result.ok z ∧ CanonF z ∧ absF z = absF x + absF x :=
  f_add x x hx hx

/-- Pure 20-byte little-endian encoding of a `Quintic`. -/
def quinticBytes (x : Quintic) : Bytes :=
  le32 (limb x 0).val ++ le32 (limb x 1).val ++ le32 (limb x 2).val ++
  le32 (limb x 3).val ++ le32 (limb x 4).val

theorem quinticBytes_len (x : Quintic) : (quinticBytes x).length = 20 := by
  simp [quinticBytes, le32]

theorem f_to_le_bytes (x : Quintic) :
    ∃ out : Array U8 20#usize, Quintic.to_le_bytes x = Result.ok out ∧
      bytes out.val = quinticBytes x := by
  let a0 := core.num.U32.to_le_bytes (limb x 0)
  let a1 := core.num.U32.to_le_bytes (limb x 1)
  let a2 := core.num.U32.to_le_bytes (limb x 2)
  let a3 := core.num.U32.to_le_bytes (limb x 3)
  let a4 := core.num.U32.to_le_bytes (limb x 4)
  have ha0 : a0.val.length = 4 := a0.property
  have ha1 : a1.val.length = 4 := a1.property
  have ha2 : a2.val.length = 4 := a2.property
  have ha3 : a3.val.length = 4 := a3.property
  have ha4 : a4.val.length = 4 := a4.property
  let out0 := Array.repeat 20#usize 0#u8
  obtain ⟨s0, b0, e0, c0, r0⟩ := range_copy out0 0#usize 4#usize a0 (by decide) (by decide) (by decide)
  let out1 := b0 (Array.to_slice a0)
  obtain ⟨s1, b1, e1, c1, r1⟩ := range_copy out1 4#usize 8#usize a1 (by decide) (by decide) (by decide)
  let out2 := b1 (Array.to_slice a1)
  obtain ⟨s2, b2, e2, c2, r2⟩ := range_copy out2 8#usize 12#usize a2 (by decide) (by decide) (by decide)
  let out3 := b2 (Array.to_slice a2)
  obtain ⟨s3, b3, e3, c3, r3⟩ := range_copy out3 12#usize 16#usize a3 (by decide) (by decide) (by decide)
  let out4 := b3 (Array.to_slice a3)
  obtain ⟨s4, b4, e4, c4, r4⟩ := range_copy out4 16#usize 20#usize a4 (by decide) (by decide) (by decide)
  let out5 := b4 (Array.to_slice a4)
  have hv1 : out1.val = a0.val ++ List.replicate 16 0#u8 := by
    change (b0 (Array.to_slice a0)).val = _
    rw [r0]; simp [out0]
  have hv2 : out2.val = a0.val ++ a1.val ++ List.replicate 12 0#u8 := by
    change (b1 (Array.to_slice a1)).val = _
    rw [r1, hv1]
    have h1 : (a0.val ++ List.replicate 16 0#u8).take 4 = a0.val := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h2 : (a0.val ++ List.replicate 16 0#u8).drop 8 = List.replicate 12 0#u8 := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ha0, List.drop_replicate]
    change (a0.val ++ List.replicate 16 0#u8).take 4 ++ a1.val ++ (a0.val ++ List.replicate 16 0#u8).drop 8 = _
    rw [h1, h2]
  have hv3 : out3.val = a0.val ++ a1.val ++ a2.val ++ List.replicate 8 0#u8 := by
    change (b2 (Array.to_slice a2)).val = _
    rw [r2, hv2]
    have h8 : (a0.val ++ a1.val).length = 8 := by simp [ha0, ha1]
    have h1 : (a0.val ++ a1.val ++ List.replicate 12 0#u8).take 8 = a0.val ++ a1.val := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h2 : (a0.val ++ a1.val ++ List.replicate 12 0#u8).drop 12 = List.replicate 8 0#u8 := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, h8, List.drop_replicate]
    change (a0.val ++ a1.val ++ List.replicate 12 0#u8).take 8 ++ a2.val ++ (a0.val ++ a1.val ++ List.replicate 12 0#u8).drop 12 = _
    rw [h1, h2]
  have hv4 : out4.val = a0.val ++ a1.val ++ a2.val ++ a3.val ++ List.replicate 4 0#u8 := by
    change (b3 (Array.to_slice a3)).val = _
    rw [r3, hv3]
    have h12 : (a0.val ++ a1.val ++ a2.val).length = 12 := by simp [ha0, ha1, ha2]
    have h1 : (a0.val ++ a1.val ++ a2.val ++ List.replicate 8 0#u8).take 12 = a0.val ++ a1.val ++ a2.val := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h2 : (a0.val ++ a1.val ++ a2.val ++ List.replicate 8 0#u8).drop 16 = List.replicate 4 0#u8 := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, h12, List.drop_replicate]
    change (a0.val ++ a1.val ++ a2.val ++ List.replicate 8 0#u8).take 12 ++ a3.val ++ (a0.val ++ a1.val ++ a2.val ++ List.replicate 8 0#u8).drop 16 = _
    rw [h1, h2]
  have hv5 : out5.val = a0.val ++ a1.val ++ a2.val ++ a3.val ++ a4.val := by
    change (b4 (Array.to_slice a4)).val = _
    rw [r4, hv4]
    have h16 : (a0.val ++ a1.val ++ a2.val ++ a3.val).length = 16 := by simp [ha0, ha1, ha2, ha3]
    have h20 : (a0.val ++ a1.val ++ a2.val ++ a3.val ++ List.replicate 4 0#u8).length = 20 := by
      rw [List.length_append, h16, List.length_replicate]
    change (a0.val ++ a1.val ++ a2.val ++ a3.val ++ List.replicate 4 0#u8).take 16 ++ a4.val ++
           (a0.val ++ a1.val ++ a2.val ++ a3.val ++ List.replicate 4 0#u8).drop 20 = _
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_eq_nil_of_le (by omega), List.append_nil]
  refine ⟨out5, ?_, ?_⟩
  · unfold Quintic.to_le_bytes Quintic.write_le_bytes
    simp only [idx0, idx1, idx2, idx3, idx4, bind_lift, bind_ok]
    rw [show Array.repeat 20#usize 0#u8 = out0 from rfl, e0, prod_bind_ok]
    rw [show (core.num.U32.to_le_bytes (limb x 0)) = a0 from rfl, c0, bind_ok]
    rw [show b0 (Array.to_slice a0) = out1 from rfl, e1, prod_bind_ok]
    rw [show (core.num.U32.to_le_bytes (limb x 1)) = a1 from rfl, c1, bind_ok]
    rw [show b1 (Array.to_slice a1) = out2 from rfl, e2, prod_bind_ok]
    rw [show (core.num.U32.to_le_bytes (limb x 2)) = a2 from rfl, c2, bind_ok]
    rw [show b2 (Array.to_slice a2) = out3 from rfl, e3, prod_bind_ok]
    rw [show (core.num.U32.to_le_bytes (limb x 3)) = a3 from rfl, c3, bind_ok]
    rw [show b3 (Array.to_slice a3) = out4 from rfl, e4, prod_bind_ok]
    rw [show (core.num.U32.to_le_bytes (limb x 4)) = a4 from rfl, c4, bind_ok]
  · rw [hv5]
    simp only [bytes_append, a0, a1, a2, a3, a4, word_bytes, quinticBytes]

theorem g_zero_canon : CanonG Decic.ZERO := by
  unfold Decic.ZERO CanonG
  exact ⟨quintic_zero_canon, quintic_zero_canon⟩

theorem g_zero_abs : absG Decic.ZERO = 0 := by
  simp [absG, Decic.ZERO, quintic_zero_abs]

theorem g_one_canon : CanonG Decic.ONE := by
  unfold Decic.ONE CanonG
  refine ⟨?_, quintic_zero_canon⟩
  unfold Quintic.ONE CanonF CanonM31 p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem g_one_abs : absG Decic.ONE = 1 := by
  have h1 : absF Quintic.ONE = 1 := by
    unfold Quintic.ONE absF eval5 limb absM31; simp
  simp [absG, Decic.ONE, h1, quintic_zero_abs]

theorem g_add (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    ∃ z, Decic.add x y = Result.ok z ∧ CanonG z ∧ absG z = absG x + absG y := by
  obtain ⟨a, ea, ca, ra⟩ := f_add _ _ hx.1 hy.1
  obtain ⟨b, eb, cb, rb⟩ := f_add _ _ hx.2 hy.2
  refine ⟨{ lo := a, hi := b }, by simp [Decic.add, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG, ra, rb, map_add]; ring

theorem g_add_f (x : Decic) (y : Quintic) (hx : CanonG x) (hy : CanonF y) :
    ∃ z, Decic.add_f x y = Result.ok z ∧ CanonG z ∧ absG z = absG x + algebraMap F G (absF y) := by
  obtain ⟨a, ea, ca, ra⟩ := f_add _ _ hx.1 hy
  refine ⟨{ lo := a, hi := x.hi }, by simp [Decic.add_f, ea, bind_ok], ⟨ca, hx.2⟩, ?_⟩
  simp only [absG, ra, map_add]; ring

theorem g_sub (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    ∃ z, Decic.sub x y = Result.ok z ∧ CanonG z ∧ absG z = absG x - absG y := by
  obtain ⟨a, ea, ca, ra⟩ := f_sub _ _ hx.1 hy.1
  obtain ⟨b, eb, cb, rb⟩ := f_sub _ _ hx.2 hy.2
  refine ⟨{ lo := a, hi := b }, by simp [Decic.sub, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG, ra, rb, map_sub]; ring

theorem g_double (x : Decic) (hx : CanonG x) :
    ∃ z, Decic.double x = Result.ok z ∧ CanonG z ∧ absG z = absG x + absG x := by
  obtain ⟨a, ea, ca, ra⟩ := f_double _ hx.1
  obtain ⟨b, eb, cb, rb⟩ := f_double _ hx.2
  refine ⟨{ lo := a, hi := b }, by simp [Decic.double, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG, ra, rb, map_add]; ring

theorem g_mul_m31 (x : Decic) (y : M31) (hx : CanonG x) (hy : CanonM31 y) :
    ∃ z, Decic.mul_m31 x y = Result.ok z ∧ CanonG z ∧
      absG z = absG x * algebraMap F G (algebraMap M F (absM31 y)) := by
  obtain ⟨a, ea, ca, ra⟩ := f_mul_m31 _ _ hx.1 hy
  obtain ⟨b, eb, cb, rb⟩ := f_mul_m31 _ _ hx.2 hy
  refine ⟨{ lo := a, hi := b }, by simp [Decic.mul_m31, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG, ra, rb, map_mul]; ring

theorem g_mul_f (x : Decic) (y : Quintic) (hx : CanonG x) (hy : CanonF y) :
    ∃ z, Decic.mul_f x y = Result.ok z ∧ CanonG z ∧ absG z = absG x * algebraMap F G (absF y) := by
  obtain ⟨a, ea, ca, ra⟩ := f_mul _ _ hx.1 hy
  obtain ⟨b, eb, cb, rb⟩ := f_mul _ _ hx.2 hy
  refine ⟨{ lo := a, hi := b }, by simp [Decic.mul_f, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG, ra, rb, map_mul]; ring

theorem g_mul_f_add (x : Decic) (y : Quintic) (add : Decic)
    (hx : CanonG x) (hy : CanonF y) (hadd : CanonG add) :
    ∃ z, Decic.mul_f_add x y add = Result.ok z ∧ CanonG z ∧
      absG z = absG x * algebraMap F G (absF y) + absG add := by
  obtain ⟨a, ea, ca, ra⟩ := f_mul_add _ _ _ hx.1 hy hadd.1
  obtain ⟨b, eb, cb, rb⟩ := f_mul_add _ _ _ hx.2 hy hadd.2
  refine ⟨{ lo := a, hi := b }, by simp [Decic.mul_f_add, ea, eb, bind_ok], ⟨ca, cb⟩, ?_⟩
  simp only [absG, ra, rb, map_add, map_mul]; ring

private theorem g_root2 : (AdjoinRoot.root (quadratic F)) ^ 2 = -1 := by
  have h : Polynomial.aeval (AdjoinRoot.root (quadratic F)) (quadratic F) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
  have e : ∀ t : G, Polynomial.aeval t (quadratic F) = t ^ 2 + 1 := by
    intro t; simp only [quadratic_eq, map_add, map_pow, Polynomial.aeval_X, map_one]
  rw [e] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem g_cross_product (a b c d : F) :
    let j := algebraMap F G
    let t := AdjoinRoot.root (quadratic F)
    j (a * c - b * d) + t * j ((a + b) * (c + d) - a * c - b * d) =
      (j a + t * j b) * (j c + t * j d) := by
  simp only [map_sub, map_mul, map_add]
  linear_combination -(algebraMap F G b * algebraMap F G d) * g_root2

private theorem low_fit64 {x y : U64} {a b : M} (hx : Fits64 x cap64 a) (hy : Fits64 y cap64 b) :
    Fits64 (U64.wrapping_sub (U64.wrapping_add x 137438953408#u64) y) 274877906816 (a - b) := by
  have e : (137438953408#u64).val = cap64 := by unfold cap64 p; decide
  have hc : (cap64 : M) = 0 := by change ((64 * p : ℕ) : M) = 0; rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have h := hx.1; have h' := hy.1
  have ha := u64_add_no_wrap x 137438953408#u64 (by rw [e]; unfold cap64 p at *; omega)
  rw [e] at ha
  have hl : y.val ≤ x.val + cap64 := by omega
  rw [Fits64, u64_sub_no_wrap _ _ (by rw [ha]; exact hl), ha, Nat.cast_sub hl, Nat.cast_add,
      hx.2, hy.2, hc, add_zero]
  exact ⟨by unfold cap64 p at *; omega, rfl⟩

private theorem high_fit64 {x y z : U64} {a b c : M}
    (hx : Fits64 x cap64 a) (hy : Fits64 y cap64 b) (hz : Fits64 z cap64 c) :
    Fits64 (U64.wrapping_sub (U64.wrapping_sub (U64.wrapping_add x 274877906816#u64) y) z)
      412316860224 (a - b - c) := by
  have e : (274877906816#u64).val = 2 * cap64 := by unfold cap64 p; decide
  have hc : ((2 * cap64 : ℕ) : M) = 0 := by
    change ((2 * (64 * p) : ℕ) : M) = 0; rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, mul_zero]
  have h := hx.1; have h' := hy.1; have h'' := hz.1
  have ha := u64_add_no_wrap x 274877906816#u64 (by rw [e]; unfold cap64 p at *; omega)
  rw [e] at ha
  have hl : y.val ≤ x.val + 2 * cap64 := by omega
  have hm : z.val ≤ x.val + 2 * cap64 - y.val := by omega
  have hb := u64_sub_no_wrap (U64.wrapping_add x 274877906816#u64) y (by rw [ha]; exact hl)
  rw [ha] at hb
  rw [Fits64, u64_sub_no_wrap _ _ (by rw [hb]; exact hm), hb, Nat.cast_sub hm, Nat.cast_sub hl,
      Nat.cast_add, hx.2, hy.2, hz.2, hc, add_zero]
  exact ⟨by unfold cap64 p at *; omega, rfl⟩

theorem g_mul (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    ∃ z, Decic.mul x y = Result.ok z ∧ CanonG z ∧ absG z = absG x * absG y := by
  have hoff64 : Decic.mul.OFF64 = Result.ok 137438953408#u64 := by unfold Decic.mul.OFF64 P_U64; rfl
  have hoff128 : Decic.mul.OFF128 = Result.ok 274877906816#u64 := by unfold Decic.mul.OFF128 P_U64; rfl
  obtain ⟨u, eu, cu, ru⟩ := f_add _ _ hx.1 hx.2
  obtain ⟨v, ev, cv, rv⟩ := f_add _ _ hy.1 hy.2
  obtain ⟨l, el, a0, a1, a2, a3, a4, l0, l1, l2, l3, l4, rl⟩ := f_mul_raw _ _ hx.1 hy.1
  obtain ⟨h, eh, b0, b1, b2, b3, b4, h0, h1, h2, h3, h4, rh⟩ := f_mul_raw _ _ hx.2 hy.2
  obtain ⟨m, em, d0, d1, d2, d3, d4, m0, m1, m2, m3, m4, rm⟩ := f_mul_raw _ _ cu cv
  obtain ⟨p0, ep0, cp0, rp0⟩ := red1_fit (low_fit64 l0 h0) (by unfold p; decide)
  obtain ⟨p1, ep1, cp1, rp1⟩ := red1_fit (low_fit64 l1 h1) (by unfold p; decide)
  obtain ⟨p2, ep2, cp2, rp2⟩ := red1_fit (low_fit64 l2 h2) (by unfold p; decide)
  obtain ⟨p3, ep3, cp3, rp3⟩ := red1_fit (low_fit64 l3 h3) (by unfold p; decide)
  obtain ⟨p4, ep4, cp4, rp4⟩ := red1_fit (low_fit64 l4 h4) (by unfold p; decide)
  obtain ⟨q0, eq0, cq0, rq0⟩ := red1_fit (high_fit64 m0 l0 h0) (by unfold p; decide)
  obtain ⟨q1, eq1, cq1, rq1⟩ := red1_fit (high_fit64 m1 l1 h1) (by unfold p; decide)
  obtain ⟨q2, eq2, cq2, rq2⟩ := red1_fit (high_fit64 m2 l2 h2) (by unfold p; decide)
  obtain ⟨q3, eq3, cq3, rq3⟩ := red1_fit (high_fit64 m3 l3 h3) (by unfold p; decide)
  obtain ⟨q4, eq4, cq4, rq4⟩ := red1_fit (high_fit64 m4 l4 h4) (by unfold p; decide)
  refine ⟨{ lo := five p0 p1 p2 p3 p4, hi := five q0 q1 q2 q3 q4 }, ?_,
    ⟨⟨cp0, cp1, cp2, cp3, cp4⟩, ⟨cq0, cq1, cq2, cq3, cq4⟩⟩, ?_⟩
  · simp only [Decic.mul, el, eh, eu, ev, em, idx0, idx1, idx2, idx3, idx4, hoff64, hoff128,
      bind_lift, bind_ok, ep0, ep1, ep2, ep3, ep4, eq0, eq1, eq2, eq3, eq4, five]
  · simp only [absG, abs_five, rp0, rp1, rp2, rp3, rp4, rq0, rq1, rq2, rq3, rq4,
      eval5_sub, rl, rh, rm, ru, rv]
    exact g_cross_product _ _ _ _

theorem g_mul_add (x y add : Decic) (hx : CanonG x) (hy : CanonG y) (hadd : CanonG add) :
    ∃ z, Decic.mul_add x y add = Result.ok z ∧ CanonG z ∧ absG z = absG x * absG y + absG add := by
  have hoff64 : Decic.mul_add.OFF64 = Result.ok 137438953408#u64 := by unfold Decic.mul_add.OFF64 P_U64; rfl
  have hoff128 : Decic.mul_add.OFF128 = Result.ok 274877906816#u64 := by unfold Decic.mul_add.OFF128 P_U64; rfl
  obtain ⟨u, eu, cu, ru⟩ := f_add _ _ hx.1 hx.2
  obtain ⟨v, ev, cv, rv⟩ := f_add _ _ hy.1 hy.2
  obtain ⟨l, el, a0, a1, a2, a3, a4, l0, l1, l2, l3, l4, rl⟩ := f_mul_raw _ _ hx.1 hy.1
  obtain ⟨h, eh, b0, b1, b2, b3, b4, h0, h1, h2, h3, h4, rh⟩ := f_mul_raw _ _ hx.2 hy.2
  obtain ⟨m, em, d0, d1, d2, d3, d4, m0, m1, m2, m3, m4, rm⟩ := f_mul_raw _ _ cu cv
  obtain ⟨al0, al1, al2, al3, al4⟩ := hadd.1
  obtain ⟨ah0, ah1, ah2, ah3, ah4⟩ := hadd.2
  have add_limb : ∀ {w : U64} {bd : ℕ} {c : M} {v0 : M31},
      Fits64 w bd c → CanonM31 v0 → bd + p < 2 ^ 64 →
      Fits64 (U64.wrapping_add w (UScalar.cast .U64 v0)) (bd + p) (c + absM31 v0) := by
    intro w bd c v0 hw hv0 hlt
    have hv64 : (UScalar.cast .U64 v0).val = v0.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change v0.val < 2 ^ 64; unfold CanonM31 p at hv0; omega)
    have hnw := u64_add_no_wrap w (UScalar.cast .U64 v0) (by rw [hv64]; have := hw.1; have : v0.val < p := hv0; omega)
    exact ⟨by rw [hnw, hv64]; have := hw.1; have : v0.val < p := hv0; omega,
           by rw [hnw, hv64, Nat.cast_add, hw.2]; rfl⟩
  obtain ⟨p0, ep0, cp0, rp0⟩ := red1_fit (add_limb (low_fit64 l0 h0) al0 (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨p1, ep1, cp1, rp1⟩ := red1_fit (add_limb (low_fit64 l1 h1) al1 (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨p2, ep2, cp2, rp2⟩ := red1_fit (add_limb (low_fit64 l2 h2) al2 (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨p3, ep3, cp3, rp3⟩ := red1_fit (add_limb (low_fit64 l3 h3) al3 (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨p4, ep4, cp4, rp4⟩ := red1_fit (add_limb (low_fit64 l4 h4) al4 (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨q0, eq0, cq0, rq0⟩ := red1_fit (add_limb (high_fit64 m0 l0 h0) ah0 (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨q1, eq1, cq1, rq1⟩ := red1_fit (add_limb (high_fit64 m1 l1 h1) ah1 (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨q2, eq2, cq2, rq2⟩ := red1_fit (add_limb (high_fit64 m2 l2 h2) ah2 (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨q3, eq3, cq3, rq3⟩ := red1_fit (add_limb (high_fit64 m3 l3 h3) ah3 (by unfold p; decide)) (by unfold p; decide)
  obtain ⟨q4, eq4, cq4, rq4⟩ := red1_fit (add_limb (high_fit64 m4 l4 h4) ah4 (by unfold p; decide)) (by unfold p; decide)
  refine ⟨{ lo := five p0 p1 p2 p3 p4, hi := five q0 q1 q2 q3 q4 }, ?_,
    ⟨⟨cp0, cp1, cp2, cp3, cp4⟩, ⟨cq0, cq1, cq2, cq3, cq4⟩⟩, ?_⟩
  · simp only [Decic.mul_add, el, eh, eu, ev, em, idx0, idx1, idx2, idx3, idx4, hoff64, hoff128,
      bind_lift, bind_ok, ep0, ep1, ep2, ep3, ep4, eq0, eq1, eq2, eq3, eq4, five]
  · simp only [absG, abs_five, rp0, rp1, rp2, rp3, rp4, rq0, rq1, rq2, rq3, rq4,
      eval5_add, eval5_sub, rl, rh, rm, ru, rv, map_add]
    have hc := g_cross_product (absF x.lo) (absF x.hi) (absF y.lo) (absF y.hi)
    dsimp only at hc
    have hadd_lo : eval5 (absM31 (limb add.lo 0)) (absM31 (limb add.lo 1)) (absM31 (limb add.lo 2))
        (absM31 (limb add.lo 3)) (absM31 (limb add.lo 4)) = absF add.lo := rfl
    have hadd_hi : eval5 (absM31 (limb add.hi 0)) (absM31 (limb add.hi 1)) (absM31 (limb add.hi 2))
        (absM31 (limb add.hi 3)) (absM31 (limb add.hi 4)) = absF add.hi := rfl
    rw [hadd_lo, hadd_hi]
    linear_combination hc

/-- Pure 40-byte little-endian encoding of a `Decic`. -/
def decicBytes (x : Decic) : Bytes := quinticBytes x.lo ++ quinticBytes x.hi

theorem decicBytes_len (x : Decic) : (decicBytes x).length = 40 := by
  simp [decicBytes, quinticBytes_len]

theorem prefix_copy_gen {n m : Usize} (z : Array U8 n) (h : m.val ≤ n.val) (d : Array U8 m) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) z { «end» := m }
        = Result.ok (a, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a (Array.to_slice d) =
        Result.ok (Array.to_slice d) ∧
      (back (Array.to_slice d)).val = d.val ++ z.val.drop m.val := by
  have hz : z.val.length = n.val := z.property
  have hd : d.val.length = m.val := d.property
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    Array.to_slice, Array.from_slice, core.slice.Slice.copy_from_slice,
    Slice.len, Slice.length, List.slice, h, hz, hd]
  simp [List.setSlice!, h, hz, hd, List.take_of_length_le]

theorem g_to_le_bytes (x : Decic) :
    ∃ out : Array U8 40#usize, Decic.to_le_bytes x = Result.ok out ∧
      bytes out.val = decicBytes x := by
  obtain ⟨lo_b, hlo, blo⟩ := f_to_le_bytes x.lo
  obtain ⟨hi_b, hhi, bhi⟩ := f_to_le_bytes x.hi
  let out0 := Array.repeat 40#usize 0#u8
  obtain ⟨s0, b0, e0, c0, r0⟩ := prefix_copy_gen out0 (by decide : (20#usize).val ≤ (40#usize).val) lo_b
  let out1 := b0 (Array.to_slice lo_b)
  obtain ⟨s1, b1, e1, c1, r1⟩ := range_copy out1 20#usize 40#usize hi_b (by decide) (by decide) (by decide)
  let out2 := b1 (Array.to_slice hi_b)
  have hv1 : out1.val = lo_b.val ++ List.replicate 20 0#u8 := by
    change (b0 (Array.to_slice lo_b)).val = _
    rw [r0]; simp [out0]
  have hv2 : out2.val = lo_b.val ++ hi_b.val := by
    change (b1 (Array.to_slice hi_b)).val = _
    rw [r1, hv1]
    have h20 : lo_b.val.length = 20 := lo_b.property
    have h40 : (lo_b.val ++ List.replicate 20 0#u8).length = 40 := by simp [h20]
    change (lo_b.val ++ List.replicate 20 0#u8).take 20 ++ hi_b.val ++
           (lo_b.val ++ List.replicate 20 0#u8).drop 40 = _
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_eq_nil_of_le (by omega), List.append_nil]
  refine ⟨out2, ?_, ?_⟩
  · unfold Decic.to_le_bytes
    simp only [hlo, hhi, bind_lift, bind_ok]
    rw [show Array.repeat 40#usize 0#u8 = out0 from rfl, e0, prod_bind_ok]
    rw [c0, bind_ok, show b0 (Array.to_slice lo_b) = out1 from rfl, e1, prod_bind_ok]
    rw [c1, bind_ok]
  · rw [hv2, bytes_append, blo, bhi]; rfl

theorem encode_f_slice_refines (vals : Slice Quintic) (hlen : 20 * vals.val.length ≤ 2 ^ 30) :
    ∃ out : alloc.vec.Vec U8,
      f5w24_prover.encode_f_slice vals = Result.ok out ∧
      bytes out.val = (vals.val.map quinticBytes).flatten := by
  have hloop : ∀ (k : ℕ) (idx : ℕ) (_ : idx + k = vals.val.length) (buf : alloc.vec.Vec U8),
      buf.val.length + 20 * k ≤ 2 ^ 30 →
      ∃ out : alloc.vec.Vec U8,
        f5w24_prover.encode_f_slice_loop { slice := vals, i := idx } buf = Result.ok out ∧
        bytes out.val = bytes buf.val ++ ((vals.val.drop idx).map quinticBytes).flatten := by
    intro k; induction k with
    | zero =>
      intro idx hsum buf _
      have hge : ¬ idx < vals.val.length := by omega
      refine ⟨buf, ?_, by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
      conv_lhs => unfold f5w24_prover.encode_f_slice_loop; rw [loop]
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := vals, i := idx } =
          Result.ok (none, { slice := vals, i := idx }) := by
        simp [core.slice.iter.IteratorSliceIter.next, hge]
      have hbody : f5w24_prover.encode_f_slice_loop.body { slice := vals, i := idx } buf =
          Result.ok (ControlFlow.done buf) := by
        unfold f5w24_prover.encode_f_slice_loop.body
        rw [hnext, bind_ok]; rfl
      dsimp only
      rw [hbody, bind_ok]
    | succ k ih =>
      intro idx hsum buf hbd
      have hlt : idx < vals.val.length := by omega
      let x := vals.val[idx]'hlt
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := vals, i := idx } =
          Result.ok (some x, { slice := vals, i := idx + 1 }) := by
        simp [core.slice.iter.IteratorSliceIter.next, hlt, x]; rfl
      obtain ⟨a, ha, ba⟩ := f_to_le_bytes x
      have ha_len : (Array.to_slice a).val.length = 20 := by
        rw [Array.val_to_slice, a.property]; rfl
      obtain ⟨buf1, hbuf1, hval1⟩ := vec_extend_u8 buf (Array.to_slice a)
        (by rw [ha_len]; omega)
      have hlen1 : buf1.val.length = buf.val.length + 20 := by
        rw [hval1, List.length_append, ha_len]
      obtain ⟨out, hout, bout⟩ := ih (idx + 1) (by omega) buf1 (by omega)
      refine ⟨out, ?_, ?_⟩
      · have hbody : f5w24_prover.encode_f_slice_loop.body { slice := vals, i := idx } buf =
            Result.ok (ControlFlow.cont ({ slice := vals, i := idx + 1 }, buf1)) := by
          unfold f5w24_prover.encode_f_slice_loop.body
          rw [hnext, prod_bind_ok]
          simp only [ha, bind_ok, bind_lift, hbuf1]
        conv_lhs => unfold f5w24_prover.encode_f_slice_loop; rw [loop]
        dsimp only
        rw [hbody, bind_ok]
        exact hout
      · rw [bout, hval1, bytes_append, Array.val_to_slice, ba, List.append_assoc]
        have hdrop : vals.val.drop idx = x :: vals.val.drop (idx + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hdrop, List.map_cons, List.flatten_cons]
  have hinto : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter vals =
      Result.ok { slice := vals, i := 0 } := rfl
  obtain ⟨out, hout, bout⟩ := hloop vals.val.length 0 (by omega)
    (alloc.vec.Vec.with_capacity U8 (Usize.wrapping_mul (Slice.len vals) f5w24_format.F_BYTES))
    (by simp [alloc.vec.Vec.with_capacity]; exact hlen)
  refine ⟨out, ?_, ?_⟩
  · unfold f5w24_prover.encode_f_slice
    simp only [bind_lift, hinto, bind_ok]; exact hout
  · rw [bout]; simp [alloc.vec.Vec.with_capacity, ProverRefine2.bytes]

theorem encode_g_slice_refines (vals : Slice Decic) (hlen : 40 * vals.val.length ≤ 2 ^ 30) :
    ∃ out : alloc.vec.Vec U8,
      f5w24_prover.encode_g_slice vals = Result.ok out ∧
      bytes out.val = (vals.val.map decicBytes).flatten := by
  have hloop : ∀ (k : ℕ) (idx : ℕ) (_ : idx + k = vals.val.length) (buf : alloc.vec.Vec U8),
      buf.val.length + 40 * k ≤ 2 ^ 30 →
      ∃ out : alloc.vec.Vec U8,
        f5w24_prover.encode_g_slice_loop { slice := vals, i := idx } buf = Result.ok out ∧
        bytes out.val = bytes buf.val ++ ((vals.val.drop idx).map decicBytes).flatten := by
    intro k; induction k with
    | zero =>
      intro idx hsum buf _
      have hge : ¬ idx < vals.val.length := by omega
      refine ⟨buf, ?_, by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
      conv_lhs => unfold f5w24_prover.encode_g_slice_loop; rw [loop]
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := vals, i := idx } =
          Result.ok (none, { slice := vals, i := idx }) := by
        simp [core.slice.iter.IteratorSliceIter.next, hge]
      have hbody : f5w24_prover.encode_g_slice_loop.body { slice := vals, i := idx } buf =
          Result.ok (ControlFlow.done buf) := by
        unfold f5w24_prover.encode_g_slice_loop.body
        rw [hnext, bind_ok]; rfl
      dsimp only
      rw [hbody, bind_ok]
    | succ k ih =>
      intro idx hsum buf hbd
      have hlt : idx < vals.val.length := by omega
      let x := vals.val[idx]'hlt
      have hnext : core.slice.iter.IteratorSliceIter.next { slice := vals, i := idx } =
          Result.ok (some x, { slice := vals, i := idx + 1 }) := by
        simp [core.slice.iter.IteratorSliceIter.next, hlt, x]; rfl
      obtain ⟨a, ha, ba⟩ := g_to_le_bytes x
      have ha_len : (Array.to_slice a).val.length = 40 := by
        rw [Array.val_to_slice, a.property]; rfl
      obtain ⟨buf1, hbuf1, hval1⟩ := vec_extend_u8 buf (Array.to_slice a)
        (by rw [ha_len]; omega)
      have hlen1 : buf1.val.length = buf.val.length + 40 := by
        rw [hval1, List.length_append, ha_len]
      obtain ⟨out, hout, bout⟩ := ih (idx + 1) (by omega) buf1 (by omega)
      refine ⟨out, ?_, ?_⟩
      · have hbody : f5w24_prover.encode_g_slice_loop.body { slice := vals, i := idx } buf =
            Result.ok (ControlFlow.cont ({ slice := vals, i := idx + 1 }, buf1)) := by
          unfold f5w24_prover.encode_g_slice_loop.body
          rw [hnext, prod_bind_ok]
          simp only [ha, bind_ok, bind_lift, hbuf1]
        conv_lhs => unfold f5w24_prover.encode_g_slice_loop; rw [loop]
        dsimp only
        rw [hbody, bind_ok]
        exact hout
      · rw [bout, hval1, bytes_append, Array.val_to_slice, ba, List.append_assoc]
        have hdrop : vals.val.drop idx = x :: vals.val.drop (idx + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hdrop, List.map_cons, List.flatten_cons]
  have hinto : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter vals =
      Result.ok { slice := vals, i := 0 } := rfl
  obtain ⟨out, hout, bout⟩ := hloop vals.val.length 0 (by omega)
    (alloc.vec.Vec.with_capacity U8 (Usize.wrapping_mul (Slice.len vals) 40#usize))
    (by simp [alloc.vec.Vec.with_capacity]; exact hlen)
  refine ⟨out, ?_, ?_⟩
  · unfold f5w24_prover.encode_g_slice
    simp only [bind_lift, hinto, bind_ok]; exact hout
  · rw [bout]; simp [alloc.vec.Vec.with_capacity, ProverRefine2.bytes]

/-! ### 5. Exact-value refinement of `SharedLoPoints.new` -/

theorem bitRev32_shr11_eq (lo : ℕ) (hlo : lo < 2048) :
    bitRev32 lo / 2 ^ 11 = V2.ZK3.Honest.Trial.Domain.rev 11 lo * 1024 := by
  unfold bitRev32
  have hsplit : (32 : ℕ) = 11 + 21 := by decide
  rw [hsplit, V2.ZK3.Honest.Trial.Domain.revAdd 11 21 lo]
  have hdiv0 : lo / 2 ^ 11 = 0 := Nat.div_eq_of_lt hlo
  have hrev0 : V2.ZK3.Honest.Trial.Domain.rev 21 0 = 0 := by decide
  rw [hdiv0, hrev0, add_zero]
  have hpow : (2 ^ 21 : ℕ) = 1024 * 2 ^ 11 := by decide
  rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]

theorem shared_lo_points_exact (hrev : U32ReverseBitsExactSpec) (len : Usize) (hlen : len.val ≤ 2048) :
    ∃ s : f5w24_prover.SharedLoPoints,
      f5w24_prover.SharedLoPoints.new len = Result.ok (core.result.Result.Ok s) ∧
      s.len = len ∧
      ∃ hlen_pts : s.lo_pts.val.length = len.val,
      ∀ (i : ℕ) (hi : i < len.val),
        let c := s.lo_pts.val[i]'(by rw [hlen_pts]; exact hi)
        CanonCM31 c ∧
        absCM31 c = V2.ZK3.Honest.Trial.Domain.power (128 + 512 * (V2.ZK3.Honest.Trial.Domain.rev 11 i * 1024)) := by
  let g : CM31 := { a := 2#u32, b := 1268011823#u32 }
  have hg_c : CanonCM31 g := ⟨by unfold CanonM31 p; decide, by unfold CanonM31 p; decide⟩
  have hg_a : absCM31 g = V2.ZK3.Honest.Trial.Domain.g := by
    unfold absCM31 V2.ZK3.Honest.Trial.Domain.g absM31 g; rfl
  have hloop : ∀ (k : ℕ) (lo : Usize) (_ : lo.val + k = len.val) (acc : alloc.vec.Vec CM31)
      (hlen_acc : acc.val.length = lo.val),
      (∀ (i : ℕ) (hi : i < lo.val),
        let c := acc.val[i]'(by rw [hlen_acc]; exact hi)
        CanonCM31 c ∧ absCM31 c = V2.ZK3.Honest.Trial.Domain.power (128 + 512 * (V2.ZK3.Honest.Trial.Domain.rev 11 i * 1024))) →
      ∃ out : alloc.vec.Vec CM31,
        f5w24_prover.SharedLoPoints.new_loop { start := lo, «end» := len } g acc = Result.ok out ∧
        ∃ hout_len : out.val.length = len.val,
        ∀ (i : ℕ) (hi : i < len.val),
          let c := out.val[i]'(by rw [hout_len]; exact hi)
          CanonCM31 c ∧ absCM31 c = V2.ZK3.Honest.Trial.Domain.power (128 + 512 * (V2.ZK3.Honest.Trial.Domain.rev 11 i * 1024)) := by
    intro k; induction k with
    | zero =>
      intro lo hsum acc hlen_acc hinv
      have hlo_eq : lo = len := UScalar.val_eq_imp _ _ (by omega)
      subst hlo_eq
      refine ⟨acc, ?_, hlen_acc, hinv⟩
      have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize
          { start := lo, «end» := lo } = Result.ok (none, { start := lo, «end» := lo }) := by
        unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
          core.cmp.PartialOrdUsize; dsimp only
        have : liftFun2 core.cmp.impls.PartialOrdUsize.lt lo lo = Result.ok false := by
          simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
        rw [this, bind_ok]; simp
      have hbody : f5w24_prover.SharedLoPoints.new_loop.body g { start := lo, «end» := lo } acc =
          Result.ok (ControlFlow.done acc) := by
        unfold f5w24_prover.SharedLoPoints.new_loop.body
        rw [hnext, bind_ok]; rfl
      conv_lhs => unfold f5w24_prover.SharedLoPoints.new_loop; rw [loop]
      dsimp only
      rw [hbody, bind_ok]
    | succ k ih =>
      intro lo hsum acc hlen_acc hinv
      have hlo_lt : lo.val < len.val := by omega
      have hlo_2048 : lo.val < 2048 := by omega
      let lo1 : Usize := UScalar.ofNatCore (lo.val + 1) (usize_lt_pow_big (lo.val + 1) (by omega))
      have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize
          { start := lo, «end» := len } = Result.ok (some lo, { start := lo1, «end» := len }) := by
        unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
          core.cmp.PartialOrdUsize core.clone.CloneUsize; dsimp only
        have hlt : liftFun2 core.cmp.impls.PartialOrdUsize.lt lo len = Result.ok true := by
          simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hlo_lt]
        have hcl : liftFun1 core.clone.impls.CloneUsize.clone lo = Result.ok lo := rfl
        have hfc : core.iter.range.UScalarStep.forward_checked lo 1#usize = Result.ok (some lo1) := by
          unfold core.iter.range.UScalarStep.forward_checked
          have hltm : lo.val + 1 ≤ UScalar.max .Usize := by
            rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.max, h] <;> omega
          simp [hltm]; rfl
        rw [hlt, bind_ok]; simp only [↓reduceIte]; rw [hcl, bind_ok, hfc, bind_ok]
      let u_lo := UScalar.cast .U32 lo
      have hu_lo : u_lo.val = lo.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change lo.val < 2 ^ 32; omega)
      have hrb := hrev u_lo
      let rb_u32 : U32 := UScalar.ofNatCore (bitRev32 u_lo.val) (bitRev32_lt u_lo.val)
      let rb_u64 := UScalar.cast .U64 rb_u32
      have hrb64 : rb_u64.val = bitRev32 lo.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
          change bitRev32 u_lo.val < 2 ^ 64; exact (bitRev32_lt _).trans (by decide))]
        change bitRev32 u_lo.val = _; rw [hu_lo]
      let r_u64 := U64.wrapping_shr rb_u64 11#u32
      have hr64 : r_u64.val = V2.ZK3.Honest.Trial.Domain.rev 11 lo.val * 1024 := by
        rw [u64_shr_val _ 11#u32 (by decide), Nat.shiftRight_eq_div_pow, hrb64]
        exact bitRev32_shr11_eq lo.val hlo_2048
      have hr_lt : r_u64.val < 2 ^ 21 := by
        rw [hr64]; have := domain_rev_lt 11 lo.val; omega
      let mul512 := U64.wrapping_mul 512#u64 r_u64
      have hmul512 : mul512.val = 512 * (V2.ZK3.Honest.Trial.Domain.rev 11 lo.val * 1024) := by
        rw [u64_mul_no_wrap _ _ (by change 512 * r_u64.val < 2 ^ 64; omega), hr64]; rfl
      let exp64 := U64.wrapping_add 128#u64 mul512
      have hexp64 : exp64.val = 128 + 512 * (V2.ZK3.Honest.Trial.Domain.rev 11 lo.val * 1024) := by
        rw [u64_add_no_wrap _ _ (by change 128 + mul512.val < 2 ^ 64; rw [hmul512]; omega), hmul512]; rfl
      obtain ⟨c, hc_eq, hc_c, hc_a⟩ := cm31_pow_refines g hg_c exp64
      rw [hg_a, ptPow_g_eq_power, hexp64] at hc_a
      have hpush_lt : acc.val.length < Usize.max := by
        have := usize_max_ge_big (2 ^ 30) le_rfl; omega
      let acc1 := alloc.vec.Vec.from (acc.val ++ [c]) (by simp; omega)
      have hpush : alloc.vec.Vec.push acc c = Result.ok acc1 := by
        unfold alloc.vec.Vec.push; simp [show acc.length < Usize.max from hpush_lt]; rfl
      have hacc1_len : acc1.val.length = lo1.val := by
        simp [acc1, lo1, hlen_acc]
      have hacc1_inv : ∀ (j : ℕ) (hj : j < lo1.val),
          let d := acc1.val[j]'(by rw [hacc1_len]; exact hj)
          CanonCM31 d ∧ absCM31 d = V2.ZK3.Honest.Trial.Domain.power (128 + 512 * (V2.ZK3.Honest.Trial.Domain.rev 11 j * 1024)) := by
        intro j hj
        have hj' : j < lo.val + 1 := hj
        by_cases hlt : j < lo.val
        · have helem : acc1.val[j]'(by rw [hacc1_len]; exact hj) = acc.val[j]'(by rw [hlen_acc]; exact hlt) := by
            simp only [acc1, alloc.vec.Vec.from_val]
            rw [List.getElem_append_left (by rw [hlen_acc]; exact hlt)]
          dsimp only; rw [helem]; exact hinv j hlt
        · have hjeq : j = lo.val := by omega
          subst hjeq
          have helem : acc1.val[lo.val]'(by rw [hacc1_len]; exact hj) = c := by
            simp only [acc1, alloc.vec.Vec.from_val]
            rw [List.getElem_append_right (by rw [hlen_acc])]
            simp [hlen_acc]
          dsimp only; rw [helem]; exact ⟨hc_c, hc_a⟩
      obtain ⟨out, hout, hout_len, hout_inv⟩ := ih lo1 (by change lo.val + 1 + k = len.val; omega) acc1 hacc1_len hacc1_inv
      refine ⟨out, ?_, hout_len, hout_inv⟩
      have hbody : f5w24_prover.SharedLoPoints.new_loop.body g { start := lo, «end» := len } acc =
          Result.ok (ControlFlow.cont ({ start := lo1, «end» := len }, acc1)) := by
        unfold f5w24_prover.SharedLoPoints.new_loop.body
        rw [hnext, prod_bind_ok]
        simp only [bind_lift]
        rw [show UScalar.cast .U32 lo = u_lo from rfl, hrb, bind_ok]
        rw [show U64.wrapping_add 128#u64 (U64.wrapping_mul 512#u64 (U64.wrapping_shr (UScalar.cast .U64 rb_u32) 11#u32)) = exp64 from rfl]
        rw [hc_eq, bind_ok, hpush, bind_ok]
      conv_lhs => unfold f5w24_prover.SharedLoPoints.new_loop; rw [loop]
      dsimp only
      rw [hbody, bind_ok]
      exact hout
  obtain ⟨out, hout, hout_len, hout_inv⟩ := hloop len.val 0#usize (by change 0 + len.val = len.val; omega)
    (alloc.vec.Vec.with_capacity CM31 len) rfl (fun _ hi => by change _ < 0 at hi; omega)
  refine ⟨{ len, lo_pts := out }, ?_, rfl, hout_len, hout_inv⟩
  unfold f5w24_prover.SharedLoPoints.new
  have hgn : CM31.new 2#u32 1268011823#u32 = Result.ok g := rfl
  simp only [hgn, hout, bind_ok]

#print axioms u32ReverseBitsSpec_of_exact
#print axioms heap_filled_ok
#print axioms reduce_u64_refines
#print axioms m31_mul_refines
#print axioms cm31_mul_refines
#print axioms cm31_square_refines
#print axioms cm31_pow_refines
#print axioms f_mul_raw
#print axioms f_mul_add
#print axioms f_to_le_bytes
#print axioms g_add
#print axioms g_sub
#print axioms g_mul_f
#print axioms g_mul_f_add
#print axioms g_mul
#print axioms g_mul_add
#print axioms g_to_le_bytes
#print axioms encode_f_slice_refines
#print axioms encode_g_slice_refines
#print axioms shared_lo_points_exact

end
end V2.ProverRefine4
