import AspisV2ProverPin8.Funs
import Sound.Quintic
import P10.Merkle
import Priv.P8.Derivation
import Priv.P7.Balance
import Priv.P6.Words
import Sha256

namespace V2.ProverRefine2.NK
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.Sound
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic AspisV2ProverPin8.aspis_core.field AspisV2ProverPin8.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic AspisV2ProverPin8.aspis_core.field.decic
open V2.Sound.RO V2.Sound.RO.Exchange
noncomputable section

/-! ## Basic byte, word, and digest bridges -/

def keyBytes (parts : Slice (Slice U8)) : Bytes :=
  parts.val.flatMap fun s => bytes s.val

def value (d : Block) : Digest := digest (bytes d.val) 0

theorem octets_value (d : Block) : octets (value d) = bytes d.val := by
  have len : (bytes d.val).length = 32 := by simp [bytes]
  simp only [octets, value, digest, Equiv.symm_apply_apply]
  apply List.ext_getElem
  · rw [List.length_ofFn, len]
  intro i h1 h2
  rw [List.getElem_ofFn]
  simp [List.getElem?_eq_getElem h2]

theorem bind_lift {α β : Type} (x : α) (f : α → Result β) :
    Aeneas.Std.bind (Aeneas.Std.lift x) f = f x := by
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]

theorem key_one (a : Slice U8) :
    keyBytes (Array.to_slice (Array.make 1#usize [a])) = bytes a.val := by
  simp [keyBytes]

theorem key_two (a b : Slice U8) :
    keyBytes (Array.to_slice (Array.make 2#usize [a, b])) = bytes a.val ++ bytes b.val := by
  simp [keyBytes]

theorem key_three (a b c : Slice U8) :
    keyBytes (Array.to_slice (Array.make 3#usize [a, b, c])) =
      bytes a.val ++ bytes b.val ++ bytes c.val := by
  simp [keyBytes, List.append_assoc]

theorem key_four (a b c d : Slice U8) :
    keyBytes (Array.to_slice (Array.make 4#usize [a, b, c, d])) =
      bytes a.val ++ bytes b.val ++ bytes c.val ++ bytes d.val := by
  simp [keyBytes, List.append_assoc]

/-! ## Little-endian 32-bit and 64-bit codecs -/

private theorem fromLEBytes_cons_nat (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat =
      b.toNat + 256 * (BitVec.fromLEBytes bs).toNat := by
  rw [BitVec.fromLEBytes, BitVec.or_comm,
    ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  have hw : 8 * (b :: bs).length = 8 * bs.length + 8 := by simp [Nat.mul_add]
  have hb := (BitVec.fromLEBytes bs ++ b).isLt
  rw [BitVec.toNat_setWidth, hw, Nat.mod_eq_of_lt hb,
    BitVec.toNat_append_eq_mul_add]
  simp only [Nat.reducePow]
  omega

theorem codec_u32_from_le_bytes (a : Array U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = Payload.word (bytes a.val) 0 := by
  have hl : a.val.length = 4 := by have := a.property; scalar_tac
  obtain ⟨b0, b1, b2, b3, hs⟩ := List.length_eq_four.mp hl
  have ha : a = Array.from [b0, b1, b2, b3] (by scalar_tac) := by
    apply Aeneas.Std.Array.ext
    simpa using hs
  subst a
  change ((BitVec.fromLEBytes ([b0, b1, b2, b3].map U8.bv)).cast (by simp)).toNat = _
  rw [BitVec.toNat_cast]
  dsimp only [List.map]
  rw [fromLEBytes_cons_nat, fromLEBytes_cons_nat, fromLEBytes_cons_nat, fromLEBytes_cons_nat]
  have e : ∀ a b c d, Payload.word (bytes [a, b, c, d]) 0 =
      a.val + 256 * b.val + 65536 * c.val + 16777216 * d.val := by
    intro a b c d
    simp [Payload.word, bytes, byte_val]
  rw [Array.from_val, e]
  change b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val + 256 * 0))) =
    b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * b3.val
  omega

theorem codec_u32_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  apply UScalar.val_eq_imp
  change ((BitVec.fromLEBytes
    ((core.num.U32.to_le_bytes x).val.map U8.bv)).cast (by simp)).toNat = x.val
  rw [BitVec.toNat_cast]
  unfold core.num.U32.to_le_bytes
  rw [Aeneas.Std.Array.from_val]
  have hm : ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv) = x.bv.toLEBytes := by
    simp only [List.map_map]
    exact List.map_id _
  change (BitVec.fromLEBytes ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv)).toNat = x.val
  rw [hm, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]
  exact U32.bv_toNat x

theorem le_bytes_word (l : Bytes) (len : l.length = 4) :
    le32 (Payload.word l 0) = l := by
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp len
  have ha := UInt8.toNat_lt a
  have hb := UInt8.toNat_lt b
  have hc := UInt8.toNat_lt c
  have hd := UInt8.toNat_lt d
  simp only [le32, Payload.word, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Nat.zero_add, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> rw [nat8] <;> omega

theorem word_bytes (x : U32) : bytes (core.num.U32.to_le_bytes x).val = le32 x.val := by
  have e := codec_u32_from_le_bytes (core.num.U32.to_le_bytes x)
  rw [codec_u32_roundtrip] at e
  exact (le_bytes_word _ (by simp [bytes])).symm.trans (congrArg le32 e.symm)

def le64 (n : ℕ) : Bytes := le32 n ++ le32 (n / 2^32)

theorem codec_u64_from_le_bytes (a : Array U8 8#usize) :
    (core.num.U64.from_le_bytes a).val =
      Payload.word (bytes a.val) 0 + 2^32 * Payload.word (bytes a.val) 4 := by
  have hl : a.val.length = 8 := by have := a.property; scalar_tac
  match h : a.val with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    have ha : a = Array.from [b0, b1, b2, b3, b4, b5, b6, b7] (by scalar_tac) := by
      apply Aeneas.Std.Array.ext
      simpa using h
    subst a
    change ((BitVec.fromLEBytes ([b0, b1, b2, b3, b4, b5, b6, b7].map U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast]
    dsimp only [List.map]
    repeat rw [fromLEBytes_cons_nat]
    have e : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : U8,
        Payload.word (bytes [b0, b1, b2, b3, b4, b5, b6, b7]) 0 +
        2^32 * Payload.word (bytes [b0, b1, b2, b3, b4, b5, b6, b7]) 4 =
        b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val + 256 *
          (b4.val + 256 * (b5.val + 256 * (b6.val + 256 * b7.val)))))) := by
      intro b0 b1 b2 b3 b4 b5 b6 b7
      simp only [Payload.word, bytes, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, byte_val]
      ring
    rw [e]
    change b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val + 256 *
      (b4.val + 256 * (b5.val + 256 * (b6.val + 256 * (b7.val + 256 * 0))))))) = _
    ring
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | [_,_,_,_,_,_,_]
  | _::_::_::_::_::_::_::_::_::_ => simp [h] at hl

theorem codec_u64_roundtrip (x : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
  apply UScalar.val_eq_imp
  change ((BitVec.fromLEBytes
    ((core.num.U64.to_le_bytes x).val.map U8.bv)).cast (by simp)).toNat = x.val
  rw [BitVec.toNat_cast]
  unfold core.num.U64.to_le_bytes
  rw [Aeneas.Std.Array.from_val]
  have hm : ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv) = x.bv.toLEBytes := by
    simp only [List.map_map]
    exact List.map_id _
  change (BitVec.fromLEBytes ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv)).toNat = x.val
  rw [hm, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]
  exact U64.bv_toNat x

theorem u64_word_bytes (x : U64) : bytes (core.num.U64.to_le_bytes x).val = le64 x.val := by
  have e := codec_u64_from_le_bytes (core.num.U64.to_le_bytes x)
  rw [codec_u64_roundtrip] at e
  have hl : (bytes (core.num.U64.to_le_bytes x).val).length = 8 := by simp [bytes]
  match h : bytes (core.num.U64.to_le_bytes x).val with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    rw [h] at e
    have h0 := UInt8.toNat_lt b0; have h1 := UInt8.toNat_lt b1
    have h2 := UInt8.toNat_lt b2; have h3 := UInt8.toNat_lt b3
    have h4 := UInt8.toNat_lt b4; have h5 := UInt8.toNat_lt b5
    have h6 := UInt8.toNat_lt b6; have h7 := UInt8.toNat_lt b7
    have ew : x.val = (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) +
        2^32 * (b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat) := by
      simpa [Payload.word] using e
    simp only [le64, le32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> rw [nat8] <;> omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | [_,_,_,_,_,_,_]
  | _::_::_::_::_::_::_::_::_::_ => simp [h] at hl

/-! ## Canonical M31, Quintic (F), and Decic (G) abstractions -/

def CanonM31 (x : U32) : Prop := x.val < p
def absM31 (x : U32) : M := x.val

theorem emitted_P_val : aspis_core.field.P.val = p := by
  unfold aspis_core.field.P; decide

theorem emitted_P_U32_val : P_U32.val = p := by
  unfold P_U32; decide

theorem u32_add_no_wrap (x y : U32) (h : x.val + y.val < 4294967296) :
    (U32.wrapping_add x y).val = x.val + y.val := by
  rw [U32.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

theorem u32_sub_no_wrap (x y : U32) (h : y.val ≤ x.val) :
    (U32.wrapping_sub x y).val = x.val - y.val := by
  rw [U32.wrapping_sub_val_eq, UScalar.size_def]
  change (x.val + (4294967296 - y.val)) % 4294967296 = x.val - y.val
  have hx := U32.le_max x
  have hy := U32.le_max y
  have he : x.val + (4294967296 - y.val) = (x.val - y.val) + 4294967296 := by omega
  rw [he, Nat.add_mod]
  have hb : x.val - y.val < 4294967296 := by omega
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hb]

theorem m31_add_refines (x y : M31) (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, M31.add x y = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x + absM31 y := by
  unfold CanonM31 at hx hy
  have hv : (U32.wrapping_add x y).val = x.val + y.val := u32_add_no_wrap x y (by
    simp only [p, Nat.reducePow, Nat.reduceSub] at *; omega)
  refine ⟨if U32.wrapping_add x y ≥ aspis_core.field.P
      then U32.wrapping_sub (U32.wrapping_add x y) aspis_core.field.P
      else U32.wrapping_add x y, ?_, ?_, ?_⟩
  · simp only [M31.add, bind_lift]; split_ifs <;> rfl
  · split_ifs with h
    · have hsub := u32_sub_no_wrap (U32.wrapping_add x y) aspis_core.field.P h
      unfold CanonM31
      rw [hsub, hv, emitted_P_val]
      omega
    · unfold CanonM31
      have hlt : ¬ p ≤ (U32.wrapping_add x y).val := by
        change ¬ aspis_core.field.P.val ≤ _ at h
        rwa [emitted_P_val] at h
      omega
  · split_ifs with h
    · have hsub := u32_sub_no_wrap (U32.wrapping_add x y) aspis_core.field.P h
      have hge : p ≤ x.val + y.val := by
        change aspis_core.field.P.val ≤ _ at h
        rwa [emitted_P_val, hv] at h
      unfold absM31
      rw [hsub, hv, emitted_P_val, Nat.cast_sub hge, ZMod.natCast_self, sub_zero, Nat.cast_add]
    · unfold absM31
      rw [hv, Nat.cast_add]

theorem m31_sub_refines (x y : M31) (hx : CanonM31 x) (hy : CanonM31 y) :
    ∃ z, M31.sub x y = Result.ok z ∧ CanonM31 z ∧ absM31 z = absM31 x - absM31 y := by
  unfold CanonM31 at hx hy
  have hp : p = 2147483647 := rfl
  have h1 : (U32.wrapping_add x aspis_core.field.P).val = x.val + p := by
    rw [u32_add_no_wrap, emitted_P_val]; rw [emitted_P_val]; omega
  have h2 : (U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y).val = x.val + p - y.val := by
    rw [u32_sub_no_wrap, h1]; rw [h1]; omega
  let d := U32.wrapping_sub (U32.wrapping_add x aspis_core.field.P) y
  refine ⟨if d ≥ aspis_core.field.P then U32.wrapping_sub d aspis_core.field.P else d, ?_, ?_, ?_⟩
  · simp only [M31.sub, bind_lift, d]; split_ifs <;> rfl
  · split_ifs with h
    · unfold CanonM31
      rw [u32_sub_no_wrap d aspis_core.field.P h, emitted_P_val]
      rw [show d.val = x.val + p - y.val from h2]; omega
    · unfold CanonM31
      have hlt : ¬ p ≤ d.val := by
        change ¬ aspis_core.field.P.val ≤ d.val at h
        rwa [emitted_P_val] at h
      omega
  · have hcast : (d.val : M) = (x.val : M) - (y.val : M) := by
      rw [show d.val = x.val + p - y.val from h2, Nat.cast_sub (by omega), Nat.cast_add,
        ZMod.natCast_self, add_zero]
    split_ifs with h
    · unfold absM31
      have hge : p ≤ d.val := by
        change aspis_core.field.P.val ≤ d.val at h; rwa [emitted_P_val] at h
      rw [u32_sub_no_wrap d aspis_core.field.P h, emitted_P_val, Nat.cast_sub hge,
        ZMod.natCast_self, sub_zero, hcast]
    · exact hcast

def limb {α : Type} [Inhabited α] (x : Array α 5#usize) (i : ℕ) : α :=
  x.val[i]?.getD default

def CanonF (x : Quintic) : Prop :=
  CanonM31 (limb x 0) ∧ CanonM31 (limb x 1) ∧ CanonM31 (limb x 2) ∧
  CanonM31 (limb x 3) ∧ CanonM31 (limb x 4)

def eval5 (a b c d e : M) : F :=
  let t := AdjoinRoot.root V2.Sound.quintic
  let j := algebraMap M F
  j a + j b * t + j c * t^2 + j d * t^3 + j e * t^4

def absF (x : Quintic) : F :=
  eval5 (absM31 (limb x 0)) (absM31 (limb x 1)) (absM31 (limb x 2))
    (absM31 (limb x 3)) (absM31 (limb x 4))

def CanonG (x : Decic) : Prop := CanonF x.lo ∧ CanonF x.hi

def absG (x : Decic) : G :=
  algebraMap F G (absF x.lo) + AdjoinRoot.root (quadratic F) * algebraMap F G (absF x.hi)

theorem quintic_zero_canon : CanonF Quintic.ZERO := by
  unfold CanonF Quintic.ZERO CanonM31 limb
  decide

theorem quintic_zero_abs : absF Quintic.ZERO = 0 := by
  unfold absF eval5 Quintic.ZERO absM31 limb
  simp [Array.repeat_val]

theorem eval5_add (a b c d e f g h i j : M) :
    eval5 (a + f) (b + g) (c + h) (d + i) (e + j) = eval5 a b c d e + eval5 f g h i j := by
  simp only [eval5, map_add]; ring

theorem eval5_sub (a b c d e f g h i j : M) :
    eval5 (a - f) (b - g) (c - h) (d - i) (e - j) = eval5 a b c d e - eval5 f g h i j := by
  simp only [eval5, map_sub]; ring

/-! ## Prover Digest32 and FIPS 180-4 Single-Oracle interfaces -/

/-- Specification of a generic `Digest32` instance against a byte-level oracle `O`. -/
def DigestSpec {H : Type} (inst : aspis_core.digest.Digest32 H) (hash : H)
    (O : Bytes → Block) : Prop :=
  (∀ parts, inst.digest hash parts = Result.ok (O (keyBytes parts))) ∧
  (∀ parts out, inst.digest_into hash parts out = Result.ok (O (keyBytes parts)))

/-- Specification of the external host slice-hashing primitive `aspis_prover.host_hashv`. -/
def HostOracle (O : Bytes → Block) : Prop :=
  ∀ parts, aspis_prover.host_hashv parts = Result.ok (O (keyBytes parts))

/-- Specification of the host fallback `speed_kernels.sha256_fast.sha256` extracted in
`AspisV2Prover/Funs.lean` (wrapping `sha2::Sha256::digest`; does NOT cover the browser
WASM SIMD128 kernel `speed_kernels.rs:522-1096`). -/
def FastOracle (O : Bytes → Block) : Prop :=
  ∀ input : Slice U8, speed_kernels.sha256_fast.sha256 input = Result.ok (O (bytes input.val))

/-- Host single-oracle FIPS 180-4 SHA-256 specification: both `aspis_prover.host_hashv`
and the extracted host fallback `speed_kernels.sha256_fast.sha256` implement the exact
FIPS 180-4 SHA-256 function `sha256Real` (ruling out degenerate oracles such as
`constZeroOracle`). -/
structure SingleOracle (O : Bytes → Block) : Prop where
  host : HostOracle O
  fast : FastOracle O
  isSha256 : O = sha256Real

/-- Constant-zero oracle is rejected by `SingleOracle`. -/
theorem singleOracle_not_constZero :
    ¬ SingleOracle (fun _ => Array.repeat 32#usize 0#u8) := by
  intro hS
  have h0 : (Array.repeat 32#usize 0#u8 : Block) = sha256Real [] := congrFun hS.isSha256 []
  exact sha256Real_empty_ne_zero h0.symm

theorem host_digest_spec {O : Bytes → Block} (h : HostOracle O) :
    DigestSpec f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () O := by
  refine ⟨fun parts => h parts, fun parts out => ?_⟩
  change aspis_core.digest.Digest32.digest_into.default
    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () parts out = _
  simp only [aspis_core.digest.Digest32.digest_into.default]
  exact h parts

/-- A concrete, axiom-free `Digest32` instance wrapping any pure Lean function `O : Bytes → Block`.
Used for non-vacuity instantiation on real V2 data without assuming external axioms. -/
def pureDigest32 (O : Bytes → Block) : aspis_core.digest.Digest32 Unit :=
  { coremarkerCopyInst := { cloneInst := { clone := fun _ => Result.ok () } }
    digest := fun _ parts => Result.ok (O (keyBytes parts))
    digest_into := fun _ parts _ => Result.ok (O (keyBytes parts)) }

theorem pureDigest32_spec (O : Bytes → Block) :
    DigestSpec (pureDigest32 O) () O :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-! ## Array/slice mutation helpers -/

theorem prefix_copy {n : Usize} (z : Array U8 n) (h : 32 ≤ n.val) (d : Block) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) z {«end» := 32#usize}
        = Result.ok (a, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a (Array.to_slice d) =
        Result.ok (Array.to_slice d) ∧
      (back (Array.to_slice d)).val = d.val ++ z.val.drop 32 := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    Array.to_slice, Array.from_slice, core.slice.Slice.copy_from_slice,
    Slice.len, Slice.length, List.slice, h]
  simp [List.setSlice!, h, List.take_of_length_le]

theorem set_byte {n : Usize} (x : Array U8 n) (i : Usize) (b : U8)
    (h : i.val < n.val) :
    ∃ y, Array.update x i b = Result.ok y ∧ y.val = x.val.set i.val b := by
  have hi : i.val < x.val.length := by rw [x.property]; exact h
  simp [Array.update, List.getElem?_eq_getElem hi]

theorem range_copy {n m : Usize} (z : Array U8 n) (lo hi : Usize) (src : Array U8 m)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ n.val) (hlen : hi.val - lo.val = m.val) :
    ∃ a back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) z {start := lo, «end» := hi}
        = Result.ok (a, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a (Array.to_slice src) =
        Result.ok (Array.to_slice src) ∧
      (back (Array.to_slice src)).val = z.val.take lo.val ++ src.val ++ z.val.drop hi.val := by
  have hz : z.val.length = n.val := z.property
  have hs : src.val.length = m.val := src.property
  have hle : m.val ≤ n.val - lo.val := by omega
  have heq : lo.val + m.val = hi.val := by omega
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice, Array.from_slice, core.slice.Slice.copy_from_slice,
    Slice.len, Slice.length, List.slice, hlo, hhi, hlen, hz, hs]
  simp [List.setSlice!, hz, hs, List.append_assoc, hle, heq]

theorem slice_range_try_from {n m : Usize} (x : Array U8 n) (lo hi : Usize)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ n.val) (hlen : hi.val - lo.val = m.val) :
    ∃ a : Array U8 m,
      (do
        let s ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice U8)) x {start := lo, «end» := hi}
        let r ← core.array.TryFromArrayCopySlice.try_from m core.marker.CopyU8 s
        core.result.Result.unwrap core.fmt.DebugTryFromSliceError r) = Result.ok a ∧
      a.val = (x.val.drop lo.val).take m.val := by
  have hx : x.val.length = n.val := x.property
  have hle : m.val ≤ n.val - lo.val := by omega
  have hlen' : ((x.val.drop lo.val).take m.val).length = m.val := by
    rw [List.length_take, List.length_drop, hx]; omega
  refine ⟨Array.from ((x.val.drop lo.val).take m.val) hlen', ?_, by simp⟩
  simp [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.array.TryFromArrayCopySlice.try_from, core.result.Result.unwrap,
    Array.to_slice, Slice.length, List.slice, hlo, hhi, hlen, hx, hle]

#print axioms octets_value
#print axioms codec_u32_from_le_bytes
#print axioms word_bytes
#print axioms codec_u64_from_le_bytes
#print axioms u64_word_bytes
#print axioms m31_add_refines
#print axioms m31_sub_refines
#print axioms singleOracle_not_constZero
#print axioms host_digest_spec
#print axioms pureDigest32_spec
#print axioms range_copy
#print axioms slice_range_try_from

end
end V2.ProverRefine2.NK
