import AspisCodecLengthFinding

/-! Symbolic four-byte carrier correspondence. No enumeration of words. -/
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisR1.RetainedFieldByteCodec

def codecByte (b : U8) : AspisR1.RetainedFieldByteCodec.Byte :=
  ⟨b.val, by have := U8.le_max b; change b.val ≤ 255 at this; omega⟩

def codecWordBytes (a : Array U8 4#usize) : WordBytes :=
  fun i => codecByte (a.val[i.val]'(by have := a.property; scalar_tac))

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

/-- The library's bit-vector read is the model's base-256 word read. -/
theorem codec_u32_from_le_bytes (a : Array U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = (decodeWordLE (codecWordBytes a)).val := by
  have hl : a.val.length = 4 := by have := a.property; scalar_tac
  obtain ⟨b0, b1, b2, b3, hs⟩ := List.length_eq_four.mp hl
  have ha : a = Array.from [b0,b1,b2,b3] (by scalar_tac) := by
    apply Aeneas.Std.Array.ext
    simpa using hs
  subst a
  change ((BitVec.fromLEBytes ([b0,b1,b2,b3].map U8.bv)).cast (by simp)).toNat = _
  rw [BitVec.toNat_cast]
  dsimp only [List.map]
  rw [fromLEBytes_cons_nat, fromLEBytes_cons_nat, fromLEBytes_cons_nat, fromLEBytes_cons_nat]
  change b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val + 256 * 0))) =
    b0.val + 256*b1.val + 65536*b2.val + 16777216*b3.val
  omega

/-- Exact M31 source return and canonicality test, expressed using the
retained model decoder, on every four-byte source array. -/
theorem m31_from_le_bytes_refines (a : Array U8 4#usize) :
    (do let v ← aspis_core.field.M31.from_le_bytes a
        Result.ok (v.map absM31)) =
    Result.ok ((decodeM31LE (codecWordBytes a)).map
      (fun x => (x.val : AspisV8R15.ExactTowerBase.M31Exact))) := by
  have hw := codec_u32_from_le_bytes a
  unfold aspis_core.field.M31.from_le_bytes decodeM31LE
  simp only [Aeneas.Std.lift, bind_ok, ge_iff_le, UScalar.le_equiv]
  have hp : aspis_core.field.P.val = m31Modulus := by
    simp [aspis_core.field.P, m31Modulus, rawCandidateCount]
  rw [hp, hw]
  by_cases h : (decodeWordLE (codecWordBytes a)).val < m31Modulus
  · simp [h, Nat.not_le_of_gt h, absM31, hw]
  · simp [h, Nat.le_of_not_gt h]

/-- Every successful M31 read is canonical; no input canonicality is assumed. -/
theorem m31_from_le_bytes_canonical (a : Array U8 4#usize)
    (x : aspis_core.field.M31)
    (h : aspis_core.field.M31.from_le_bytes a = Result.ok (some x)) :
    CanonM31 x := by
  by_cases hg : core.num.U32.from_le_bytes a ≥ aspis_core.field.P
  all_goals simp only [ge_iff_le, UScalar.le_equiv] at hg
  · simp [aspis_core.field.M31.from_le_bytes, Aeneas.Std.lift, hg] at h
  · have he : core.num.U32.from_le_bytes a = x := by
      simpa [aspis_core.field.M31.from_le_bytes, Aeneas.Std.lift, hg] using h
    subst x
    unfold CanonM31
    have hp : aspis_core.field.P.val = AspisV8R15.ExactTowerBase.P := by simp [aspis_core.field.P, AspisV8R15.ExactTowerBase.P]
    rw [← hp]
    omega

/-- Total exact-width M31 refinement: the source returns, both decoders
have the same optional model value, and every source result is canonical. -/
theorem m31_from_le_bytes_exact (a : Array U8 4#usize) :
    ∃ result : Option aspis_core.field.M31,
      aspis_core.field.M31.from_le_bytes a = Result.ok result ∧
      result.map absM31 = (decodeM31LE (codecWordBytes a)).map
        (fun x => (x.val : AspisV8R15.ExactTowerBase.M31Exact)) ∧
      (∀ x, result = some x → CanonM31 x) := by
  let result := if core.num.U32.from_le_bytes a ≥ aspis_core.field.P then
      none else some (core.num.U32.from_le_bytes a)
  have hr : aspis_core.field.M31.from_le_bytes a = Result.ok result := by
    by_cases hg : core.num.U32.from_le_bytes a ≥ aspis_core.field.P <;>
      simp only [ge_iff_le, UScalar.le_equiv] at hg ⊢ <;>
      simp [aspis_core.field.M31.from_le_bytes, Aeneas.Std.lift, result, hg]
  refine ⟨result, hr, ?_, ?_⟩
  · have hm := m31_from_le_bytes_refines a
    simpa only [hr, bind_ok, Result.ok.injEq] using hm
  · intro x hx
    exact m31_from_le_bytes_canonical a x (hr.trans (congrArg Result.ok hx))

/-- Canonical acceptance equivalence on the entire emitted M31 input type. -/
theorem m31_from_le_bytes_accepts_iff (a : Array U8 4#usize) :
    (∃ x, aspis_core.field.M31.from_le_bytes a = Result.ok (some x) ∧ CanonM31 x) ↔
      ∃ v, decodeM31LE (codecWordBytes a) = some v := by
  obtain ⟨result, hr, he, hc⟩ := m31_from_le_bytes_exact a
  have hp := congrArg Option.isSome he
  simp only [Option.isSome_map] at hp
  rw [hr]
  cases result <;> cases hm : decodeM31LE (codecWordBytes a) <;> simp_all

/-- The primitive source word codec round-trips all u32 values. -/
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

/-- The emitted M31 encoder/decoder round-trips canonical source values. -/
theorem m31_codec_roundtrip (x : aspis_core.field.M31) (hx : CanonM31 x) :
    (do let bytes ← aspis_core.field.M31.to_le_bytes x
        aspis_core.field.M31.from_le_bytes bytes) = Result.ok (some x) := by
  have hg : ¬ x ≥ aspis_core.field.P := by
    simp only [ge_iff_le, UScalar.le_equiv]
    change x.val < 2147483647 at hx
    unfold aspis_core.field.P
    change ¬ 2147483647 ≤ x.val
    omega
  simp [aspis_core.field.M31.to_le_bytes, aspis_core.field.M31.from_le_bytes,
    Aeneas.Std.lift, codec_u32_roundtrip, CanonM31, aspis_core.field.P,
    AspisV8R15.ExactTowerBase.P] at hx ⊢
  exact hx

/-- Preserve an arbitrary source word in the model's unsigned carrier. -/
def codecRawWord (x : U32) : RawWord :=
  ⟨x.val, by have := U32.le_max x; change x.val ≤ 4294967295 at this
             change x.val < 4294967296; omega⟩

/-- Literal word encoder correspondence, obtained symbolically from the two
inverse laws and the decoder bridge rather than expanding shifts and masks. -/
theorem codec_u32_to_le_bytes (x : U32) :
    codecWordBytes (core.num.U32.to_le_bytes x) = encodeWordLE (codecRawWord x) := by
  have hd : decodeWordLE (codecWordBytes (core.num.U32.to_le_bytes x)) =
      codecRawWord x := by
    apply Fin.ext
    change (decodeWordLE (codecWordBytes (core.num.U32.to_le_bytes x))).val = x.val
    rw [← codec_u32_from_le_bytes, codec_u32_roundtrip]
  rw [← hd]
  exact (encodeWordLE_decodeWordLE _).symm

/-- The emitted M31 writer equals the existing canonical model writer. -/
theorem m31_to_le_bytes_refines (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ bytes : Array U8 4#usize,
      aspis_core.field.M31.to_le_bytes x = Result.ok bytes ∧
      codecWordBytes bytes = encodeM31LE ⟨x.val, hx⟩ := by
  refine ⟨core.num.U32.to_le_bytes x, rfl, ?_⟩
  rw [codec_u32_to_le_bytes]
  rfl

#print axioms codec_u32_from_le_bytes
#print axioms m31_from_le_bytes_refines
#print axioms m31_from_le_bytes_canonical
#print axioms m31_from_le_bytes_exact
#print axioms m31_from_le_bytes_accepts_iff
#print axioms codec_u32_roundtrip
#print axioms m31_codec_roundtrip
#print axioms codec_u32_to_le_bytes
#print axioms m31_to_le_bytes_refines
end AspisRefine
