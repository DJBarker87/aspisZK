import P10.Merkle
import Five

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

def byte (x : U8) : UInt8 := x.val.toUInt8
def bytes (l : List U8) : Bytes := l.map byte

theorem nat8 (n : ℕ) : n.toUInt8.toNat = n % 256 := rfl

theorem byte_val (x : U8) : (byte x).toNat = x.val := by
  rw [byte, nat8, Nat.mod_eq_of_lt]
  have h := U8.le_max x
  change x.val < 256
  omega

/- The two bit-vector calculations follow AspisCodecWord at 1b85fbcc301. -/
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
    (core.num.U32.from_le_bytes a).val = Payload.word (bytes a.val) 0 := by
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
  have e : ∀ a b c d, Payload.word (bytes [a,b,c,d]) 0 =
      a.val + 256*b.val + 65536*c.val + 16777216*d.val := by
    intro a b c d
    simp [Payload.word,bytes,byte_val]
  rw [Array.from_val,e]
  change b0.val + 256 * (b1.val + 256 * (b2.val + 256 * (b3.val + 256 * 0))) =
    b0.val + 256*b1.val + 65536*b2.val + 16777216*b3.val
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
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp len
  have ha := UInt8.toNat_lt a
  have hb := UInt8.toNat_lt b
  have hc := UInt8.toNat_lt c
  have hd := UInt8.toNat_lt d
  simp only [le32,Payload.word,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some,Nat.zero_add,List.cons.injEq,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    rw [nat8] <;> omega

theorem word_bytes (x : U32) : bytes (core.num.U32.to_le_bytes x).val = le32 x.val := by
  have e := codec_u32_from_le_bytes (core.num.U32.to_le_bytes x)
  rw [codec_u32_roundtrip] at e
  exact (le_bytes_word _ (by simp [bytes])).symm.trans (congrArg le32 e.symm)

theorem m31_decode (a : Array U8 4#usize) :
    let n := Payload.word (bytes a.val) 0
    ∃ r, aspis_core.field.M31.from_le_bytes a = Result.ok r ∧
      r.map absM31 = (if n < p then some (n : M) else none) ∧
      ∀ x, r = some x → CanonM31 x := by
  dsimp only
  simp only [aspis_core.field.M31.from_le_bytes,bind_lift,ge_iff_le,UScalar.le_equiv,
    emitted_P_val,codec_u32_from_le_bytes]
  split
  · rename_i h
    exact ⟨none,rfl,by rw [ite_eq_right (Nat.not_lt.mpr h)]; rfl,by simp⟩
  · rename_i h
    have lt := lt_of_not_ge h
    refine ⟨some _,rfl,?_,?_⟩
    · simp only [Option.map_some,absM31,codec_u32_from_le_bytes,lt,↓reduceIte]
    · rintro x ⟨⟩
      rwa [CanonM31,codec_u32_from_le_bytes]

theorem m31_encode (x : U32) (hx : CanonM31 x) :
    ∃ a, aspis_core.field.M31.to_le_bytes x = Result.ok a ∧
      bytes a.val = le32 (absM31 x).val := by
  refine ⟨_,rfl,?_⟩
  rw [word_bytes,absM31,ZMod.val_natCast,Nat.mod_eq_of_lt hx]

#print axioms nat8
#print axioms byte_val
#print axioms codec_u32_from_le_bytes
#print axioms codec_u32_roundtrip
#print axioms le_bytes_word
#print axioms word_bytes
#print axioms m31_decode
#print axioms m31_encode
end
end V2.Refine
