import PackedGuard
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

-- As in Word.lean, adapted from AspisCodecWord at 1b85fbcc301.
theorem fromLE_head (b : BitVec 8) (bs : List (BitVec 8)) :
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

def packedAt (b : Slice U8) (i : ℕ) := core.num.U64.from_le_bytes (Array.make 8#usize
  [atByte b i,atByte b (i+1),atByte b (i+2),atByte b (i+3),
   atByte b (i+4),atByte b (i+5),atByte b (i+6),atByte b (i+7)])

theorem packed_value (b : Slice U8) (i : ℕ) :
    (packedAt b i).val = (chunk b i).val + 4294967296*(chunk b (i+4)).val := by
  simp only [packedAt,chunk,core.num.U64.from_le_bytes,core.num.U32.from_le_bytes,
    UScalar.val,BitVec.toNat_cast]
  change (BitVec.fromLEBytes [(atByte b (i+0)).bv,(atByte b (i+1)).bv,(atByte b (i+2)).bv,(atByte b (i+3)).bv,(atByte b (i+4)).bv,(atByte b (i+5)).bv,(atByte b (i+6)).bv,(atByte b (i+7)).bv]).toNat =
    (BitVec.fromLEBytes [(atByte b (i+0)).bv,(atByte b (i+1)).bv,(atByte b (i+2)).bv,(atByte b (i+3)).bv]).toNat +
    4294967296 * (BitVec.fromLEBytes [(atByte b (i+4)).bv,(atByte b (i+5)).bv,(atByte b (i+6)).bv,(atByte b (i+7)).bv]).toNat
  simp only [fromLE_head,show (BitVec.fromLEBytes []).toNat = 0 by rfl]
  omega

theorem checked_pair (b : Slice U8) (i : ℕ) :
    (clean (packedAt b i) ∧ clean (plusPair (packedAt b i))) ↔
      Payload.word (bytes b.val) i < p ∧ Payload.word (bytes b.val) (i+4) < p := by
  rw [clean_pair _ _ _ (show (chunk b i).val < 4294967296 by have := U32.le_max (chunk b i); omega)
    (show (chunk b (i+4)).val < 4294967296 by have := U32.le_max (chunk b (i+4)); omega)
    (packed_value b i),chunk_val,chunk_val]

#print axioms fromLE_head
#print axioms packed_value
#print axioms checked_pair
end
end V2.Refine
