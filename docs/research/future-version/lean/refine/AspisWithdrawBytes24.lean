import AspisWithdrawStages24
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- A symbolic byte-list lemma; no concrete lane or hash is evaluated. -/
theorem little_endian_from_bytes24 (bytes : List U8) :
    (BitVec.fromLEBytes (bytes.map U8.bv)).toNat = littleEndian1 bytes := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    have low : b.val < 256 := by simpa [UScalar.size_def] using b.hSize
    have high := (BitVec.fromLEBytes (bs.map U8.bv)).isLt
    have bound : (BitVec.fromLEBytes (bs.map U8.bv)).toNat * 256 < 2^(8 * (bs.length + 1)) := by
      simp only [List.length_map] at high
      rw [Nat.mul_add,Nat.pow_add]
      norm_num only [Nat.mul_one,Nat.reducePow]
      omega
    change (b.bv.setWidth (8*((bs.map U8.bv).length+1)) |||
      ((BitVec.fromLEBytes (bs.map U8.bv)).setWidth (8*((bs.map U8.bv).length+1)) <<< 8)).toNat =
        b.val + 256 * littleEndian1 bs
    rw [BitVec.toNat_or,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth]
    simp only [List.length_map,Nat.shiftLeft_eq]
    have highBound : (BitVec.fromLEBytes (bs.map U8.bv)).toNat < 2^(8*(bs.length+1)) := by
      have high' : (BitVec.fromLEBytes (bs.map U8.bv)).toNat < 2^(8*bs.length) := by
        simpa only [List.length_map] using high
      exact lt_of_lt_of_le high' (Nat.pow_le_pow_right (by decide) (by omega))
    have lowBound : b.bv.toNat < 2^(8*(bs.length+1)) := by
      have powers : 2^8 ≤ 2^(8*(bs.length+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le low powers
    rw [Nat.mod_eq_of_lt highBound,Nat.mod_eq_of_lt lowBound]
    norm_num only [Nat.reducePow]
    rw [Nat.mod_eq_of_lt bound]
    change b.val ||| ((BitVec.fromLEBytes (bs.map U8.bv)).toNat * 2^8) =
      b.val + 256 * littleEndian1 bs
    rw [Nat.or_comm,Nat.mul_comm _ (2^8),← Nat.two_pow_add_eq_or_of_lt low,ih]
    omega

theorem u64_from_bytes24 (bytes : Array U8 8#usize) :
    (core.num.U64.from_le_bytes bytes).val = littleEndian1 bytes.val := by
  simpa only [core.num.U64.from_le_bytes,UScalar.val,BitVec.toNat_cast] using little_endian_from_bytes24 bytes.val

#print axioms little_endian_from_bytes24
#print axioms u64_from_bytes24
end AspisRefine.BorrowFix24
end
