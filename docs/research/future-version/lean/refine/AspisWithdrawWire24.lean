import AspisWithdrawBytes24
import AspisDepositTokenEffects16
import AspisWithdrawLayer1Statement22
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

theorem amount_wire24 (amount : U64) :
    littleEndian1 (core.num.U64.to_le_bytes amount).val = amount.val := by
  have bytesValue : (core.num.U64.to_le_bytes amount).val = amount.bv.toLEBytes.map (@UScalar.mk .U8) := by
    unfold core.num.U64.to_le_bytes
    exact Array.from_val _ _
  rw [bytesValue]
  have decoded := little_endian_from_bytes24 (amount.bv.toLEBytes.map (@UScalar.mk .U8))
  have mapped : (amount.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv = amount.bv.toLEBytes := by
    rw [List.map_map]
    exact List.map_id _
  have natural := congrArg (fun bytes => (BitVec.fromLEBytes bytes).toNat) mapped
  have roundtrip := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (w := 64) (by decide) amount.bv)
  exact decoded.symm.trans (natural.trans (by simpa only [BitVec.toNat_cast,UScalar.val] using roundtrip))

theorem transfer_operation24 (token src mint dst authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) (ix : solana_instruction.Instruction)
    (ancestors : List solana_pubkey.Pubkey)
    (built : TransferChecked10 token src mint dst authority amount decimals = .ok ix) :
    instructionOp3 (ix,ancestors) = some (.transfer src dst amount.val) := by
  unfold TransferChecked10 at built
  simp only [lift,bind_ok] at built
  have same := Result.ok_injective built
  subst ix
  have width := (core.num.U64.to_le_bytes amount).length_eq
  simp [instructionOp3,decodedFlow1,metaKey1,alloc.vec.Vec.val,Array.to_slice,Array.make_val,
    Slice.from_val,List.length_append,width,List.take_left',amount_wire24]

#print axioms amount_wire24
#print axioms transfer_operation24
end AspisRefine.BorrowFix24
end
