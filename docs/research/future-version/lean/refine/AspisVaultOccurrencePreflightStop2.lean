import AspisVaultOccurrenceArithmeticStop2
import AspisVaultPoolSource16

/-! Failed joint-premise preflight at the emitted settlement boundary.
No complete handler fixture is asserted: the required arithmetic row already
contradicts its positive five-account CPI subcase. This is the round-2 STOP. -/
noncomputable section
namespace AspisRefine.BorrowFix2
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16

/-- Real TransferChecked wire shape: four metas and ten instruction bytes.
The account-info slice at the handler's CPI boundary has FIVE entries. -/
def transferOne2 (token src mint dst authority : solana_pubkey.Pubkey) : solana_instruction.Instruction :=
  { program_id := token
    accounts := ⟨Array.to_slice (Array.make 4#usize
      [⟨src,false,true⟩,⟨mint,false,false⟩,⟨dst,false,true⟩,⟨authority,true,false⟩])⟩
    data := ⟨Array.to_slice (Array.make 10#usize
      [12#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8])⟩ }

theorem transfer_one_decodes2 (token src mint dst authority : solana_pubkey.Pubkey) :
    instructionOp3 (transferOne2 token src mint dst authority,[]) = some (.transfer src dst 1) := by
  simp [instructionOp3,decodedFlow1,transferOne2,metaKey1,Array.to_slice,Array.make,
    alloc.vec.Vec.val,littleEndian1]

/-- Emitted AspisX2/Funs.lean:19439, settle_deposit_transfer_v1:
invoke_copy_two_v1 ... 0 2, on the five transfer account infos. The retained
unsignedCopySuccess16 row is enough to expose the arithmetic contradiction.
No EntryData or corrected copy interpretation can repair this conjunction. -/
theorem positive_deposit_copy_preflight_stop2
    (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (base : account_write.AccountCopyV1)
    (infos : Array solana_account_info.AccountInfo 5#usize)
    (copies : account_write.AccountCopyV1 × account_write.AccountCopyV1)
    (arithmetic : PoolArithmetic16 token u s)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopySuccess16)
    (sourceSuccess : account_write.invoke_copy_two_v1
      (transferOne2 token src mint dst authority) (Array.to_slice infos) 0#usize 2#usize = .ok (.Ok copies)) : False := by
  exact unsigned_arithmetic_positive_stop2 token src dst 1 u s arithmetic base
    (transferOne2 token src mint dst authority) (Array.to_slice infos) rfl
    (transfer_one_decodes2 token src mint dst authority) different (by omega)
    (copySuccess _ _ _ _ _ sourceSuccess)

/-- Emitted AspisX2/Funs.lean:25730, settle_terminal_withdrawal_v1:
invoke_signed_copy_two_v1 ... 0 2, also five infos. A transfer followed by a
positive withdrawal fails this same mandatory preflight at the withdrawal. -/
theorem positive_withdrawal_copy_preflight_stop2
    (token src mint dst authority : solana_pubkey.Pubkey) (different : src ≠ dst)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (base : account_write.AccountCopyV1)
    (infos : Array solana_account_info.AccountInfo 5#usize)
    (seeds : Slice (Slice (Slice U8)))
    (copies : account_write.AccountCopyV1 × account_write.AccountCopyV1)
    (arithmetic : PoolArithmetic16 token u s)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (sourceSuccess : account_write.invoke_signed_copy_two_v1
      (transferOne2 token src mint dst authority) (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok copies)) : False := by
  exact signed_arithmetic_positive_stop2 token src dst 1 u s arithmetic base
    (transferOne2 token src mint dst authority) (Array.to_slice infos) seeds rfl
    (transfer_one_decodes2 token src mint dst authority) different (by omega)
    (copySuccess.2 _ _ _ _ _ _ sourceSuccess)

#print axioms transfer_one_decodes2
#print axioms positive_deposit_copy_preflight_stop2
#print axioms positive_withdrawal_copy_preflight_stop2
end AspisRefine.BorrowFix2
end
