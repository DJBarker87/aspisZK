import AspisWithdrawWrites21
import contracts.RuntimeCpi_unpassedAccountsAt18
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment

def TokenPost21 (a : Fin 17 → solana_account_info.AccountInfo) (before : PhysicalAccountState)
    (v d : account_write.AccountCopyV1) : PhysicalAccountState := fun key =>
  if key = (a 12).key then v else if key = (a 13).key then d else before key

/-- The actual proposed Token occurrence uses the METAS form of the adopted
unpassed-account clause. This proof is independent of primitive SDK successes. -/
theorem withdrawal_token_frame21 (token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bump : U8)
    (before : PhysicalAccountState) (v d : account_write.AccountCopyV1) :
    let after := TokenPost21 a before v d
    let child := Execution21.call (Plan21 token a bump).instruction (Settlement18 a) [(a 14).key]
      before after true (.atom before after)
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0
      (Plan21 token a bump).instruction (Settlement18 a) child := by
  dsimp only
  intro reached key unpassed
  have vaultMeta : (⟨(a 12).key,false,true⟩ : solana_instruction.account_meta.AccountMeta) ∈
      (Plan21 token a bump).instruction.accounts.val := by
    simp [Plan21,AspisRefine.BorrowFix2.transferOne2,alloc.vec.Vec.val,alloc.vec.Vec.from,
      alloc.vec.Vec.from_val,alloc.slice.Slice.into_vec,Array.to_slice,Array.make_val]
  have destinationMeta : (⟨(a 13).key,false,true⟩ : solana_instruction.account_meta.AccountMeta) ∈
      (Plan21 token a bump).instruction.accounts.val := by
    simp [Plan21,AspisRefine.BorrowFix2.transferOne2,alloc.vec.Vec.val,alloc.vec.Vec.from,
      alloc.vec.Vec.from_val,alloc.slice.Slice.into_vec,Array.to_slice,Array.make_val]
  have differentV : key ≠ (a 12).key := Ne.symm (unpassed _ vaultMeta)
  have differentD : key ≠ (a 13).key := Ne.symm (unpassed _ destinationMeta)
  change TokenPost21 a before v d key = before key
  simp only [TokenPost21,if_neg differentV,if_neg differentD]

#print axioms withdrawal_token_frame21
end AspisRefine.BorrowFix21
end
