import AspisWithdrawValues24
import AspisWithdrawWriteBounds24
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

theorem readonly_unpassed24 (calls : List Execution21) (index : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo) (root : Execution21)
    (row : AspisContracts.RuntimeCpi.readonlyAccountsAt18 calls index ix infos root) :
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 calls index ix infos root := by
  intro reached key absent
  apply row reached key
  intro m member eq
  exact False.elim (absent m member eq)

theorem verifier_frame24 (a : Fin 17 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (b v : PhysicalAccountState)
    (row : let child := Execution21.call (VerifierInstruction18 a dispatch) (VerifierInfos18 a) [] b v true (.atom b v)
      AspisContracts.RuntimeCpi.readonlyAccountsAt18 [child] 0 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) child) :
    v = b := by
  apply funext
  intro key
  apply row ⟨rfl,[],b,v,.atom b v,rfl⟩ key
  intro m member _
  exact verifier_metas_readonly22 a dispatch m member

theorem transfer_metas24 (token src mint dst authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) (ix : solana_instruction.Instruction)
    (built : TransferChecked10 token src mint dst authority amount decimals = .ok ix) :
    ix.accounts.val = [⟨src,false,true⟩,⟨mint,false,false⟩,⟨dst,false,true⟩,⟨authority,true,false⟩] := by
  unfold TransferChecked10 at built
  simp only [lift,bind_ok] at built
  have same := Result.ok_injective built
  subst ix
  simp [alloc.vec.Vec.val,Array.to_slice,Array.make_val,Slice.from_val]

theorem write_accounts_unpassed24 (token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (unique : Function.Injective (fun i => (a i).key))
    (built : TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key plan.amount plan.decimals = .ok plan.instruction)
    (j : Fin 17) (range : 2 ≤ j.val ∧ j.val ≤ 4) :
    ∀ m ∈ plan.instruction.accounts.val, m.pubkey ≠ (a j).key := by
  rw [transfer_metas24 _ _ _ _ _ _ _ _ built]
  intro m member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals
    intro eq
    have bad := congrArg Fin.val (unique eq)
    norm_num at bad
    omega

#print axioms readonly_unpassed24
#print axioms verifier_frame24
#print axioms transfer_metas24
#print axioms write_accounts_unpassed24
end AspisRefine.BorrowFix24
end
