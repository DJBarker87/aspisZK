import contracts.RuntimeCpi_unpassedAccountsAt17
import AspisDepositWriteBounds16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- One application of RuntimeCpi at the first CPI of this execution.
Antecedent16 identifies this node as the one Token settlement call.
No alternative pre/post states are quantified by this hypothesis. -/
def TokenFrame17 (root : Execution21) : Prop :=
  match root with
  | .call _ _ _ _ _ _ (.seq (.call ix infos signers b c true body) _) =>
    let child := Execution21.call ix infos signers b c true body
    AspisContracts.RuntimeCpi.unpassedAccountsAt17 [child] 0 ix infos child
  | _ => True

theorem token_frame_at17
    (ix entryIx : solana_instruction.Instruction) (a : Fin 8 → solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b c w1 w2 w3 : PhysicalAccountState)
    (body : Execution21)
    (frame : TokenFrame17 (.call entryIx (EntrySlice10 a) [] b w3 true
      (Body10 ix (SettlementSlice10 a) signers b c w1 w2 w3 body))) :
    ∀ key, (∀ info ∈ (SettlementSlice10 a).val, info.key ≠ key) → c key = b key := by
  have reached : ReachedCall [Execution21.call ix (SettlementSlice10 a) signers b c true body]
      0 ix (SettlementSlice10 a) (.call ix (SettlementSlice10 a) signers b c true body) :=
    ⟨rfl,signers,b,c,body,rfl⟩
  exact frame reached

theorem lane_page_unpassed17 (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) :
    (∀ info ∈ (SettlementSlice10 a).val, info.key ≠ (a 1).key) ∧
    (∀ info ∈ (SettlementSlice10 a).val, info.key ≠ (a 2).key) := by
  constructor <;> intro info member <;>
    simp only [SettlementSlice10,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals rcases member with rfl | rfl | rfl | rfl | rfl
  all_goals intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad

#print axioms token_frame_at17
#print axioms lane_page_unpassed17
end AspisRefine.BorrowFix17
end
