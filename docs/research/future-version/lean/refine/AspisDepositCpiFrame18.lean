import contracts.RuntimeCpi_unpassedAccountsAt18
import AspisDepositWriteBounds16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18m
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- One application of RuntimeCpi at the first CPI of this execution.
Antecedent16 identifies this node as the one Token settlement call.
No alternative pre/post states are quantified by this hypothesis. -/
def TokenFrame17m (root : Execution21) : Prop :=
  match root with
  | .call _ _ _ _ _ _ (.seq (.call ix infos signers b c true body) _) =>
    let child := Execution21.call ix infos signers b c true body
    AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 ix infos child
  | _ => True

theorem token_frame_at17m
    (ix entryIx : solana_instruction.Instruction) (a : Fin 8 → solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b c w1 w2 w3 : PhysicalAccountState)
    (body : Execution21)
    (frame : TokenFrame17m (.call entryIx (EntrySlice10 a) [] b w3 true
      (Body10 ix (SettlementSlice10 a) signers b c w1 w2 w3 body))) :
    ∀ key, (∀ m ∈ ix.accounts.val, m.pubkey ≠ key) → c key = b key := by
  have reached : ReachedCall [Execution21.call ix (SettlementSlice10 a) signers b c true body]
      0 ix (SettlementSlice10 a) (.call ix (SettlementSlice10 a) signers b c true body) :=
    ⟨rfl,signers,b,c,body,rfl⟩
  exact frame reached

theorem transfer_metas18 (token source mint vault authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) (ix : solana_instruction.Instruction)
    (built : TransferChecked10 token source mint vault authority amount decimals = .ok ix) :
    ix.accounts.val = [⟨source,false,true⟩,⟨mint,false,false⟩,⟨vault,false,true⟩,⟨authority,true,false⟩] := by
  unfold TransferChecked10 at built
  simp only [Result.ok_bind] at built
  have eq := Result.ok_injective built
  rw [← eq]
  rfl

theorem lane_page_unpassed17m (token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (amount : U64) (decimals : U8) (ix : solana_instruction.Instruction)
    (built : TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key amount decimals = .ok ix) :
    (∀ m ∈ ix.accounts.val, m.pubkey ≠ (a 1).key) ∧
    (∀ m ∈ ix.accounts.val, m.pubkey ≠ (a 2).key) := by
  rw [transfer_metas18 _ _ _ _ _ _ _ _ built]
  constructor <;> intro m member <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  all_goals rcases member with rfl | rfl | rfl | rfl
  all_goals intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad

#print axioms token_frame_at17m
#print axioms transfer_metas18
#print axioms lane_page_unpassed17m
end AspisRefine.BorrowFix18m
end
