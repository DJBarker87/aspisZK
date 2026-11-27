import AspisRolloverBuilders32
import contracts.SdkInstructionBuilders_systemMetas33

/-! Round 33, item 1. `SystemBuilderBound32` is exactly the contract
`AspisContracts.SdkInstructionBuilders.systemMetas33` (a projection of the adopted
`SdkInstructionBuilders` row, file contracts/SdkInstructionBuilders_systemMetas33.lean).

* `systemBuilderBound_of_contract33`: the contract gives `SystemBuilderBound32`
  (and conversely, `contract_of_systemBuilderBound33`).
* `source_lists_satisfy_contract33`: the pinned crate's account lists (as
  `AccountMeta` values built by `new(key, flag)`) satisfy the projection, so the
  projection states no more than the source lists.
* `antecedent30_of33`: `antecedent30_of32` with the contract in place of
  `SystemBuilderBound32`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix31
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable

theorem systemBuilderBound_of_contract33 (row : AspisContracts.SdkInstructionBuilders.systemMetas33) :
    SystemBuilderBound32 :=
  ⟨fun payer target amount space owner ix hb => row.1 payer target amount space owner ix hb,
   fun payer target amount ix hb => row.2.1 payer target amount ix hb,
   fun target space ix hb => row.2.2.1 target space ix hb,
   fun target owner ix hb => row.2.2.2 target owner ix hb⟩

theorem contract_of_systemBuilderBound33 (row : SystemBuilderBound32) :
    AspisContracts.SdkInstructionBuilders.systemMetas33 :=
  ⟨fun payer target amount space owner ix hb => row.1 payer target amount space owner ix hb,
   fun payer target amount ix hb => row.2.1 payer target amount ix hb,
   fun target space ix hb => row.2.2.1 target space ix hb,
   fun target owner ix hb => row.2.2.2 target owner ix hb⟩

/-- The pinned crate's account lists, as the `AccountMeta` values the constructors
`AccountMeta::new` build (`poolAccountMeta`). Every meta of each list addresses the
payer or the target, so the projection is implied by the source. -/
theorem source_lists_satisfy_contract33 (payer target : solana_pubkey.Pubkey) :
    (∀ m ∈ ([{pubkey := payer, is_signer := true, is_writable := true},
        {pubkey := target, is_signer := true, is_writable := true}] :
        List solana_instruction.account_meta.AccountMeta), m.pubkey = payer ∨ m.pubkey = target) ∧
    (∀ m ∈ ([{pubkey := payer, is_signer := true, is_writable := true},
        {pubkey := target, is_signer := false, is_writable := true}] :
        List solana_instruction.account_meta.AccountMeta), m.pubkey = payer ∨ m.pubkey = target) ∧
    (∀ m ∈ ([{pubkey := target, is_signer := true, is_writable := true}] :
        List solana_instruction.account_meta.AccountMeta), m.pubkey = target) := by
  refine ⟨?_,?_,?_⟩ <;> intro m hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm <;>
    first | (rcases hm with rfl | rfl <;> simp) | (rcases hm with rfl; rfl)

theorem antecedent30_of33 (row : AspisContracts.SdkInstructionBuilders.systemMetas33)
    {pool token system : solana_pubkey.Pubkey} {a : Nat → solana_account_info.AccountInfo}
    {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
    {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent31 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    Antecedent30 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top :=
  antecedent30_of32 (systemBuilderBound_of_contract33 row) h

#print axioms systemBuilderBound_of_contract33
#print axioms contract_of_systemBuilderBound33
#print axioms source_lists_satisfy_contract33
#print axioms antecedent30_of33
end AspisRefine.BorrowFix31
end
