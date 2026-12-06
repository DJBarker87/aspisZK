import AspisTxPreimage42
import AspisTxKind42

/-! Round 42. Shared by the four fresh-page kinds: the System program identity and the Token
program identity are conjuncts of `Antecedent26`; this reads them out, so the transaction facts of
a fresh-page kind need no hypothesis beyond the kind's own antecedent and the adopted row
`poolSystemTokenDistinct`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix42
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix26

theorem ids26_42 {m : Mode26} {pool token system : solana_pubkey.Pubkey}
    {a : Nat → solana_account_info.AccountInfo} {data : Slice U8} {rent : solana_rent.Rent}
    {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1} {cells : PoolCellBytes}
    {lamports : PoolCellLamports} {root : Execution21}
    {entryIx : solana_instruction.Instruction} {depth top : Usize}
    (h : Antecedent26 m pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    solana_sdk_ids.system_program.id = .ok system ∧ vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token := by
  rcases h with ⟨-, -, -, systemId, -, -, -, -, -, -, -, -, -, -, tokenId, -⟩
  exact ⟨systemId, tokenId⟩

#print axioms ids26_42
end AspisRefine.BorrowFix42
end
