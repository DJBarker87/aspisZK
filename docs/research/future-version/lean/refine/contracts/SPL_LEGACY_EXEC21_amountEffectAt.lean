import contracts.RuntimeCpi_copyOccurrence1
import AspisVaultAmountEffect3

/-! Re-encoding of SPL-LEGACY-EXEC21 (AspisVaultAmountEffect3:6-22).
No new adoption. Success is the selected call constructor's flag; both
physical states belong to that call. Source/list provenance is a caller duty. -/
namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.VaultCons

def _root_.AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt
    (token : solana_pubkey.Pubkey) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root → ix.program_id = token →
  ∀ key, NonNative3 token (root.pre key) →
    ∃ op, instructionOp3 (ix,[]) = some op ∧ RawEffect3 op key (root.pre key) (root.post key)
end AspisX2
