import contracts.RuntimeOwnerChange8

/-! Projection of the ADOPTED SPL-LEGACY-EXEC21 successful instruction semantics,
not a formal verification of the external processor. Reference:
solana-program/token 3d53b934b90d5b5d5716553fbcbf63aa20a07c70,
program/src/processor.rs:671-709, 922-924, 1041-1045.
Only process_close_account calls delete_account (:706); only that helper assigns
an AccountInfo's program owner. On Solana (:1043-1044):
    account_info.assign(&system_program::id());
    account_info.resize(0)
The dispatcher/processor has no CPI. SetAuthority changes serialized token
AUTHORITY, not the program owner. We project this at direct runtime mutation
positions, retaining every atom and seq, rather than assume prefix custody.
Token's no-CPI body shape is included explicitly, so inclusive instruction
receipts cannot be double counted with descendants. Decoder, program image,
source-to-runtime body and mutation linkage remain release duties. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Owner8
open Aeneas.Std AspisX2 AspisRefine.Payment

/-- Direct Token execution: all mutations retained; no invocation children.
An owner mutation is possible only for the decoded CloseAccount source. -/
def TokenWrites8 (ix : solana_instruction.Instruction) : Execution21 → Prop
  | .atom b a => ∀ key, (a key).copied_owner ≠ (b key).copied_owner →
      instructionOp3 (ix,[]) = some (.close key)
  | .seq x y => TokenWrites8 ix x ∧ TokenWrites8 ix y
  | .call .. => False

end AspisRefine.Pool.VaultCons.Owner8
namespace AspisX2
open AspisRefine.Payment AspisRefine.Pool.VaultCons.Owner8
/-- Contextual raw-tree projection of SPL-LEGACY-EXEC21. It states a primitive
source property, not an owner invariant or an amount/receipt equation. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.ownerChange8
    (token : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom .. => True
  | .seq x y => AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token x ∧
      AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token y
  | .call ix _ _ _ _ _ body =>
      (ix.program_id = token → TokenWrites8 ix body) ∧
      AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token body
end AspisX2
end
