import contracts.RuntimeCpi_poolFrame

/-! SdkInstructionBuilders, existence half of the account-list projection for the
four unseeded System builders (the bound half is `systemMetas33`).  Success-only:
the payer (the `from` key) and the target (the `to` key; for allocate and assign
the single key) each occur among the metas of a successful result.

Source: solana-system-interface 1.0.0 `src/instruction.rs`, the account-list lines
quoted in `SdkInstructionBuilders_systemMetas33.lean` (create_account 413-416,
assign 622, transfer 816-819, allocate 1014): each list contains
`AccountMeta::new(*from_pubkey, ..)` and `AccountMeta::new(*to_pubkey, ..)`, resp.
`AccountMeta::new(*pubkey, true)`.  This statement is used only on the witness side
(the execution tree of the witness must give the System call metas covering the
payer and the page); no Layer 1 theorem uses it. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.systemMetasExist33 : Prop :=
  (∀ (payer target : solana_pubkey.Pubkey) (amount space : U64) (owner : solana_pubkey.Pubkey)
      (ix : solana_instruction.Instruction),
    solana_system_interface.instruction.create_account payer target amount space owner = .ok ix →
    (∃ m ∈ ix.accounts.val, m.pubkey = payer) ∧ (∃ m ∈ ix.accounts.val, m.pubkey = target)) ∧
  (∀ (payer target : solana_pubkey.Pubkey) (amount : U64) (ix : solana_instruction.Instruction),
    solana_system_interface.instruction.transfer payer target amount = .ok ix →
    (∃ m ∈ ix.accounts.val, m.pubkey = payer) ∧ (∃ m ∈ ix.accounts.val, m.pubkey = target)) ∧
  (∀ (target : solana_pubkey.Pubkey) (space : U64) (ix : solana_instruction.Instruction),
    solana_system_interface.instruction.allocate target space = .ok ix →
    ∃ m ∈ ix.accounts.val, m.pubkey = target) ∧
  (∀ (target owner : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction),
    solana_system_interface.instruction.assign target owner = .ok ix →
    ∃ m ∈ ix.accounts.val, m.pubkey = target)

#print axioms AspisContracts.SdkInstructionBuilders.systemMetasExist33
end AspisX2
