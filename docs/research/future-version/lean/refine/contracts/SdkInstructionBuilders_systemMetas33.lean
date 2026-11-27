import contracts.RuntimeCpi_poolFrame

/-! SdkInstructionBuilders, projection of the adopted row ("produce the stated
instruction bytes and metas") to the account lists of the four unseeded System
builders the Pool helper uses: `create_account`, `transfer`, `allocate`,
`assign`. Success-only projection, same form as `unseededWritable6` and
`transferWritable`, now covering every meta including the read-only ones.

Source: the pinned crate solana-system-interface 1.0.0 (Cargo.lock checksum
94d7c18c...), `src/instruction.rs`. The account-list lines, verbatim:

  create_account (lines 413-416)
      let account_metas = vec![
          AccountMeta::new(*from_pubkey, true),
          AccountMeta::new(*to_pubkey, true),
      ];
  assign (line 622)
      let account_metas = vec![AccountMeta::new(*pubkey, true)];
  transfer (lines 816-819)
      let account_metas = vec![
          AccountMeta::new(*from_pubkey, true),
          AccountMeta::new(*to_pubkey, false),
      ];
  allocate (line 1014)
      let account_metas = vec![AccountMeta::new(*pubkey, true)];

Each list is handed to `Instruction::new_with_bincode(ID, &..., account_metas)`
as the instruction's account list.  The statement below says only that every
meta of a successful result addresses the payer (the `from` key) or the target
(the `to` key; for allocate and assign the single key).  It does not state the
number or order of the metas, their signer or writable flags, or that the payer
and the target occur.  The builders may abort in allocation or serialization;
aliases among the key parameters are permitted. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.systemMetas33 : Prop :=
  (∀ (payer target : solana_pubkey.Pubkey) (amount space : U64) (owner : solana_pubkey.Pubkey)
      (ix : solana_instruction.Instruction),
    solana_system_interface.instruction.create_account payer target amount space owner = .ok ix →
    ∀ m ∈ ix.accounts.val, m.pubkey = payer ∨ m.pubkey = target) ∧
  (∀ (payer target : solana_pubkey.Pubkey) (amount : U64) (ix : solana_instruction.Instruction),
    solana_system_interface.instruction.transfer payer target amount = .ok ix →
    ∀ m ∈ ix.accounts.val, m.pubkey = payer ∨ m.pubkey = target) ∧
  (∀ (target : solana_pubkey.Pubkey) (space : U64) (ix : solana_instruction.Instruction),
    solana_system_interface.instruction.allocate target space = .ok ix →
    ∀ m ∈ ix.accounts.val, m.pubkey = target) ∧
  (∀ (target owner : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction),
    solana_system_interface.instruction.assign target owner = .ok ix →
    ∀ m ∈ ix.accounts.val, m.pubkey = target)

#print axioms AspisContracts.SdkInstructionBuilders.systemMetas33
end AspisX2
