import AspisStateRawPdaCopy5

/-! SdkInstructionBuilders, unseeded System create/allocate/assign metas.
These forward writable-set footprints mirror the existing seeded builder
contracts. They specify SDK builder outputs, not an Aspis handler invariant. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.unseededWritable6 : Prop :=
  (∀ payer target amount space owner ix,
    solana_system_interface.instruction.create_account payer target amount space owner = .ok ix →
    ∀ key, instructionWritable ix key → key = payer ∨ key = target) ∧
  (∀ target space ix,
    solana_system_interface.instruction.allocate target space = .ok ix →
    ∀ key, instructionWritable ix key → key = target) ∧
  (∀ target owner ix,
    solana_system_interface.instruction.assign target owner = .ok ix →
    ∀ key, instructionWritable ix key → key = target)
end AspisX2
