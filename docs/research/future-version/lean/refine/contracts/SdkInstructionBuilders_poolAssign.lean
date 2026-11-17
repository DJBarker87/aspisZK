import AspisX2.Funs

namespace AspisX2
open Aeneas Aeneas.Std

/-- SdkInstructionBuilders: the pinned solana-system-interface 1.0.0 builder
addresses the System program. This is an external contract, not an axiom. -/
def _root_.AspisContracts.SdkInstructionBuilders.poolAssign : Prop :=
  ∀ (account owner : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction),
    solana_system_interface.instruction.assign account owner = .ok ix →
    ∃ system, solana_sdk_ids.system_program.id = .ok system ∧ ix.program_id = system

end AspisX2
