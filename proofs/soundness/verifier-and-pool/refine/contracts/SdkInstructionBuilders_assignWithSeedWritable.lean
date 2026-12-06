import contracts.RuntimeCpi_poolFrame

/-! SdkInstructionBuilders, Pool trust map research 3dbb6b35d88.
Success-only writable-set projection of solana-system-interface 1.0.0,
locked at the pin (Cargo.lock checksum 94d7c18c…), src/instruction.rs:631-649.
The builder may abort in allocation/serialization. No callee behaviour is
assumed; aliases in its public-key parameters are permitted. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.assignWithSeedWritable : Prop :=
  ∀ (account base : solana_pubkey.Pubkey) (seed : Str) (owner : solana_pubkey.Pubkey) (instruction : solana_instruction.Instruction),
    solana_system_interface.instruction.assign_with_seed account base seed owner = .ok instruction →
    ∀ key, instructionWritable instruction key → key = account

#print axioms AspisContracts.SdkInstructionBuilders.assignWithSeedWritable
end AspisX2
