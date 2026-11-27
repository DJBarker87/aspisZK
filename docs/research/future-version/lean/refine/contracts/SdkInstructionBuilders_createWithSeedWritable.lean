import contracts.RuntimeCpi_poolFrame

/-! SdkInstructionBuilders, Pool trust map research 3dbb6b35d88.
Success-only writable-set projection of solana-system-interface 1.0.0,
locked at the pin (Cargo.lock checksum 94d7c18c…), src/instruction.rs:431-456.
The builder may abort in allocation/serialization. No callee behaviour is
assumed; aliases in its public-key parameters are permitted. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.createWithSeedWritable : Prop :=
  ∀ (payer account base : solana_pubkey.Pubkey) (seed : Str) (amount size : U64) (owner : solana_pubkey.Pubkey) (instruction : solana_instruction.Instruction),
    solana_system_interface.instruction.create_account_with_seed payer account base seed amount size owner = .ok instruction →
    ∀ key, instructionWritable instruction key → key = payer ∨ key = account

#print axioms AspisContracts.SdkInstructionBuilders.createWithSeedWritable
end AspisX2
