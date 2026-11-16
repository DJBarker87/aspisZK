import contracts.RuntimeCpi_poolFrame

/-! RuntimeCpi writable-set clause, trust record lines 103,131-132.
Raw invoke success preserves every non-writable account on the supplied
occurrence pre-state; successive calls use the predecessor post-state. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame
    (post : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → PhysicalAccountState → PhysicalAccountState) : Prop :=
  ∀ instruction infos  before,
    solana_program.program.invoke instruction infos = .ok (.Ok ()) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos before key = before key

#print axioms AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame
end AspisX2
