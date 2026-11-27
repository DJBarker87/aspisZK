import contracts.RuntimeCpi_poolFrame

/-! RuntimeCpi writable-set clause, trust record lines 103,131-132.
Raw invoke_signed success preserves every non-writable account on the supplied
occurrence pre-state; successive calls use the predecessor post-state. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.RuntimeCpi.poolInvokeSignedFrame
    (post : SignedInvocationPostState) : Prop :=
  ∀ instruction infos (seeds : Slice (Slice (Slice U8))) before,
    solana_program.program.invoke_signed instruction infos seeds = .ok (.Ok ()) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos seeds before key = before key

#print axioms AspisContracts.RuntimeCpi.poolInvokeSignedFrame
end AspisX2
