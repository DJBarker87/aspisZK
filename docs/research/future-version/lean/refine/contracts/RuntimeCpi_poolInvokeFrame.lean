import contracts.RuntimeCpi_RuntimeReturnData_invokeForReturnData
import contracts.RuntimeCpi_poolFrame

/-! RuntimeCpi writable-set clause for the unsigned form-6 invocation. This
is the same runtime frame row as poolFrame, with return data instead of two
account copies. It asserts no verifier, token, directory or handler fact. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev InvocationPostState := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → PhysicalAccountState → PhysicalAccountState

def _root_.AspisContracts.RuntimeCpi.poolInvokeFrame
    (invoke : InvocationSemantics) (post : InvocationPostState) : Prop :=
  ∀ instruction infos initial returned before,
    invoke instruction infos initial = .ok (.Ok returned) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos before key = before key

#print axioms AspisContracts.RuntimeCpi.poolInvokeFrame
end AspisX2
