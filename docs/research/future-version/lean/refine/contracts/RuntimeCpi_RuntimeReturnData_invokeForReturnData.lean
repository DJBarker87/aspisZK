import AspisX2.Funs

/-! RuntimeCpi + RuntimeReturnData, form 6, Pool trust map at research
3dbb6b35d88: account_write::invoke_for_return_data_v1, clear-invoke-get
boundary (decision B, round 2i). Pinned account_write.rs:193-199 clears with
set_return_data(&[]), invokes this instruction with ?, then gets return data.

`invoke` is the runtime's callee execution semantics, including its final
return-data cell and the program id of the setter. The input cell is None:
pre-existing return data cannot survive the boundary. A successful CPI does
not force the final setter to be the top-level callee (nested CPI is possible);
the Pool caller must check the returned attribution against its verifier id.
No Aspis codec, result validation or verifier acceptance property is assumed
by this SDK boundary contract. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev InvocationReturnData := Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)
abbrev InvocationResult := core.result.Result InvocationReturnData solana_program_error.ProgramError
abbrev InvocationSemantics := solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
  InvocationReturnData → Result InvocationResult

def _root_.AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
    (invoke : InvocationSemantics) : Prop :=
  ∀ instruction infos,
    account_write.invoke_for_return_data_v1 instruction infos = invoke instruction infos none

#print axioms AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
end AspisX2
