import AspisPaymentConcrete
import AspisAdapterReturn
import contracts.RuntimeCpi_RuntimeReturnData_paymentWrites
import contracts.RuntimeReturnData_paymentSetWrite

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std

/-- Conditional RETURN assembly from the actual last-setter event. Neither
successful source computation nor form 5 alone supplies `trace`: its deployed
execution instance is P1ACC-JOIN-EXEC/RETURN-LAST, explicitly open below. -/
theorem payment_return_from_trace
    (writes : InvocationWrites)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (instruction : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (priorWrites : ReturnWrites) (bytes : Array U8 792#usize) (data : alloc.vec.Vec U8)
    (trace : writes instruction infos = .ok (.Ok (priorWrites ++ [(instruction.program_id,data)])))
    (hbytes : data.slice.val = bytes.val) :
    AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
      .ok (.Ok (some (instruction.program_id,data))) := by
  rw [boundary,trace]
  simp only [bind_ok]
  rw [(payment_return_shape priorWrites instruction.program_id bytes data hbytes).1]

/-- The unfiltered helper's operational event and concrete verifier graph.
Source execution is still an antecedent; deployment identity is not inferred
from an executable flag. No free VerifierAccepts or filtered invoke is used. -/
theorem payment_runtime_graph (dc : DataCells) (lc : LamportCells)
    (writes : InvocationWrites)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (instruction : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (priorWrites : ReturnWrites) (bytes : Array U8 792#usize) (data : alloc.vec.Vec U8)
    (hp : AspisX1.r1_pool_adapter.process instruction.program_id (paymentCpiEntry dc lc infos)
      instruction.data.slice = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction instruction.program_id (paymentCpiEntry dc lc infos)
      instruction.data.slice = .ok (.Ok ()))
    (trace : writes instruction infos = .ok (.Ok (priorWrites ++ [(instruction.program_id,data)])))
    (hbytes : data.slice.val = bytes.val) :
    AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
      .ok (.Ok (some (instruction.program_id,data))) ∧
    ConcreteVerifierAccepts dc lc instruction infos (some (instruction.program_id,data)) ∧
    AspisX1.set_return_data_v1 (Array.to_slice bytes) = .ok () := by
  exact ⟨payment_return_from_trace writes boundary instruction infos priorWrites bytes data trace hbytes,
    concrete_of_execution dc lc instruction infos bytes data hp h hbytes,
    (AspisRefine.Adapter.instruction_emits_buffer _ _ _ bytes hp h).2⟩

#print axioms payment_return_from_trace
#print axioms payment_runtime_graph
end AspisRefine.Payment
end
