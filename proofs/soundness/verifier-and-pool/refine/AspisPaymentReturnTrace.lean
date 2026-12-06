import AspisPaymentConcrete
import AspisAdapterReturn
import contracts.RuntimeCpi_RuntimeReturnData_paymentWrites
import contracts.RuntimeReturnData_paymentSetWrite

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std

/-- Instrument only the pinned entry wrapper: its real setter call is
retained, and its output value is recorded at that call. This definition is
NOT an implementation of the validator and is not substituted for it. -/
def sourceReturnTrace (program : solana_pubkey.Pubkey)
    (accounts : Slice AspisX1.solana_account_info.AccountInfo) (data : Slice U8) :
    Result (core.result.Result ReturnWrites AspisX1.solana_program_error.ProgramError) := do
  let admitted ← AspisX1.pool_route.admitted data
  if admitted then
    let r ← AspisX1.r1_pool_adapter.process program accounts data
    match r with
    | .Err e => .ok (.Err e)
    | .Ok none => .ok (.Ok [])
    | .Ok (some output) =>
      AspisX1.set_return_data_v1 (Array.to_slice output)
      .ok (.Ok [(program,alloc.slice.Slice.into_vec (Array.to_slice output))])
  else .ok (.Err .InvalidInstructionData)

/-- Successful returned bytes have exactly one final setter in the entry
wrapper, immediately followed by return. Earlier adapter effects are not
included in this wrapper-only trace; its last setter overrides them. -/
theorem source_trace_of_bytes (program : solana_pubkey.Pubkey)
    (accounts : Slice AspisX1.solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : AspisX1.r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    sourceReturnTrace program accounts data =
      .ok (.Ok [(program,alloc.slice.Slice.into_vec (Array.to_slice bytes))]) := by
  obtain ⟨ha,hs⟩ := AspisRefine.Adapter.instruction_emits_buffer program accounts data bytes hp h
  simp [sourceReturnTrace,ha,hp,hs]

/-- The exact source setter, plus the atomic form-5 contract, produces a
single byte-preserving boundary write. This is not yet the whole runtime
invocation trace; that identification is P1ACC-JOIN-EXEC/RETURN-LAST. -/
theorem payment_form5_write
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice AspisX1.solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : AspisX1.r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    ∃ returned : alloc.vec.Vec U8,
      returned.slice.val = bytes.val ∧
      setWrites program (Array.to_slice bytes) = .ok [(program,returned)] := by
  have hb : bytes.val.length ≤ 1024 := by
    have hb : bytes.val.length = 792 := bytes.property
    omega
  have hbound : (Array.to_slice bytes).val.length ≤ 1024 := by
    simpa only [Array.to_slice,Slice.from_val] using hb
  simpa only [Array.to_slice,Slice.from_val] using
    form5 program (Array.to_slice bytes) hbound
      (AspisRefine.Adapter.instruction_emits_buffer program accounts data bytes hp h).2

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

/-- Form-5/form-6 assembly: byte visibility is derived from the atomic setter
contract. `suffix` identifies that real boundary as the final action of this
invocation; it is the remaining runtime trace target, not assumed acceptance. -/
theorem payment_runtime_from_forms (dc : DataCells) (lc : LamportCells)
    (writes : InvocationWrites)
    (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites)
    (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
    (instruction : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (priorWrites : ReturnWrites) (bytes : Array U8 792#usize)
    (hp : AspisX1.r1_pool_adapter.process instruction.program_id (paymentCpiEntry dc lc infos)
      instruction.data.slice = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction instruction.program_id (paymentCpiEntry dc lc infos)
      instruction.data.slice = .ok (.Ok ()))
    (suffix : writes instruction infos = do
      let ws ← setWrites instruction.program_id (Array.to_slice bytes)
      .ok (.Ok (priorWrites ++ ws))) :
    ∃ data, data.slice.val = bytes.val ∧
      AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
        .ok (.Ok (some (instruction.program_id,data))) ∧
      ConcreteVerifierAccepts dc lc instruction infos (some (instruction.program_id,data)) := by
  obtain ⟨data,hbytes,hset⟩ := payment_form5_write setWrites form5 instruction.program_id
    (paymentCpiEntry dc lc infos) instruction.data.slice bytes hp h
  have ht : writes instruction infos = .ok (.Ok (priorWrites ++ [(instruction.program_id,data)])) := by
    rw [suffix,hset]
    simp only [bind_ok]
  obtain ⟨hr,hgraph,_⟩ := payment_runtime_graph dc lc writes form6 instruction infos
    priorWrites bytes data hp h ht hbytes
  exact ⟨data,hbytes,hr,hgraph⟩

#print axioms source_trace_of_bytes
#print axioms payment_form5_write
#print axioms payment_return_from_trace
#print axioms payment_runtime_graph
#print axioms payment_runtime_from_forms
end AspisRefine.Payment
end
