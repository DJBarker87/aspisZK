import AspisPaymentConcrete
import AspisAdapterReturn

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std

abbrev ReturnWrite := solana_pubkey.Pubkey × alloc.vec.Vec U8
abbrev ReturnWrites := List ReturnWrite
abbrev InvocationWrites := AspisX2.solana_instruction.Instruction →
  Slice AspisX2.solana_account_info.AccountInfo →
  Result (core.result.Result ReturnWrites AspisX2.solana_program_error.ProgramError)

/-- RuntimeReturnData form 5/6 observation: the LAST setter wins, even if
empty. Filtering empty writes before selecting the last one is incorrect. -/
def observeWrite (w : ReturnWrite) : AspisX2.InvocationReturnData :=
  if w.2.slice.val.isEmpty then none else some w

def observeWrites (writes : ReturnWrites) : AspisX2.InvocationReturnData :=
  writes.foldl (fun _ w => observeWrite w) none

/-- RuntimeCpi + RuntimeReturnData form 6, trace presentation of the existing
row (trust-rows:227-231). `writes` is the actual validator callee trace,
including nested calls. It starts AFTER clear; errors propagate unchanged.
This is a contract hypothesis, not a realisation fed with verifier bytes. -/
def _root_.AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites
    (writes : InvocationWrites) : Prop :=
  ∀ instruction infos,
    AspisX2.account_write.invoke_for_return_data_v1 instruction infos = do
      let r ← writes instruction infos
      match r with
      | .Err e => .ok (.Err e)
      | .Ok ws => .ok (.Ok (observeWrites ws))

/-- The separate form-5 boundary row (trust-rows:223-226). The trace here
is ONLY that atomic setter boundary, not a claim about the entire callee.
The program parameter must be the runtime's current program id. -/
def _root_.AspisContracts.RuntimeReturnData.paymentSetWrite
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites) : Prop :=
  ∀ program out, out.val.length ≤ 1024 →
    AspisX1.set_return_data_v1 out = .ok () →
    ∃ data : alloc.vec.Vec U8,
      data.slice.val = out.val ∧ setWrites program out = .ok [(program,data)]

theorem observe_last (prefix : ReturnWrites) (w : ReturnWrite) :
    observeWrites (prefix ++ [w]) = observeWrite w := by
  simp [observeWrites,List.foldl_append]

theorem observe_empty : observeWrites [] = none := by rfl

theorem observe_last_empty (prefix : ReturnWrites) (program : solana_pubkey.Pubkey)
    (data : alloc.vec.Vec U8) (h : data.slice.val = []) :
    observeWrites (prefix ++ [(program,data)]) = none := by
  rw [observe_last]
  simp [observeWrite,h]

/-- 792-byte outputs are nonempty and fit the 1024-byte runtime bound,
without a platform-word-width hypothesis. -/
theorem payment_return_shape (prefix : ReturnWrites) (program : solana_pubkey.Pubkey)
    (bytes : Array U8 792#usize) (data : alloc.vec.Vec U8)
    (hbytes : data.slice.val = bytes.val) :
    observeWrites (prefix ++ [(program,data)]) = some (program,data) ∧
    data.slice.val.length = 792 ∧ data.slice.val.length ≤ 1024 := by
  have hlen : data.slice.val.length = 792 := by rw [hbytes]; exact bytes.property
  have hn : data.slice.val.isEmpty = false := by
    cases hl : data.slice.val <;> simp_all
  rw [observe_last]
  exact ⟨by simp [observeWrite,hn],hlen,by omega⟩

/-- Conditional RETURN assembly from the actual last-setter event. Neither
successful source computation nor form 5 alone supplies `trace`: its deployed
execution instance is P1ACC-JOIN-EXEC/RETURN-LAST, explicitly open below. -/
theorem payment_return_from_trace
    (writes : InvocationWrites)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (instruction : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (prefix : ReturnWrites) (bytes : Array U8 792#usize) (data : alloc.vec.Vec U8)
    (trace : writes instruction infos = .ok (.Ok (prefix ++ [(instruction.program_id,data)])))
    (hbytes : data.slice.val = bytes.val) :
    AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
      .ok (.Ok (some (instruction.program_id,data))) := by
  rw [boundary,trace]
  simp only [bind_ok]
  rw [(payment_return_shape prefix instruction.program_id bytes data hbytes).1]

/-- The unfiltered helper's operational event and concrete verifier graph.
Source execution is still an antecedent; deployment identity is not inferred
from an executable flag. No free VerifierAccepts or filtered invoke is used. -/
theorem payment_runtime_graph (dc : DataCells) (lc : LamportCells)
    (writes : InvocationWrites)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
    (instruction : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (prefix : ReturnWrites) (bytes : Array U8 792#usize) (data : alloc.vec.Vec U8)
    (hp : AspisX1.r1_pool_adapter.process instruction.program_id (paymentCpiEntry dc lc infos)
      instruction.data.slice = .ok (.Ok (some bytes)))
    (h : AspisX1.process_r1_cost_probe_instruction instruction.program_id (paymentCpiEntry dc lc infos)
      instruction.data.slice = .ok (.Ok ()))
    (trace : writes instruction infos = .ok (.Ok (prefix ++ [(instruction.program_id,data)])))
    (hbytes : data.slice.val = bytes.val) :
    AspisX2.account_write.invoke_for_return_data_v1 instruction infos =
      .ok (.Ok (some (instruction.program_id,data))) ∧
    ConcreteVerifierAccepts dc lc instruction infos (some (instruction.program_id,data)) ∧
    AspisX1.set_return_data_v1 (Array.to_slice bytes) = .ok () := by
  exact ⟨payment_return_from_trace writes boundary instruction infos prefix bytes data trace hbytes,
    concrete_of_execution dc lc instruction infos bytes data hp h hbytes,
    (AspisRefine.Adapter.instruction_emits_buffer _ _ _ bytes hp h).2⟩

#print axioms observe_last
#print axioms observe_empty
#print axioms observe_last_empty
#print axioms payment_return_shape
#print axioms payment_return_from_trace
#print axioms payment_runtime_graph
end AspisRefine.Payment
end
