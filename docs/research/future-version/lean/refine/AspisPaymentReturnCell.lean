import contracts.RuntimeCpi_RuntimeReturnData_invokeForReturnData

set_option autoImplicit false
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

theorem observe_last (priorWrites : ReturnWrites) (w : ReturnWrite) :
    observeWrites (priorWrites ++ [w]) = observeWrite w := by
  simp [observeWrites,List.foldl_append]

theorem observe_empty : observeWrites [] = none := by rfl

theorem observe_last_empty (priorWrites : ReturnWrites) (program : solana_pubkey.Pubkey)
    (data : alloc.vec.Vec U8) (h : data.slice.val = []) :
    observeWrites (priorWrites ++ [(program,data)]) = none := by
  rw [observe_last]
  simp [observeWrite,h]

/-- 792-byte outputs are nonempty and fit the 1024-byte runtime bound,
without a platform-word-width hypothesis. -/
theorem payment_return_shape (priorWrites : ReturnWrites) (program : solana_pubkey.Pubkey)
    (bytes : Array U8 792#usize) (data : alloc.vec.Vec U8)
    (hbytes : data.slice.val = bytes.val) :
    observeWrites (priorWrites ++ [(program,data)]) = some (program,data) ∧
    data.slice.val.length = 792 ∧ data.slice.val.length ≤ 1024 := by
  have hlen : data.slice.val.length = 792 := by rw [hbytes]; exact bytes.property
  have hn : data.slice.val.isEmpty = false := by
    cases hs : data.slice.val with
    | nil => rw [hs] at hlen; simp at hlen
    | cons a rest => rfl
  rw [observe_last]
  exact ⟨by simp [observeWrite,hn],hlen,by omega⟩

#print axioms observe_last
#print axioms observe_empty
#print axioms observe_last_empty
#print axioms payment_return_shape
end AspisRefine.Payment
