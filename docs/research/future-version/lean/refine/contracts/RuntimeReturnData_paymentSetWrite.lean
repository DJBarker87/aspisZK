import AspisPaymentReturnCell
import AspisX1.Funs

namespace AspisX1
open Aeneas Aeneas.Std AspisRefine.Payment

/-- The separate form-5 boundary row (trust-rows:223-226). The trace here
is ONLY that atomic setter boundary, not a claim about the entire callee.
The program parameter must be the runtime's current program id. -/
def _root_.AspisContracts.RuntimeReturnData.paymentSetWrite
    (setWrites : solana_pubkey.Pubkey → Slice U8 → Result ReturnWrites) : Prop :=
  ∀ program out, out.val.length ≤ 1024 →
    set_return_data_v1 out = .ok () →
    ∃ data : alloc.vec.Vec U8,
      data.slice.val = out.val ∧ setWrites program out = .ok [(program,data)]

#print axioms AspisContracts.RuntimeReturnData.paymentSetWrite
end AspisX1
