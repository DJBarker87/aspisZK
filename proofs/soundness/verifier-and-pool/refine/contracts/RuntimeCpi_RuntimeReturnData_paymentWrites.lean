import AspisPaymentReturnCell

namespace AspisX2
open Aeneas Aeneas.Std AspisRefine.Payment

/-- RuntimeCpi + RuntimeReturnData form 6, trace presentation of the existing
row (trust-rows:227-231). `writes` is the actual validator callee trace,
including nested calls. It starts AFTER clear; errors propagate unchanged.
This is a contract hypothesis, not a realisation fed with verifier bytes. -/
def _root_.AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites
    (writes : InvocationWrites) : Prop :=
  ∀ instruction infos,
    account_write.invoke_for_return_data_v1 instruction infos = do
      let r ← writes instruction infos
      match r with
      | .Err e => .ok (.Err e)
      | .Ok ws => .ok (.Ok (observeWrites ws))

#print axioms AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites
end AspisX2
