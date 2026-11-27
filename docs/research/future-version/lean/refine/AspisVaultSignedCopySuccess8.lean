import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne

/-! RuntimeCpi + S2TrustedSdkBorrow, Pool external trust-map form 4.
Successful signed-copy wrappers propagate invoke_signed errors before copying.
This is only the invoke-success projection of account_write.rs, not a callee
semantics, configuration, endpoint, or copy-visibility assertion. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess : Prop :=
  (∀ ix infos seeds index copy,
    account_write.invoke_signed_copy_v1 ix infos seeds index = .ok (.Ok copy) →
    solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ())) ∧
  (∀ ix infos seeds first second copies,
    account_write.invoke_signed_copy_two_v1 ix infos seeds first second = .ok (.Ok copies) →
    solana_program.program.invoke_signed ix infos seeds = .ok (.Ok ()))

set_option pp.fullNames true
set_option pp.piBinderNames true
#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess
end AspisX2
