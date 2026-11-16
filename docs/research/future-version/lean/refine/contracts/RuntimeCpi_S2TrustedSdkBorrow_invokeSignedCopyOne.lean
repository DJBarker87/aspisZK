import contracts.RuntimeCpi_poolFrame

/-! RuntimeCpi + S2TrustedSdkBorrow, form 4 (Pool trust map, research
3dbb6b35d88): one signed invocation, then one named passed account copied by
value. The copy is the refreshed owner/lamports/data. The `before` supplied to
an occurrence is its predecessor's post-state (successive-call clause).
No System instruction behaviour or handler correctness is included here. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev SignedCopyOneSemantics := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → Slice (Slice (Slice U8)) → Usize →
  Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError)

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne
    (execute : SignedCopyOneSemantics) : Prop :=
  ∀ instruction infos seeds index,
    account_write.invoke_signed_copy_v1 instruction infos seeds index =
      execute instruction infos seeds index

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState
    (execute : SignedCopyOneSemantics) (post : SignedInvocationPostState) : Prop :=
  ∀ instruction infos seeds index copy account before,
    execute instruction infos seeds index = .ok (.Ok copy) →
    Slice.index_usize infos index = .ok account →
    post instruction infos seeds before account.key = copy

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame
    (execute : SignedCopyOneSemantics) (post : SignedInvocationPostState) : Prop :=
  ∀ instruction infos seeds index copy before,
    execute instruction infos seeds index = .ok (.Ok copy) →
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos seeds before key = before key

#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame
#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne
#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState
end AspisX2
