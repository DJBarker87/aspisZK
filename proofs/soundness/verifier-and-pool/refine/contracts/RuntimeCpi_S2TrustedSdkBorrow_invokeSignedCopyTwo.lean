import AspisX2.Funs

/-! Pool trust map research 3dbb6b35d88, RuntimeCpi + S2TrustedSdkBorrow,
form 4. account_write.rs:158-190 invokes signed, propagates its error,
then copies owner/lamports/data at `first` and `second`, propagating borrow
errors. `executeAndCopy` denotes precisely that runtime operation, with
refreshed post-CPI account memory; it is not a token-transfer specification.
No amount, mint, destination, or Aspis validation condition is in this row.
The Pool caller proves those checks. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev SignedCopyTwoSemantics := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → Slice (Slice (Slice U8)) →
  Usize → Usize → Result (core.result.Result
    (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo
    (executeAndCopy : SignedCopyTwoSemantics) : Prop :=
  ∀ instruction infos seeds first second,
    account_write.invoke_signed_copy_two_v1 instruction infos seeds first second =
      executeAndCopy instruction infos seeds first second

#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo
end AspisX2
