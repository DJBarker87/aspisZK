import AspisX2.Funs

/-! Pool SdkInstructionBuilders, solana-instruction 2.3.3 AccountMeta:
new(pubkey,is_signer) sets writable=true; new_readonly sets writable=false.
These are value constructors; no transfer or address property is assumed. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkInstructionBuilders.poolAccountMeta : Prop :=
  (∀ key signer, solana_instruction.account_meta.AccountMeta.new key signer =
    .ok {pubkey := key, is_signer := signer, is_writable := true}) ∧
  (∀ key signer, solana_instruction.account_meta.AccountMeta.new_readonly key signer =
    .ok {pubkey := key, is_signer := signer, is_writable := false})

#print axioms AspisContracts.SdkInstructionBuilders.poolAccountMeta
end AspisX2
