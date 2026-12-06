import contracts.RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyTwo

/-! RuntimeCpi + S2TrustedSdkBorrow, grammar form 4, trust rows research
3dbb6b35d88 (account_write.rs:158-190 at 3df10bfced17).
`postData instruction infos seeds` interprets the data bytes in the actual
post-invocation account state for this execution. Successful copies contain
those bytes at the two passed indices. Runtime refresh is the validator's
solana-program-runtime cpi.rs:1234; shared-borrow copying is the pinned
account_write body. This is only the data projection of the row: no token
semantics, key authentication, writable-set/frame, or model step is assumed.
The interpretation must be instantiated with the physical execution; the
emitted opaque operation alone does not provide that instantiation. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev InvocationPostData := solana_instruction.Instruction →
  Slice solana_account_info.AccountInfo → Slice (Slice (Slice U8)) →
  solana_pubkey.Pubkey → Slice U8

def _root_.AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData
    (executeAndCopy : SignedCopyTwoSemantics) (postData : InvocationPostData) : Prop :=
  ∀ instruction infos seeds first second v d a b,
    executeAndCopy instruction infos seeds first second = .ok (.Ok (v,d)) →
    Slice.index_usize infos first = .ok a →
    Slice.index_usize infos second = .ok b →
    v.copied_data.deref = postData instruction infos seeds a.key ∧
    d.copied_data.deref = postData instruction infos seeds b.key

#print axioms AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData
end AspisX2
