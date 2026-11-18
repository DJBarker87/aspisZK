import contracts.SdkTypeModels_poolPubkeyBytes

/-! Adopted SdkTypeModels, Pubkey::as_ref is the same 32 bytes returned by
Pubkey::to_bytes. This is a fixed value contract, with no physical state. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkTypeModels.poolAsRef10 : Prop :=
  ∀ key bytes, solana_pubkey.Pubkey.to_bytes key = .ok bytes →
    solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref key = .ok (Array.to_slice bytes)

#print axioms AspisContracts.SdkTypeModels.poolAsRef10
end AspisX2
