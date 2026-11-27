import AspisX2.Funs

/-! Successful find/create projection of the adopted SdkAddressDerivation
row, for ANY seed count (the existing two-seed poolFindCreate specialization
is insufficient for a root page). This is not a SHA-256/off-curve proof.
It fixes no successful address by assumption and asserts no find success. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkAddressDerivation.poolFind10 : Prop :=
  ∀ seeds program key bump,
    solana_pubkey.Pubkey.find_program_address seeds program = .ok (key,bump) →
    ∀ extended,
    extended.val = seeds.val ++ [Array.to_slice (Array.make 1#usize [bump])] →
    solana_pubkey.Pubkey.create_program_address extended program = .ok (.Ok key)

#print axioms AspisContracts.SdkAddressDerivation.poolFind10
end AspisX2
