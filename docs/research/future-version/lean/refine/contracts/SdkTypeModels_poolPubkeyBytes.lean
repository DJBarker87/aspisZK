import AspisX2.Funs

/-! Pool SdkTypeModels, solana-pubkey 2.4.0: Pubkey is a 32-byte value;
new_from_array constructs that value and to_bytes returns it (lib.rs).
This is the inverse law for successful observations, not a PDA law. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.SdkTypeModels.poolPubkeyBytes : Prop :=
  (∀ key bytes, solana_pubkey.Pubkey.to_bytes key = .ok bytes →
    solana_pubkey.Pubkey.new_from_array bytes = .ok key) ∧
  (∀ bytes, ∃ key, solana_pubkey.Pubkey.new_from_array bytes = .ok key ∧
    solana_pubkey.Pubkey.to_bytes key = .ok bytes)

#print axioms AspisContracts.SdkTypeModels.poolPubkeyBytes
end AspisX2
