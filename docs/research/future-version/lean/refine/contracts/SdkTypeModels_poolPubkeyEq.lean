import AspisX2.Funs

/-! Pool SdkTypeModels (HM-A), Pubkey PartialEq::eq. solana-pubkey 2.4.0
src/lib.rs derives PartialEq for the 32-byte value. The same contract as the
verifier item, resolved inside the Pool namespace for packaging stability. -/
namespace AspisX2
open Aeneas Aeneas.Std Classical
noncomputable section

def _root_.AspisContracts.SdkTypeModels.poolPubkeyEq : Prop :=
  ∀ p q, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq p q = .ok (decide (p = q))

#print axioms AspisContracts.SdkTypeModels.poolPubkeyEq
end
end AspisX2
