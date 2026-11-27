import AspisX1.Funs

/-! SdkTypeModels (HM-A), Pubkey PartialEq::eq, verifier trust map at research
3dbb6b35d88. solana-pubkey 2.4.0 src/lib.rs derives PartialEq for Pubkey's
32-byte value. This contract concerns equality of SDK values only.
-/
namespace AspisX1
open Aeneas Aeneas.Std Classical
noncomputable section

def _root_.AspisContracts.SdkTypeModels.pubkeyEq : Prop :=
  ∀ p q, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq p q =
    .ok (decide (p = q))
end
end AspisX1
