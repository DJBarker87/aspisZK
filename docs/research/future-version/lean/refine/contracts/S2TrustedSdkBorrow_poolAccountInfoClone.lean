import AspisX2.Funs

/-! Pool S2TrustedSdkBorrow, AccountInfo Clone. solana-account-info 2.3.0
AccountInfo derives Clone: key/owner references and flags are copied, data
and lamports Rc cells are shared (Rc::clone), not deep copied. Thus the
emitted value is unchanged; the back function is irrelevant to shared reads.
No data-read or token-account assertion is included. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone : Prop :=
  ∀ a b back, solana_account_info.AccountInfo.Insts.CoreCloneClone.clone a =
    .ok (b,back) → b = a

#print axioms AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone
end AspisX2
