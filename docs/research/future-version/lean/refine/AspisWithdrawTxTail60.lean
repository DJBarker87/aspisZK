import AspisWithdrawClass53
import AspisTxWithdrawV1_42

/-! Round 60. The transaction-class conjunct of the withdrawal class statement as a definition (the statement is the round 56 conjunct, unchanged). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix60
open AspisRefine.BorrowFix53
open AspisRefine.BorrowFix24 AspisRefine.BorrowFix22 AspisRefine.BorrowFix46 AspisRefine.BorrowFix52 AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix25
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.Pool.VaultCons.Trace6
attribute [local instance] Classical.propDecidable

/-- Round 60. The transaction-class conjunct of `tx_class60_withdrawalV1`, stated once for a root execution `root` (the statement of round 56, same text). -/
def TxTail60 (pool token system : solana_pubkey.Pubkey) (a12 : solana_pubkey.Pubkey) (root : Execution21) : Prop :=
  ∀ (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)),
  (∀ nk d, nonce = some (nk, d) → (root.pre nk).copied_owner = system) →
  ∀ (initial : account_write.AccountCopyV1),
  TxClass51 pool token a12 initial (TxOf42 root (Preimage42 root.pre fp prior nonce)) (Rss42 token root)

end AspisRefine.BorrowFix60
end
