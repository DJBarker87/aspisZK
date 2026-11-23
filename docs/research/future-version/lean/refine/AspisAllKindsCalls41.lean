import AspisDepositLayer2Plug11
import AspisDepositLayer2Plug16

/-! Round 41. The two Pool-instruction counters `AspisRefine.BorrowFix11.PoolCalls11` (round 11,
used by the ExistingSamePage and withdrawal plugs) and `AspisRefine.BorrowFix16Plug.PoolCalls11`
(round 16, used by the fresh-page plugs) are definitionally the same recursion; this file proves
they agree on every execution tree, by induction, so that one statement can use either. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix41
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

theorem poolCalls_eq41 (pool : solana_pubkey.Pubkey) (e : Execution21) :
    AspisRefine.BorrowFix16Plug.PoolCalls11 pool e = AspisRefine.BorrowFix11.PoolCalls11 pool e := by
  induction e with
  | atom _ _ => rfl
  | call ix _ _ _ _ _ body ih =>
    simp only [AspisRefine.BorrowFix16Plug.PoolCalls11, AspisRefine.BorrowFix11.PoolCalls11, ih]
  | seq a b iha ihb =>
    simp only [AspisRefine.BorrowFix16Plug.PoolCalls11, AspisRefine.BorrowFix11.PoolCalls11, iha, ihb]

#print axioms poolCalls_eq41
end AspisRefine.BorrowFix41
end
