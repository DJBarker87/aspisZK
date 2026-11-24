import AspisWithdrawV1Class124
import AspisMasterCodec64
import AspisCheckpointPlanFirst82

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix121
open AspisRefine.BorrowFix53
open AspisRefine.BorrowFix24 AspisRefine.BorrowFix22 AspisRefine.BorrowFix46 AspisRefine.PoolHash52 AspisRefine.BorrowFix52 AspisRefine.BorrowFix51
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

open AspisRefine.BorrowFix60 AspisRefine.BorrowFix64 AspisRefine.BorrowFix82 AspisRefine.PoolHash59
def checkpoint_withdraw_class125 (lanes : Array LaneState59 8#usize)
    (lseqB : ∀ n ∈ (laneSequences82 lanes).val, n.val ≤ 1048576) :=
  tx_class124_withdrawalV1 0#u64 (laneSequences82 lanes) 1#u64 (laneSequences82 lanes)
    (by decide) lseqB (by decide) lseqB master_codec64

#print axioms checkpoint_withdraw_class125
end AspisRefine.BorrowFix121
end
