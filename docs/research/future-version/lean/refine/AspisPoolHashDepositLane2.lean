import AspisPoolHashSingleOutput2
import AspisPoolDigestRoundtrip

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1
open aspis_statement.pool_v1.pair_forest_accounts

 theorem deposit_lane_success : DepositLaneGoal12 := by
  intro commitment hc
  obtain ⟨byte,hbyte,_⟩ := spec_result (Array.index_usize_spec
    (AspisRefine.Pool.digestEncoderBytes commitment) 0#usize (by scalar_tac))
  have first : first_canonical_byte commitment = .ok byte := by
    unfold first_canonical_byte
    rw [AspisRefine.Pool.digest_encoder_returns]
    simp only [bind_ok,hbyte]
  refine ⟨byte &&& 7#u8,?_,?_⟩
  · unfold pool_v1_pair_forest_deposit_lane_v1
    simp only [canonical_check commitment hc,bind_ok,ite_true,first,lift]
  · have hb : byte.val &&& 7 ≤ 7 := Nat.and_le_right
    scalar_tac

#print axioms deposit_lane_success
end AspisRefine.PoolHash2
end
