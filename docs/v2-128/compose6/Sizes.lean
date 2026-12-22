import compose6.Machine
import compose4.ReturnLength

open Aeneas Aeneas.Std V2.Funds2.RuntimeRows24
namespace V2.Compose.Codec
open AspisV2.aspis_statement.pool_v1.f5w24_types
open AspisV2.aspis_statement.poseidon24
open V2.Funds4.NativePoolHandlers24
theorem vTree : TREE_STATE_24_BYTES = .ok 848#usize := by
  unfold TREE_STATE_24_BYTES TREE_DEPTH_24 POSEIDON24_DIGEST_BYTES
  have h := tree_state_24_bytes_eq
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    AspisV2Pool.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES at h
  exact h
theorem vRequest : TERMINAL_REQUEST_24_BYTES = .ok 429#usize := by
  unfold TERMINAL_REQUEST_24_BYTES PAYMENT_STATEMENT_24_BYTES
  have h := V2.Funds2.MarkerUniqueness24.terminal_request_24_bytes_eq
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PAYMENT_STATEMENT_24_BYTES at h
  exact h
theorem vLane : LANE_ACCOUNT_24_BYTES = .ok 928#usize := by
  unfold LANE_ACCOUNT_24_BYTES LANE_HEADER_24_BYTES
  rw [vTree,bind_ok]
  exact usize_add_eq_ok _ _ _ rfl
theorem pLane : AspisV2Pool.aspis_statement.pool_v1.f5w24_types.LANE_ACCOUNT_24_BYTES = .ok 928#usize := by
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.LANE_ACCOUNT_24_BYTES
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.LANE_HEADER_24_BYTES
  rw [tree_state_24_bytes_eq,bind_ok]
  exact usize_add_eq_ok _ _ _ rfl
#print axioms pLane
#print axioms vLane
#print axioms vTree
#print axioms vRequest
end V2.Compose.Codec
