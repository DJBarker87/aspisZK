import AspisWithdrawCanonical20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Every successful invariant lane decoder returns a canonical root. -/
theorem invariant_root_canonical20 (data : Slice U8) (master : solana_pubkey.Pubkey)
    (id bump : U8) (lane : Lane12)
    (success : pair_forest.decode_lane_bytes_from_program_invariant_v1 data master id bump = .ok (.Ok lane)) :
    CanonicalWords11 lane.tree.root := by
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    apply digest_decode_canonical20
    assumption

/-- The account decoder's success retains the canonical root check. -/
theorem terminal_root_canonical20 (pool master : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (id : U8) (lane : Lane12)
    (success : pair_forest.decode_terminal_lane_box_v1 pool master id info = .ok (.Ok lane)) :
    CanonicalWords11 lane.tree.root := by
  unfold pair_forest.decode_terminal_lane_box_v1 at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    cases same
    rename_i observed
    unfold pair_forest.decode_lane_account_from_program_invariant_v1 at observed
    accepted_steps observed
    all_goals apply invariant_root_canonical20; assumption

/-- Derive the root property from the accepted load without changing its
witness statement or assuming an additional source-helper success. -/
theorem load_root_canonical20 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8)
    (inputs : pair_forest.TerminalInputsV1)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) :
    CanonicalWords11 inputs.lane.tree.root := by
  unfold pair_forest.load_terminal_inputs_v1 at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    apply terminal_root_canonical20
    assumption

#print axioms invariant_root_canonical20
#print axioms terminal_root_canonical20
#print axioms load_root_canonical20
end AspisRefine.BorrowFix20
end
