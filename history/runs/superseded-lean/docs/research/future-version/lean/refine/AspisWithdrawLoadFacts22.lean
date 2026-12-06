import AspisWithdrawDispatch22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

/-- Plain successful-loop canonicality target. There is no account, key,
borrow, runtime or helper-success observation in this target. -/
def InvariantCanonicalGoal22 : Prop :=
  ∀ (bytes : Slice U8) (index : U64) (frontier : Frontier12) (failure : U8),
    pair_forest.decode_lane_bytes_from_program_invariant_v1_loop bytes index
      (Array.repeat 20#usize (Array.repeat 8#usize aspis_core.field.M31.ZERO)) 0#u8 0#usize =
        .ok (frontier,failure) → failure ≠ 1#u8 → failure ≠ 2#u8 → CanonicalNodes12 frontier

/-- Successful invariant decoding exposes the scalar lane domain and the
plain frontier result, rather than assuming a successful account helper. -/
theorem invariant_fields22 (target : InvariantCanonicalGoal22)
    (bytes : Slice U8) (master : solana_pubkey.Pubkey) (id bump : U8) (lane : Lane12)
    (success : pair_forest.decode_lane_bytes_from_program_invariant_v1 bytes master id bump = .ok (.Ok lane)) :
    lane.lane_id = id ∧ CanonicalNodes12 lane.tree.frontier := by
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1 at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    refine ⟨rfl,?_⟩
    apply target <;> assumption

/-- Necessary field facts for the SAME accepted load. -/
theorem load_fields22 (target : InvariantCanonicalGoal22)
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) :
    inputs.lane.lane_id = inputs.output_lane ∧
    CanonicalNodes12 inputs.lane.tree.frontier ∧
    aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1
      (match inputs.request.public with | .Withdrawal p => p.nullifier | .PrivateTransfer p => p.nullifier) =
      .ok (.Ok inputs.output_lane) := by
  have laneFacts : ∀ id lane,
      pair_forest.decode_terminal_lane_box_v1 pool (a 0).key id (a 2) = .ok (.Ok lane) →
      lane.lane_id = id ∧ CanonicalNodes12 lane.tree.frontier := by
    intro id lane observed
    unfold pair_forest.decode_terminal_lane_box_v1 at observed
    accepted_steps observed
    all_goals
      have same := core.result.Result.Ok.inj (Result.ok_injective observed)
      cases same
      rename_i inner
      unfold pair_forest.decode_lane_account_from_program_invariant_v1 at inner
      accepted_steps inner
      all_goals apply invariant_fields22 target; assumption
  unfold pair_forest.load_terminal_inputs_v1 at success
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  simp only [at0,at2,bind_ok] at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    obtain ⟨lid,nodes⟩ := laneFacts _ _ (by assumption)
    refine ⟨lid,nodes,?_⟩
    have routed : ∃ n, aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok n ∧ aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 n =
          .ok (.Ok inputs.output_lane) := by
      rw [←same]
      refine ⟨_,by assumption,?_⟩
      eapply mapped_source_ok10 <;> assumption
    rw [←same] at routed
    obtain ⟨n,hn,ho⟩ := routed
    simp only [aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier] at hn
    have eq := Result.ok_injective hn
    rw [←eq] at ho
    exact ho

#print axioms InvariantCanonicalGoal22
#print axioms invariant_fields22
#print axioms load_fields22
end AspisRefine.BorrowFix22
end
