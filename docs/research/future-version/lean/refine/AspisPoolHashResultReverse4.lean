import AspisPoolHashResultComponents4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisRefine.Pool AspisRefine.Payment.Codecs
open AspisRefine.PoolHash1

def verifierResult4 (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1) :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1 :=
  ⟨(match r.transition_kind with | .PrivateTransfer => .PrivateTransfer | .Withdrawal => .Withdrawal),
    r.master_account,r.selected_lane_account,r.output_lane,r.nullifier,
    ⟨r.verified_afterstate.next_pair_index,r.verified_afterstate.next_root,r.verified_afterstate.next_frontier⟩⟩

theorem verifier_result_covers4 (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1) :
    poolPoolV1PairForestTerminalResultV1 (verifierResult4 r) = r := by
  cases r with
  | mk kind master lane output nullifier afterstate =>
    cases kind <;> cases afterstate <;> rfl

theorem map_decoded_success4 {α β ε δ : Type} (f : α → β) (g : ε → δ)
    (action : Result (core.result.Result α ε)) (b : β)
    (h : mapDecoded f g action = .ok (.Ok b)) :
    ∃ a, action = .ok (.Ok a) ∧ f a = b := by
  unfold mapDecoded at h
  obtain ⟨inner,he,h⟩ := bind_ok_inv _ _ _ h
  cases inner with
  | Err e => simp at h
  | Ok a => exact ⟨a,he,core.result.Result.Ok.inj (Result.ok_injective h)⟩

theorem result_validation_reverse4
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (h : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_result
      (poolPoolV1PairForestTerminalResultV1 r) = .ok (.Ok ())) :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.validate_result r = .ok (.Ok ()) := by
  obtain ⟨hm,hl,routed⟩ := pool_result_bindings4 _ h
  obtain ⟨a,encoded⟩ := result_afterstate4 _ h
  have validated2 := pool_afterstate_encoded_valid4 _ a encoded
  have validated1 := afterstate_validation_reverse4 r.verified_afterstate validated2
  have encoded1 := afterstate_encode_wire r.verified_afterstate validated1
  have routeAgreement := output_lane_agreement r.nullifier
  simp only [poolPoolV1PairForestTerminalResultV1] at routed hm hl
  rw [routed] at routeAgreement
  obtain ⟨output,routed1,same⟩ := map_decoded_success4 _ _ _ _ routeAgreement.symm
  change output = r.output_lane at same
  subst output
  unfold AspisX1.aspis_statement.pool_v1.pair_forest_terminal.validate_result
  simp only [hm,hl,Bool.false_eq_true,ite_false,routed1,encoded1,bind_ok,bne_self_eq_false,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms verifier_result_covers4
#print axioms map_decoded_success4
#print axioms result_validation_reverse4
end AspisRefine.PoolHash4
