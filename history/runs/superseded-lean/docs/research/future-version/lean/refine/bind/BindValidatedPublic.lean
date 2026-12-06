import BindValidationTransition
import AspisSemanticPublic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic.BindValidation
open Aeneas Aeneas.Std AspisX1 AspisR1
open aspis_statement.pool_v1
open AspisRefine.Relation (bind_ok_inv)
open BindPublicEmission

theorem validated_transfer_preconditions
    (c : pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (h : pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      (.PrivateTransfer c p) = .ok (.Ok ())) :
    (∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
      p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x) ∧
    CanonTransitionBytes c.lane_transition := by
  simp only [pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1,
    pair_forest_terminal.PoolV1PairForestTerminalStatementV1.common, bind_ok] at h
  have hp : ∃ out, payment_relation.encode_pool_v1_private_transfer_public_v1 p = .ok (.Ok out) := by
    trace_success h
    all_goals (subst_vars; exact ⟨_, by assumption⟩)
  have ht : ∃ input output,
      pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 c.lane_transition input = .ok (.Ok (),output) := by
    trace_success h
    all_goals (subst_vars; exact ⟨_, _, by assumption⟩)
  obtain ⟨out,hp⟩ := hp
  obtain ⟨input,output,ht⟩ := ht
  exact ⟨BindValidation.transfer_canonical _ (transfer_encoder_validated _ _ hp),
    transition_canonical _ _ _ ht⟩

theorem validated_withdrawal_preconditions
    (c : pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (h : pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      (.Withdrawal c p) = .ok (.Ok ())) :
    (∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++
      p.change_commitment.val ++ [p.amount], CanonM31 x) ∧
    CanonTransitionBytes c.lane_transition ∧ absM31 p.amount ≠ 0 := by
  simp only [pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1,
    pair_forest_terminal.PoolV1PairForestTerminalStatementV1.common, bind_ok] at h
  have hp : ∃ out, payment_relation.encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok out) := by
    trace_success h
    all_goals (subst_vars; exact ⟨_, by assumption⟩)
  have ht : ∃ input output,
      pair_tree_profile.encode_pool_v1_pair_late_public_statement_v1 c.lane_transition input = .ok (.Ok (),output) := by
    trace_success h
    all_goals (subst_vars; exact ⟨_, _, by assumption⟩)
  obtain ⟨out,hp⟩ := hp
  obtain ⟨input,output,ht⟩ := ht
  have hc := BindValidation.withdrawal_canonical _ (withdrawal_encoder_validated _ _ hp)
  exact ⟨hc.1, transition_canonical _ _ _ ht, hc.2⟩

/-- Checked abstraction uses the entire emitted byte string. -/
theorem abstract_serialized (pub : EmittedPublic) (out : alloc.vec.Vec U8)
    (he : pair_forest_semantic_terminal.r0.Public.public_bytes pub = .ok (.Ok out))
    (hb : 75 + (out.val.map byteAbs).length ≤ SelectedTranscriptParams.L) :
    ∃ mpub, absPublic pub = .ok (some mpub) ∧
      mpub.pubBytes = out.val.map byteAbs ∧ mpub.tag = 2 := by
  obtain ⟨mpub,hm⟩ := (publicOfBytes_domain _).mpr hb
  have hv := publicOfBytes_values _ mpub hm
  refine ⟨mpub, ?_, hv⟩
  have hf : (fun b : U8 =>
      (⟨b.val, by have := U8.le_max b; change b.val ≤ 255 at this; omega⟩ :
        AspisV8R19.DuplexFrames.Byte)) = byteAbs := by
    funext b
    apply Fin.ext
    rfl
  rw [absPublic, he, bind_ok, hf]
  exact congrArg Result.ok hm

/-- Complete transfer public endpoint on the validated terminal domain. -/
theorem validated_transfer
    (c : pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (h : pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      (.PrivateTransfer c p) = .ok (.Ok ())) :
    ∃ mpub, absPublic (.Transfer p c.lane_transition) = .ok (some mpub) ∧
      (∃ decoded, SemanticPublicWire.parsePublic mpub.pubBytes = some decoded) ∧ mpub.tag = 2 := by
  obtain ⟨hc,ht⟩ := validated_transfer_preconditions c p h
  obtain ⟨out,he,hb⟩ := public_transfer_model_bytes p c.lane_transition hc ht
  have hbound : 75 + (out.val.map byteAbs).length ≤ SelectedTranscriptParams.L := by
    rw [hb, SemanticPublicWireRoundTrip.encode_length]
    simp only [transferWire, SemanticPublicWireRoundTrip.encodeDestination_length]
    decide
  obtain ⟨mpub,ha,hbytes,htag⟩ := abstract_serialized _ out he hbound
  refine ⟨mpub,ha,⟨SemanticPublicWire.toPublic (transferWire p c.lane_transition), ?_⟩,htag⟩
  rw [hbytes,hb]
  exact SemanticPublicWireRoundTrip.parsePublic_encode _ (BindPublicEmission.transfer_canonical p c.lane_transition)

/-- Complete withdrawal public endpoint on the validated terminal domain. -/
theorem validated_withdrawal
    (c : pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (h : pair_forest_terminal.validate_pool_v1_pair_forest_terminal_statement_v1
      (.Withdrawal c p) = .ok (.Ok ())) :
    ∃ mpub, absPublic (.Withdrawal p c.lane_transition) = .ok (some mpub) ∧
      (∃ decoded, SemanticPublicWire.parsePublic mpub.pubBytes = some decoded) ∧ mpub.tag = 2 := by
  obtain ⟨hc,ht,hn⟩ := validated_withdrawal_preconditions c p h
  obtain ⟨out,he,hb⟩ := public_withdrawal_model_bytes p c.lane_transition hc ht
  have hbound : 75 + (out.val.map byteAbs).length ≤ SelectedTranscriptParams.L := by
    rw [hb, SemanticPublicWireRoundTrip.encode_length]
    simp only [withdrawalWire, SemanticPublicWireRoundTrip.encodeDestination_length]
    decide
  obtain ⟨mpub,ha,hbytes,htag⟩ := abstract_serialized _ out he hbound
  refine ⟨mpub,ha,⟨SemanticPublicWire.toPublic (withdrawalWire p c.lane_transition), ?_⟩,htag⟩
  rw [hbytes,hb]
  exact SemanticPublicWireRoundTrip.parsePublic_encode _ (BindPublicEmission.withdrawal_canonical p c.lane_transition hn)

#print axioms validated_transfer
#print axioms validated_withdrawal
#print axioms validated_transfer_preconditions
#print axioms validated_withdrawal_preconditions
#print axioms abstract_serialized
end AspisRefine.Semantic.BindValidation
