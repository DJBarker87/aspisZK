import AspisSemanticPublicScanCalls
import BindPublicEmission
import BindValidatedPublic
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Canonicality from the actual successful array serialization call. -/
theorem public_serialized_array_canonical {N : Usize} (a : Array aspis_core.field.M31 N)
    (h : ∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice a)=.ok (.Ok u,after)) :
    ∀ x ∈ a.val, CanonM31 x := by
  obtain ⟨before,after,u,h⟩ := h
  cases u
  simpa only [Array.to_slice,Slice.from_val] using public_fields_canonical before after (Array.to_slice a) h

/-- Canonicality from the actual successful frontier serialization call. -/
theorem public_serialized_frontier_canonical (a : FrontierArray)
    (h : ∃ before after u, r0.Public.public_bytes.frontier before a=.ok (.Ok u,after)) :
    ∀ j, ∀ x ∈ (arrayAt a j).val, CanonM31 x := by
  obtain ⟨before,after,u,h⟩ := h
  cases u
  exact public_frontier_canonical before after a h

/-- Relayer v2 (stage 7): the serializer validates the fee first, so its success gives the
fee bound and the canonical-zero rule. -/
theorem public_transfer_fee_from_success
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1) (t : Transition)
    (out : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes (.Transfer p t)=.ok (.Ok out)) :
    p.fee_amount.val < 2 ^ 30 ∧ CanonicalFee p.fee_amount p.fee_payout_token_account := by
  apply BindValidation.fee_facts_of_validate_fee
  simp only [r0.Public.public_bytes,r0.Public.semantic,private_public,bind_ok] at h
  obtain ⟨r,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  rcases r with u | e
  · exact hr
  · exfalso
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem public_withdrawal_fee_from_success
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) (t : Transition)
    (out : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes (.Withdrawal p t)=.ok (.Ok out)) :
    p.fee_amount.val < 2 ^ 30 ∧ CanonicalFee p.fee_amount p.fee_payout_token_account := by
  apply BindValidation.fee_facts_of_validate_fee
  simp only [r0.Public.public_bytes,r0.Public.semantic,withdrawal_public,bind_ok] at h
  obtain ⟨r,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
  rcases r with u | e
  · exact hr
  · exfalso
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      r0.Public.public_bytes.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
#print axioms public_transfer_fee_from_success
#print axioms public_withdrawal_fee_from_success

/-- All original public and transition field domains follow from serializer success. -/
theorem public_transfer_canonical_from_success
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1) (t : Transition)
    (out : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes (.Transfer p t)=.ok (.Ok out)) :
    (∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x) ∧ CanonTransitionBytes t := by
  obtain ⟨ha,hn,has,hr,hc,hf,hroot,hf2⟩ := public_transfer_scan_calls p t out h
  have ca := public_serialized_array_canonical p.anchor_root ha
  have cn := public_serialized_array_canonical p.nullifier hn
  have cid := public_serialized_array_canonical (Array.make 1#usize [p.asset_id]) has
  have cc := public_serialized_array_canonical p.change_commitment hc
  have cr := public_serialized_array_canonical p.recipient_commitment hr
  have cf := public_serialized_frontier_canonical t.live_snapshot.frontier hf
  have croot := public_serialized_array_canonical t.candidate_afterstate.next_root hroot
  have cf2 := public_serialized_frontier_canonical t.candidate_afterstate.next_frontier hf2
  refine ⟨?_,cf,croot,cf2⟩
  intro x hx
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with (((ha | hn) | has) | hr) | hc
  · exact ca x ha
  · exact cn x hn
  · subst x
    exact cid p.asset_id (by simp [Array.make])
  · exact cr x hr
  · exact cc x hc
#print axioms public_transfer_canonical_from_success

/-- All original public and transition field domains follow from serializer success. -/
theorem public_withdrawal_canonical_from_success
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) (t : Transition)
    (out : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes (.Withdrawal p t)=.ok (.Ok out)) :
    (∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x) ∧ CanonTransitionBytes t := by
  obtain ⟨ha,hn,has,hc,hamt,hf,hroot,hf2⟩ := public_withdrawal_scan_calls p t out h
  have ca := public_serialized_array_canonical p.anchor_root ha
  have cn := public_serialized_array_canonical p.nullifier hn
  have cid := public_serialized_array_canonical (Array.make 1#usize [p.asset_id]) has
  have cc := public_serialized_array_canonical p.change_commitment hc
  have camt := public_serialized_array_canonical (Array.make 1#usize [p.amount]) hamt
  have cf := public_serialized_frontier_canonical t.live_snapshot.frontier hf
  have croot := public_serialized_array_canonical t.candidate_afterstate.next_root hroot
  have cf2 := public_serialized_frontier_canonical t.candidate_afterstate.next_frontier hf2
  refine ⟨?_,cf,croot,cf2⟩
  intro x hx
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with (((ha | hn) | has) | hc) | hamt
  · exact ca x ha
  · exact cn x hn
  · subst x
    exact cid p.asset_id (by simp [Array.make])
  · exact cc x hc
  · subst x
    exact camt p.amount (by simp [Array.make])
#print axioms public_withdrawal_canonical_from_success

#print axioms public_serialized_array_canonical
#print axioms public_serialized_frontier_canonical
end AspisRefine.Semantic
