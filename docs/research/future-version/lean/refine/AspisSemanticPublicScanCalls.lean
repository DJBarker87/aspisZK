import AspisSemanticPublicFrontierCanonical
import BindValidationPayment
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] r0.Public.public_bytes.fields r0.Public.public_bytes.frontier

/-- The successful native transfer serializer reached every canonical field scan. -/
theorem public_transfer_scan_calls
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1) (t : Transition)
    (out : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes (.Transfer p t)=.ok (.Ok out)) :
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.anchor_root)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.nullifier)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice (Array.make 1#usize [p.asset_id]))=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.recipient_commitment)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.change_commitment)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.frontier before t.live_snapshot.frontier=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice t.candidate_afterstate.next_root)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.frontier before t.candidate_afterstate.next_frontier=.ok (.Ok u,after)) := by
  simp only [r0.Public.public_bytes,r0.Public.semantic,private_public,bind_ok] at h
  trace_success h
  all_goals (simp only [lift,Result.ok.injEq] at *; subst_vars)
  all_goals (repeat' apply And.intro)
  all_goals (exact ⟨_,_,_,by assumption⟩)
#print axioms public_transfer_scan_calls

/-- The successful native withdrawal serializer reached every canonical field scan. -/
theorem public_withdrawal_scan_calls
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1) (t : Transition)
    (out : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes (.Withdrawal p t)=.ok (.Ok out)) :
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.anchor_root)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.nullifier)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice (Array.make 1#usize [p.asset_id]))=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice p.change_commitment)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice (Array.make 1#usize [p.amount]))=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.frontier before t.live_snapshot.frontier=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.fields before (Array.to_slice t.candidate_afterstate.next_root)=.ok (.Ok u,after)) ∧
    (∃ before after u, r0.Public.public_bytes.frontier before t.candidate_afterstate.next_frontier=.ok (.Ok u,after)) := by
  simp only [r0.Public.public_bytes,r0.Public.semantic,withdrawal_public,bind_ok] at h
  trace_success h
  all_goals (simp only [lift,Result.ok.injEq] at *; subst_vars)
  all_goals (repeat' apply And.intro)
  all_goals (exact ⟨_,_,_,by assumption⟩)
#print axioms public_withdrawal_scan_calls
end AspisRefine.Semantic
