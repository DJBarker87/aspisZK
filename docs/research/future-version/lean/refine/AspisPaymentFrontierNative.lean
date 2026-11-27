import AspisPaymentFrontierImage

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisRefine.Pool

/-- The two writers have the same one-step action on a symbolic iterator. -/
theorem frontier_body_agreement
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array U32 8#usize)))
    (bytes : Array U8 688#usize) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body iter bytes =
    AspisX2.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body iter bytes := by
  unfold AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body
    AspisX2.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body
  simp only [verifier_digest_image,digest_encoder_returns]
  all_goals rfl

/-- Congruence of the actual loop combinator; no seeded loop is reduced. -/
theorem frontier_loop_agreement
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array U32 8#usize)))
    (bytes : Array U8 688#usize) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop iter bytes =
    AspisX2.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop iter bytes := by
  unfold AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
    AspisX2.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
  apply congrArg (fun step => loop step (iter,bytes))
  funext state
  rcases state with ⟨it,b⟩
  exact frontier_body_agreement it b

/-- Both emitted writers use the previously proved bounded twenty-step image. -/
theorem verifier_frontier_image (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
      (frontierIter a 0#usize) bytes = .ok (frontierImage a bytes) :=
  (frontier_loop_agreement _ bytes).trans (frontier_encode_image a bytes)

/-- The literal zero iterator produced by Slice::iter has that same image. -/
theorem verifier_frontier_image_native (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) :
    AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
      ⟨⟨Array.to_slice a,0⟩,0#usize⟩ bytes = .ok (frontierImage a bytes) := by
  have hit : (⟨⟨Array.to_slice a,0⟩,0#usize⟩ :
      core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Array U32 8#usize))) =
      frontierIter a 0#usize := by
    simp only [frontierIter,UScalar.ofNatCore_val_eq]
  exact (congrArg
    (fun iter => AspisX1.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop iter bytes)
    hit).trans (verifier_frontier_image a bytes)

#print axioms frontier_body_agreement
#print axioms frontier_loop_agreement
#print axioms verifier_frontier_image
#print axioms verifier_frontier_image_native
end AspisRefine.Payment.Codecs
