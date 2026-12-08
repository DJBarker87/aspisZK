import R2LEffectsContext
import R2LEffectsAscii

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Fixed PVSim.Prelude
set_option autoImplicit false

/-- These are two eight-byte constant encodings, not recurrence evaluations. -/
theorem mask_fingerprint_bytes :
    (core.num.U64.to_le_bytes PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1).val.map sourceByte =
      [110, 187, 13, 190, 26, 219, 126, 224] := by
  unfold PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1
  simp only [core.num.U64.to_le_bytes,Array.from_val]
  simp [BitVec.toLEBytes]
  all_goals decide

theorem layout_fingerprint_bytes :
    (core.num.U64.to_le_bytes PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1).val.map sourceByte =
      [78, 11, 129, 90, 254, 1, 96, 100] := by
  unfold PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1
  simp only [core.num.U64.to_le_bytes,Array.from_val]
  simp [BitVec.toLEBytes]
  all_goals decide

/-- Every digest and nonce: the native returned context bytes match the exact
privacy grammar, including both pinned fingerprints. -/
theorem context_model_bytes (statement nonce : State) :
    (contextEncoding (timedSourceContext (sourceState statement) (sourceState nonce))).val.map sourceByte =
      contextBytes statement nonce := by
  rw [context_encoding_bytes]
  simp only [timedSourceContext,List.map_append,List.map_cons,List.map_nil,
    sourceState_bytes,mask_fingerprint_bytes,layout_fingerprint_bytes,contextBytes]
  unfold STATE_ONLY_HIDING_CONTEXT_VERSION
  rfl

/-- Exact native precommit domain, decoded as the model's ASCII bytes. -/
theorem timed_binding_domain_bytes :
    timedBindingDomain.val.map sourceByte = ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" := by
  simp only [timedBindingDomain,Array.make_val,ascii,timed_domain_ascii_list]
  decide

/-- Successful source serialization and the actual source context encoder
suffice to bind the second native hash address to the model precommit frame. -/
theorem source_precommit_address
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (publicBytes : alloc.vec.Vec U8) (tag : U8) (statement nonce : State)
    (serialized : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub =
      ok (.Ok publicBytes)) :
    digestAddress (timedBindingParts publicBytes tag
      (contextEncoding (timedSourceContext (sourceState statement) (sourceState nonce)))) =
      (ExtraFrame.precommit (Compile.sourcePublic pub).pubBytes (sourceByte tag) statement nonce).address := by
  have publicEq : publicBytes.val.map sourceByte = (Compile.sourcePublic pub).pubBytes := by
    rw [Compile.source_public_bytes pub publicBytes serialized]
    exact List.map_congr_left (fun b _ => source_byte_model b)
  simp only [digestAddress,timedBindingParts,Array.to_slice,Array.make_val,Slice.from_val,
    List.flatMap_cons,List.flatMap_nil,alloc.vec.Vec.deref,List.map_cons,List.map_nil,
    List.append_nil,timed_binding_domain_bytes,publicEq,context_model_bytes,ExtraFrame.address,
    List.append_assoc]

end PTOP.R2L
end
