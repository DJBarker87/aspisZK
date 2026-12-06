import AspisSemanticPublicSerialization
import AspisSemanticFieldBlockCodec
import AspisSemanticIndexCodec
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisR1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

def transferWire
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) : SemanticPublicWire.Wire :=
  .transfer {
    anchor := absDigest p.anchor_root
    nullifier := absDigest p.nullifier
    assetId := absM31 p.asset_id
    change := absDigest p.change_commitment
    nextPairIndex := absIndex t.live_snapshot.next_pair_index
    snapshotFrontier := absFrontier t.live_snapshot.frontier
    nextRoot := absDigest t.candidate_afterstate.next_root
    nextFrontier := absFrontier t.candidate_afterstate.next_frontier }
     (absDigest p.recipient_commitment)

/-- Pinned emitted bytes = the unchanged R1 semantic encoding plus every
binding byte. This equation makes no parsePublic claim. -/
theorem public_transfer_model_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Transfer p t) = .ok (.Ok out) ∧
      out.val.map byteAbs = SemanticPublicWire.encode (transferWire p t) ++
        p.pool.val.map byteAbs ++ p.deployment_domain.val.map byteAbs ++
        [0] := by
  obtain ⟨out, hout, hv⟩ := public_transfer_bytes p t hc ht
  refine ⟨out, hout, ?_⟩
  rw [hv]
  have hd0 := fieldArrayBytes_model p.anchor_root (by
    intro x hx
    apply hc x
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    aesop)
  have hd1 := fieldArrayBytes_model p.nullifier (by
    intro x hx
    apply hc x
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    aesop)
  have hd2 := fieldArrayBytes_model p.recipient_commitment (by
    intro x hx
    apply hc x
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    aesop)
  have hd3 := fieldArrayBytes_model p.change_commitment (by
    intro x hx
    apply hc x
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    aesop)
  have hs0 := m31_le_bytes_model p.asset_id (by
    apply hc p.asset_id
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    aesop)
  simp only [transferByteList, List.map_append, List.map_cons, List.map_nil,
    show ∀ x, fieldBytes [x] = (core.num.U32.to_le_bytes x).val from
      by intro x; simp [fieldBytes]]
  rw [hd0, hd1, hd2, hd3, hs0,
    u64_le_bytes_model, frontierByteList_model _ ht.1,
    fieldArrayBytes_model _ ht.2.1, frontierByteList_model _ ht.2.2]
  simp only [SemanticPublicWire.encode, transferWire, SemanticPublicWire.header,
    SemanticPublicWire.afterBytes, absDigest, PublicFieldBlockCodec.encodeDigest,
    List.append_assoc]
  rfl

def withdrawalWire
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) : SemanticPublicWire.Wire :=
  .withdrawal {
    anchor := absDigest p.anchor_root
    nullifier := absDigest p.nullifier
    assetId := absM31 p.asset_id
    change := absDigest p.change_commitment
    nextPairIndex := absIndex t.live_snapshot.next_pair_index
    snapshotFrontier := absFrontier t.live_snapshot.frontier
    nextRoot := absDigest t.candidate_afterstate.next_root
    nextFrontier := absFrontier t.candidate_afterstate.next_frontier }
     (absM31 p.amount)

/-- Pinned emitted bytes = the unchanged R1 semantic encoding plus every
binding byte. This equation makes no parsePublic claim. -/
theorem public_withdrawal_model_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Withdrawal p t) = .ok (.Ok out) ∧
      out.val.map byteAbs = SemanticPublicWire.encode (withdrawalWire p t) ++
        p.pool.val.map byteAbs ++ p.deployment_domain.val.map byteAbs ++
        [1] ++ p.destination_token_account.val.map byteAbs := by
  obtain ⟨out, hout, hv⟩ := public_withdrawal_bytes p t hc ht
  refine ⟨out, hout, ?_⟩
  rw [hv]
  have hd0 := fieldArrayBytes_model p.anchor_root (by
    intro x hx
    apply hc x
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    aesop)
  have hd1 := fieldArrayBytes_model p.nullifier (by
    intro x hx
    apply hc x
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    aesop)
  have hd2 := fieldArrayBytes_model p.change_commitment (by
    intro x hx
    apply hc x
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    aesop)
  have hs0 := m31_le_bytes_model p.asset_id (by
    apply hc p.asset_id
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    aesop)
  have hs1 := m31_le_bytes_model p.amount (by
    apply hc p.amount
    simp only [List.mem_append, List.mem_cons, List.mem_singleton]
    aesop)
  simp only [withdrawalByteList, List.map_append, List.map_cons, List.map_nil,
    show ∀ x, fieldBytes [x] = (core.num.U32.to_le_bytes x).val from
      by intro x; simp [fieldBytes]]
  rw [hd0, hd1, hd2, hs0, hs1,
    u64_le_bytes_model, frontierByteList_model _ ht.1,
    fieldArrayBytes_model _ ht.2.1, frontierByteList_model _ ht.2.2]
  simp only [SemanticPublicWire.encode, withdrawalWire, SemanticPublicWire.header,
    SemanticPublicWire.afterBytes, absDigest, PublicFieldBlockCodec.encodeDigest,
    List.append_assoc]
  rfl


theorem transferByteList_length
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) : (transferByteList p t).length = 1520 := by
  simp [transferByteList, fieldBytes_length, frontierByteList_length]

theorem withdrawalByteList_length
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) : (withdrawalByteList p t).length = 1524 := by
  simp [withdrawalByteList, fieldBytes_length, frontierByteList_length]

#print axioms transferByteList_length
#print axioms withdrawalByteList_length
#print axioms public_transfer_model_bytes
#print axioms public_withdrawal_model_bytes
end AspisRefine.Semantic
