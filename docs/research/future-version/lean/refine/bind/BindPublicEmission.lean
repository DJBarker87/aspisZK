import AspisSemanticPublicSerialization
import AspisSemanticFieldBlockCodec
import AspisSemanticIndexCodec
import R1PublicSourceRawMap
import PublicCodecAgreement
set_option autoImplicit false
namespace AspisRefine.Semantic.BindPublicEmission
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
    nextFrontier := absFrontier t.candidate_afterstate.next_frontier
    pool := ⟨p.pool.val.map byteAbs, by simp [p.pool.property]⟩
    deploymentDomain := ⟨p.deployment_domain.val.map byteAbs, by simp [p.deployment_domain.property]⟩
    destination := none }
     (absDigest p.recipient_commitment)

/-- Pinned emitted bytes equal the corrected wire encoding. -/
theorem public_transfer_model_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Transfer p t) = .ok (.Ok out) ∧
      out.val.map byteAbs = SemanticPublicWire.encode (transferWire p t) := by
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
    SemanticPublicWire.afterBytes, SemanticPublicWire.bindingBytes,
    SemanticPublicWire.encodeBytes32, SemanticPublicWire.encodeDestination, absDigest, PublicFieldBlockCodec.encodeDigest,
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
    nextFrontier := absFrontier t.candidate_afterstate.next_frontier
    pool := ⟨p.pool.val.map byteAbs, by simp [p.pool.property]⟩
    deploymentDomain := ⟨p.deployment_domain.val.map byteAbs, by simp [p.deployment_domain.property]⟩
    destination := some ⟨p.destination_token_account.val.map byteAbs, by simp [p.destination_token_account.property]⟩ }
     (absM31 p.amount)

/-- Pinned emitted bytes equal the corrected wire encoding. -/
theorem public_withdrawal_model_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Withdrawal p t) = .ok (.Ok out) ∧
      out.val.map byteAbs = SemanticPublicWire.encode (withdrawalWire p t) := by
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
    SemanticPublicWire.afterBytes, SemanticPublicWire.bindingBytes,
    SemanticPublicWire.encodeBytes32, SemanticPublicWire.encodeDestination, absDigest, PublicFieldBlockCodec.encodeDigest,
    List.append_assoc]
  rfl


theorem transfer_destination_shape
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) :
    PublicSourceRaw.DestinationShape (PublicSourceRaw.rawPublic (transferWire p t)) := by
  rfl

theorem withdrawal_destination_shape
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) :
    PublicSourceRaw.DestinationShape (PublicSourceRaw.rawPublic (withdrawalWire p t)) := by
  rfl

theorem transfer_canonical
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) : PublicOptionShape.canonical
      (SemanticPublicWire.toPublic (transferWire p t)) := by
  simp [transferWire, SemanticPublicWire.toPublic, PublicOptionShape.canonical,
    PublicOptionShape.bindingLengths, p.pool.property, p.deployment_domain.property]

theorem withdrawal_canonical
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) (hn : absM31 p.amount ≠ 0) : PublicOptionShape.canonical
      (SemanticPublicWire.toPublic (withdrawalWire p t)) := by
  simp [withdrawalWire, SemanticPublicWire.toPublic, PublicOptionShape.canonical,
    PublicOptionShape.bindingLengths, p.pool.property, p.deployment_domain.property,
    p.destination_token_account.property, hn]

theorem public_transfer_decoded
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x)
    (ht : CanonTransitionBytes t) :
    ∃ out, r0.Public.public_bytes (.Transfer p t) = .ok (.Ok out) ∧
      PublicByteCodec.decode (out.val.map byteAbs) =
        some (SemanticPublicWire.toPublic (transferWire p t)) := by
  obtain ⟨out, he, hb⟩ := public_transfer_model_bytes p t hc ht
  refine ⟨out, he, ?_⟩
  rw [hb, PublicCodecAgreement.decode_eq_parsePublic]
  exact SemanticPublicWireRoundTrip.parsePublic_encode _ (transfer_canonical p t)

theorem public_withdrawal_decoded
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x)
    (ht : CanonTransitionBytes t) (hn : absM31 p.amount ≠ 0) :
    ∃ out, r0.Public.public_bytes (.Withdrawal p t) = .ok (.Ok out) ∧
      PublicByteCodec.decode (out.val.map byteAbs) =
        some (SemanticPublicWire.toPublic (withdrawalWire p t)) := by
  obtain ⟨out, he, hb⟩ := public_withdrawal_model_bytes p t hc ht
  refine ⟨out, he, ?_⟩
  rw [hb, PublicCodecAgreement.decode_eq_parsePublic]
  exact SemanticPublicWireRoundTrip.parsePublic_encode _ (withdrawal_canonical p t hn)

#print axioms public_transfer_model_bytes
#print axioms public_withdrawal_model_bytes
#print axioms transfer_destination_shape
#print axioms withdrawal_destination_shape
#print axioms transfer_canonical
#print axioms withdrawal_canonical
#print axioms public_transfer_decoded
#print axioms public_withdrawal_decoded
end AspisRefine.Semantic.BindPublicEmission
