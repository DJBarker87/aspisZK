import AspisSemanticPublicSerialization
import AspisSemanticFieldBlockCodec
import AspisSemanticIndexCodec
import R1PublicSourceRawMap
import PublicCodecAgreement
set_option autoImplicit false
namespace AspisRefine.Semantic.BindPublicEmission
open Aeneas Aeneas.Std AspisX1 AspisR1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Relayer v2: emitted u32 fee as the model's raw word. -/
def absWord (x : U32) : RetainedFieldByteCodec.RawWord := codecRawWord x

theorem u32_le_bytes_model (x : U32) :
    (core.num.U32.to_le_bytes x).val.map byteAbs =
      List.ofFn (RetainedFieldByteCodec.encodeWordLE (absWord x)) := by
  have hw := codec_u32_to_le_bytes x
  have hl : (core.num.U32.to_le_bytes x).val.length = 4 :=
    (core.num.U32.to_le_bytes x).property
  change _ = List.ofFn (RetainedFieldByteCodec.encodeWordLE (codecRawWord x))
  rw [← hw]
  obtain ⟨b0, b1, b2, b3, hs⟩ := List.length_eq_four.mp hl
  simp [codecWordBytes, hs, List.ofFn_succ, byteAbs, codecByte]

/-- Relayer v2: a 32-byte emitted array as the model's byte vector. -/
def absBytes32 (a : Array U8 32#usize) : Fin 32 → ExactLeafFieldCodec.Byte :=
  fun i => byteAbs (a.val[i.val]'(by
    have h := a.property
    have h32 : (32#usize).val = 32 := by scalar_tac
    omega))

theorem ofFn_absBytes32 (a : Array U8 32#usize) :
    List.ofFn (absBytes32 a) = a.val.map byteAbs := by
  have h32 : (32#usize).val = 32 := by scalar_tac
  have hl : a.val.length = 32 := by rw [a.property, h32]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, absBytes32]

theorem payout_zero_iff (a : Array U8 32#usize) :
    a.to_slice = (Array.repeat 32#usize 0#u8).to_slice ↔ ∀ i, absBytes32 a i = 0 := by
  have h32 : (32#usize).val = 32 := by scalar_tac
  have hl : a.val.length = 32 := by rw [a.property, h32]
  have hb : byteAbs 0#u8 = 0 := by
    apply Fin.ext
    simp [byteAbs]
  constructor
  · intro h
    have hv : a.val = List.replicate 32 0#u8 := by
      have h' := congrArg (fun s : Slice U8 => s.val) h
      simpa [Array.to_slice, Slice.from_val, Array.repeat, h32] using h'
    have hget : ∀ (j : Nat) (hj : j < a.val.length), a.val[j]'hj = 0#u8 := by
      intro j hj
      have h2 := List.getElem_of_eq hv hj
      rw [h2, List.getElem_replicate]
    intro i
    simp only [absBytes32]
    rw [hget i.val (by omega)]
    exact hb
  · intro h
    have hv : a.val = List.replicate 32 0#u8 := by
      apply List.ext_getElem
      · simp only [hl, List.length_replicate]
      · intro i h1 h2
        have hi := h ⟨i, by omega⟩
        simp only [absBytes32] at hi
        have h0 : a.val[i]'h1 = 0#u8 := by
          have := congrArg Fin.val hi
          apply UScalar.eq_of_val_eq
          simpa [byteAbs] using this
        rw [h0, List.getElem_replicate]
    have hs : a.to_slice.val = (Array.repeat 32#usize 0#u8).to_slice.val := by
      simpa [Array.to_slice, Slice.from_val, Array.repeat, h32] using hv
    exact Slice.ext _ _ hs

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
    destination := none
    fee_amount := absWord p.fee_amount
    fee_payout_token_account := absBytes32 p.fee_payout_token_account
    delivery_digest := absBytes32 p.delivery_digest
    anchor_sequence := absIndex p.anchor_sequence }
     (absDigest p.recipient_commitment)

/-- Pinned emitted bytes equal the corrected wire encoding. -/
theorem public_transfer_model_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x)
    (ht : CanonTransitionBytes t) (hfee : CanonicalFee p.fee_amount p.fee_payout_token_account)
    (hlt : p.fee_amount.val < 2 ^ 30) :
    ∃ out, r0.Public.public_bytes (.Transfer p t) = .ok (.Ok out) ∧
      out.val.map byteAbs = SemanticPublicWire.encode (transferWire p t) := by
  obtain ⟨out, hout, hv⟩ := public_transfer_bytes p t hc ht hfee hlt
  clear hfee hlt
  refine ⟨out, hout, ?_⟩
  rw [hv]
  have hd0 := fieldArrayBytes_model p.anchor_root (by
    intro x hx
    exact hc x (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, hx, true_or, or_true, eq_self_iff_true]))
  have hd1 := fieldArrayBytes_model p.nullifier (by
    intro x hx
    exact hc x (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, hx, true_or, or_true, eq_self_iff_true]))
  have hd2 := fieldArrayBytes_model p.recipient_commitment (by
    intro x hx
    exact hc x (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, hx, true_or, or_true, eq_self_iff_true]))
  have hd3 := fieldArrayBytes_model p.change_commitment (by
    intro x hx
    exact hc x (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, hx, true_or, or_true, eq_self_iff_true]))
  have hs0 := m31_le_bytes_model p.asset_id (by
    exact hc p.asset_id (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, true_or, or_true, eq_self_iff_true]))
  simp only [transferByteList, List.map_append, List.map_cons, List.map_nil,
    show ∀ x, fieldBytes [x] = (core.num.U32.to_le_bytes x).val from
      by intro x; simp [fieldBytes]]
  rw [hd0, hd1, hd2, hd3, hs0,
    u64_le_bytes_model, frontierByteList_model _ ht.1,
    fieldArrayBytes_model _ ht.2.1, frontierByteList_model _ ht.2.2,
    u32_le_bytes_model p.fee_amount, ← ofFn_absBytes32 p.fee_payout_token_account,
    ← ofFn_absBytes32 p.delivery_digest, u64_le_bytes_model]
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
    destination := some ⟨p.destination_token_account.val.map byteAbs, by simp [p.destination_token_account.property]⟩
    fee_amount := absWord p.fee_amount
    fee_payout_token_account := absBytes32 p.fee_payout_token_account
    delivery_digest := absBytes32 p.delivery_digest
    anchor_sequence := absIndex p.anchor_sequence }
     (absM31 p.amount)

/-- The withdrawal byte list read through `byteAbs` is the wire encoding (list part only). -/
theorem withdrawal_list_model
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x)
    (ht : CanonTransitionBytes t) :
    (withdrawalByteList p t).map byteAbs = SemanticPublicWire.encode (withdrawalWire p t) := by
  have hd0 := fieldArrayBytes_model p.anchor_root (by
    intro x hx
    exact hc x (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, hx, true_or, or_true, eq_self_iff_true]))
  have hd1 := fieldArrayBytes_model p.nullifier (by
    intro x hx
    exact hc x (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, hx, true_or, or_true, eq_self_iff_true]))
  have hd2 := fieldArrayBytes_model p.change_commitment (by
    intro x hx
    exact hc x (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, hx, true_or, or_true, eq_self_iff_true]))
  have hs0 := m31_le_bytes_model p.asset_id (by
    exact hc p.asset_id (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, true_or, or_true, eq_self_iff_true]))
  have hs1 := m31_le_bytes_model p.amount (by
    exact hc p.amount (by simp only [List.mem_append, List.mem_cons, List.mem_singleton, true_or, or_true, eq_self_iff_true]))
  unfold withdrawalByteList
  simp only [List.map_append, List.map_cons, List.map_nil,
    show ∀ x, fieldBytes [x] = (core.num.U32.to_le_bytes x).val from
      by intro x; simp [fieldBytes]]
  rw [hd0, hd1, hd2, hs0, hs1,
    u64_le_bytes_model, frontierByteList_model _ ht.1,
    fieldArrayBytes_model _ ht.2.1, frontierByteList_model _ ht.2.2,
    u32_le_bytes_model p.fee_amount, ← ofFn_absBytes32 p.fee_payout_token_account,
    ← ofFn_absBytes32 p.delivery_digest, u64_le_bytes_model]
  simp only [SemanticPublicWire.encode, withdrawalWire, SemanticPublicWire.header,
    SemanticPublicWire.afterBytes, SemanticPublicWire.bindingBytes,
    SemanticPublicWire.encodeBytes32, SemanticPublicWire.encodeDestination, absDigest, PublicFieldBlockCodec.encodeDigest,
    List.append_assoc]
  rfl


/-- Pinned emitted bytes equal the corrected wire encoding. -/
theorem public_withdrawal_model_bytes
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x)
    (ht : CanonTransitionBytes t) (hfee : CanonicalFee p.fee_amount p.fee_payout_token_account)
    (hlt : p.fee_amount.val < 2 ^ 30) :
    ∃ out, r0.Public.public_bytes (.Withdrawal p t) = .ok (.Ok out) ∧
      out.val.map byteAbs = SemanticPublicWire.encode (withdrawalWire p t) := by
  obtain ⟨out, hout, hv⟩ := public_withdrawal_bytes p t hc ht hfee hlt
  exact ⟨out, hout, by rw [hv]; exact withdrawal_list_model p t hc ht⟩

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

/-- Relayer v2: the fee rule of the model public from the emitted fee data. -/
theorem fee_canonical_of
    (fee : U32) (payout : Array U8 32#usize) (hlt : fee.val < 2 ^ 30)
    (hfee : CanonicalFee fee payout) :
    fee.val < 2 ^ 30 ∧ ((absWord fee).val = 0 ↔ ∀ i, absBytes32 payout i = 0) := by
  refine ⟨hlt, ?_⟩
  have hf : fee = 0#u32 ↔ payout.to_slice = (Array.repeat 32#usize 0#u8).to_slice := hfee
  rw [← payout_zero_iff payout, ← hf]
  constructor
  · intro h
    exact UScalar.eq_of_val_eq (by simpa [absWord, codecRawWord] using h)
  · intro h
    subst h
    simp [absWord, codecRawWord]

theorem transfer_canonical
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition) (hlt : p.fee_amount.val < 2 ^ 30)
    (hfee : CanonicalFee p.fee_amount p.fee_payout_token_account) : PublicOptionShape.canonical
      (SemanticPublicWire.toPublic (transferWire p t)) := by
  have hf := fee_canonical_of p.fee_amount p.fee_payout_token_account hlt hfee
  simp [transferWire, SemanticPublicWire.toPublic, PublicOptionShape.canonical,
    PublicOptionShape.bindingLengths, PublicOptionShape.feeCanonical, p.pool.property,
    p.deployment_domain.property, hf]
  all_goals exact hlt

theorem withdrawal_canonical
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition) (hn : absM31 p.amount ≠ 0) (hlt : p.fee_amount.val < 2 ^ 30)
    (hfee : CanonicalFee p.fee_amount p.fee_payout_token_account) : PublicOptionShape.canonical
      (SemanticPublicWire.toPublic (withdrawalWire p t)) := by
  have hf := fee_canonical_of p.fee_amount p.fee_payout_token_account hlt hfee
  simp [withdrawalWire, SemanticPublicWire.toPublic, PublicOptionShape.canonical,
    PublicOptionShape.bindingLengths, PublicOptionShape.feeCanonical, p.pool.property,
    p.deployment_domain.property, p.destination_token_account.property, hn, hf]
  all_goals exact hlt

theorem public_transfer_decoded
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.recipient_commitment.val ++ p.change_commitment.val, CanonM31 x)
    (ht : CanonTransitionBytes t) (hlt : p.fee_amount.val < 2 ^ 30)
    (hfee : CanonicalFee p.fee_amount p.fee_payout_token_account) :
    ∃ out, r0.Public.public_bytes (.Transfer p t) = .ok (.Ok out) ∧
      PublicByteCodec.decode (out.val.map byteAbs) =
        some (SemanticPublicWire.toPublic (transferWire p t)) := by
  obtain ⟨out, he, hb⟩ := public_transfer_model_bytes p t hc ht hfee hlt
  refine ⟨out, he, ?_⟩
  rw [hb, PublicCodecAgreement.decode_eq_parsePublic]
  exact SemanticPublicWireRoundTrip.parsePublic_encode _ (transfer_canonical p t hlt hfee)

theorem public_withdrawal_decoded
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (t : Transition)
    (hc : ∀ x ∈ p.anchor_root.val ++ p.nullifier.val ++ [p.asset_id] ++ p.change_commitment.val ++ [p.amount], CanonM31 x)
    (ht : CanonTransitionBytes t) (hn : absM31 p.amount ≠ 0) (hlt : p.fee_amount.val < 2 ^ 30)
    (hfee : CanonicalFee p.fee_amount p.fee_payout_token_account) :
    ∃ out, r0.Public.public_bytes (.Withdrawal p t) = .ok (.Ok out) ∧
      PublicByteCodec.decode (out.val.map byteAbs) =
        some (SemanticPublicWire.toPublic (withdrawalWire p t)) := by
  obtain ⟨out, he, hb⟩ := public_withdrawal_model_bytes p t hc ht hfee hlt
  refine ⟨out, he, ?_⟩
  rw [hb, PublicCodecAgreement.decode_eq_parsePublic]
  exact SemanticPublicWireRoundTrip.parsePublic_encode _ (withdrawal_canonical p t hn hlt hfee)

#print axioms public_transfer_model_bytes
#print axioms public_withdrawal_model_bytes
#print axioms transfer_destination_shape
#print axioms withdrawal_destination_shape
#print axioms transfer_canonical
#print axioms withdrawal_canonical
#print axioms public_transfer_decoded
#print axioms public_withdrawal_decoded
end AspisRefine.Semantic.BindPublicEmission
