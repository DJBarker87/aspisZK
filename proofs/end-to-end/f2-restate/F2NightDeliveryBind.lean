import F2NightDeliveryValidate
import F2FacChallenge

/-! The public payment update in wallet SealedDelivery::bind and its composition
with the challenge nullifier update and the prover's public serializer. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std ProverAspis PTOP.R2L ManySpend.RrFix
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open Compile (semanticView publicBytesList publicSuffixBytes encodeWords encodeChunks frontierWords)
open AspisE2E.F2Fac (put erase fill Matches Words)
open AspisE2E.WitnessHardnessN1 (Key)

def bindPayment (payment : I3.Payment32) (d : DeliveryDigest) : I3.Payment32 :=
  match payment with
  | .PrivateTransfer p => .PrivateTransfer {p with delivery_digest := d}
  | .Withdrawal p => .Withdrawal {p with delivery_digest := d}

def bindPublic (pub : TypedPublic) (d : DeliveryDigest) : TypedPublic :=
  match pub with
  | .Transfer p t => .Transfer {p with delivery_digest := d} t
  | .Withdrawal p t => .Withdrawal {p with delivery_digest := d} t

theorem public_of_bound (payment : I3.Payment32) (compiled : I1.Compilation)
    (d : DeliveryDigest) :
    I3.publicOf32 (bindPayment payment d) compiled =
      bindPublic (I3.publicOf32 payment compiled) d := by
  cases payment <;> rfl

theorem semantic_bind (pub : TypedPublic) (d : DeliveryDigest) :
    semanticView (bindPublic pub d) = {semanticView pub with delivery_digest := d} := by
  cases pub <;> rfl

theorem semantic_put (pub : TypedPublic) (nf : Words) :
    semanticView (put pub nf) = {semanticView pub with nullifier := nf} := by
  cases pub <;> rfl

theorem put_bind (pub : TypedPublic) (d : DeliveryDigest) (nf : Words) :
    put (bindPublic pub d) nf = bindPublic (put pub nf) d := by
  cases pub <;> rfl

theorem erase_bind (pub : TypedPublic) (d : DeliveryDigest) (i : Option Nat) :
    erase (bindPublic pub d) i = bindPublic (erase pub i) d := by
  cases i
  · rfl
  · exact put_bind pub d _

theorem bind_matches (salts : List Key) (nk : Key) (pub : TypedPublic)
    (d : DeliveryDigest) (i : Option Nat) :
    Matches salts nk (bindPublic pub d) i ↔ Matches salts nk pub i := by
  cases i <;> simp only [Matches, semantic_bind]

theorem fill_erase_bound (salts : List Key) (nk : Key) (pub : TypedPublic)
    (d : DeliveryDigest) (i : Option Nat) (h : Matches salts nk pub i) :
    fill (salts.map (R0P.nullifierHash nk)) (bindPublic (erase pub i) d) i =
      bindPublic pub d := by
  rw [← erase_bind]
  exact F2Fac.fill_erase salts nk _ _ ((bind_matches salts nk pub d i).2 h)

private def beforeNullifier (p : SemanticPublic) : List U8 :=
  [match p.variant with | .PrivateTransfer => 0#u8 | .Withdrawal => 1#u8] ++
    encodeWords p.anchor.val

private def afterNullifier (p : SemanticPublic) : List U8 :=
  encodeWords [p.asset_id] ++
    [core.convert.num.FromU8Bool.from (core.option.Option.is_some p.recipient)] ++
    (match p.recipient with | none => [] | some r => encodeWords r.val) ++
    encodeWords p.change.val ++
    [core.convert.num.FromU8Bool.from (core.option.Option.is_some p.withdrawal_amount)] ++
    (match p.withdrawal_amount with | none => [] | some v => encodeWords [v]) ++
    publicSuffixBytes p

private theorem splitNullifier (p : SemanticPublic) :
    publicBytesList p = beforeNullifier p ++ (encodeWords p.nullifier.val ++ afterNullifier p) := by
  simp only [beforeNullifier, afterNullifier, publicBytesList, List.append_assoc]
  rfl

/-- The entire bytes outside the nullifier slot, plus the replacement bytes. -/
theorem put_public_bytes (pub : TypedPublic) (nf : Words) :
    let original := publicBytesList (semanticView pub)
    let updated := publicBytesList (semanticView (put pub nf))
    updated.take 33 = original.take 33 ∧ updated.drop 65 = original.drop 65 ∧
      (updated.drop 33).take 32 = encodeWords nf.val := by
  dsimp only
  rw [semantic_put, splitNullifier {semanticView pub with nullifier := nf},
    splitNullifier (semanticView pub)]
  let p := semanticView pub
  have hp : (beforeNullifier p).length = 33 := by
    simp only [beforeNullifier, List.length_append, List.length_singleton,
      Compile.encode_words_length, Array.property]
    rfl
  have hnf : (encodeWords nf.val).length = 32 := by
    rw [Compile.encode_words_length, Array.property]
    rfl
  have hn : (encodeWords p.nullifier.val).length = 32 := by
    rw [Compile.encode_words_length, Array.property]
    rfl
  change ((beforeNullifier p) ++ (encodeWords nf.val ++ afterNullifier p)).take 33 =
    ((beforeNullifier p) ++ (encodeWords p.nullifier.val ++ afterNullifier p)).take 33 ∧
    ((beforeNullifier p) ++ (encodeWords nf.val ++ afterNullifier p)).drop 65 =
    ((beforeNullifier p) ++ (encodeWords p.nullifier.val ++ afterNullifier p)).drop 65 ∧
    ((((beforeNullifier p) ++ (encodeWords nf.val ++ afterNullifier p)).drop 33).take 32) =
      encodeWords nf.val
  refine ⟨by simp only [List.take_left' hp], ?_, ?_⟩
  · simp only [← List.append_assoc]
    rw [List.drop_left' (by rw [List.length_append, hp, hnf]),
      List.drop_left' (by rw [List.length_append, hp, hn])]
  · rw [List.drop_left' hp, List.take_left' hnf]

private def beforeDelivery (p : SemanticPublic) : List U8 :=
  (core.num.U64.to_le_bytes p.transition.live_snapshot.next_pair_index).val ++
  encodeChunks (frontierWords p.transition.live_snapshot.frontier) ++
  encodeWords p.transition.candidate_afterstate.next_root.val ++
  encodeChunks (frontierWords p.transition.candidate_afterstate.next_frontier) ++
  p.pool.val ++ p.deployment_domain.val ++
  [core.convert.num.FromU8Bool.from (core.option.Option.is_some p.destination)] ++
  (match p.destination with | none => [] | some d => d.val) ++
  (core.num.U32.to_le_bytes p.fee_amount).val ++ p.fee_payout_token_account.val

private theorem splitDelivery (p : SemanticPublic) :
    ∃ pre : List U8, ∀ d : DeliveryDigest,
      publicBytesList {p with delivery_digest := d} =
        pre ++ (d.val ++ (core.num.U64.to_le_bytes p.anchor_sequence).val) := by
  refine ⟨[match p.variant with | .PrivateTransfer => 0#u8 | .Withdrawal => 1#u8] ++
    encodeWords p.anchor.val ++ encodeWords p.nullifier.val ++ encodeWords [p.asset_id] ++
    [core.convert.num.FromU8Bool.from (core.option.Option.is_some p.recipient)] ++
    (match p.recipient with | none => [] | some r => encodeWords r.val) ++
    encodeWords p.change.val ++
    [core.convert.num.FromU8Bool.from (core.option.Option.is_some p.withdrawal_amount)] ++
    (match p.withdrawal_amount with | none => [] | some v => encodeWords [v]) ++
    beforeDelivery p, ?_⟩
  intro d
  simp only [publicBytesList, publicSuffixBytes, beforeDelivery, List.append_assoc]
  rfl

/-- The digest replaces the penultimate 32 bytes. The last eight bytes
still encode the anchor sequence, and all preceding bytes are unchanged. -/
theorem bound_public_bytes (pub : TypedPublic) (d : DeliveryDigest) :
    let original := publicBytesList (semanticView pub)
    let bound := publicBytesList (semanticView (bindPublic pub d))
    let offset := original.length - 40
    bound.take offset = original.take offset ∧
      (bound.drop offset).take 32 = d.val ∧ bound.drop (offset + 32) = original.drop (offset + 32) := by
  dsimp only
  let p := semanticView pub
  obtain ⟨pref, hp⟩ := splitDelivery p
  have ho : publicBytesList p =
      pref ++ (p.delivery_digest.val ++ (core.num.U64.to_le_bytes p.anchor_sequence).val) :=
    hp p.delivery_digest
  rw [semantic_bind]
  change (publicBytesList {p with delivery_digest := d}).take _ = _ ∧ _ ∧ _
  rw [hp d, ho]
  have hd : d.val.length = 32 := d.property
  have hpd : p.delivery_digest.val.length = 32 := p.delivery_digest.property
  have hseq : (core.num.U64.to_le_bytes p.anchor_sequence).val.length = 8 :=
    (core.num.U64.to_le_bytes p.anchor_sequence).property
  have hoff : (pref ++ (p.delivery_digest.val ++
      (core.num.U64.to_le_bytes p.anchor_sequence).val)).length - 40 = pref.length := by
    simp only [List.length_append, hpd, hseq]
    omega
  rw [hoff]
  refine ⟨by simp only [List.take_left' rfl], ?_, ?_⟩
  · rw [List.drop_left' rfl, List.take_left' hd]
  · simp only [← List.append_assoc]
    rw [List.drop_left' (by rw [List.length_append, hd]),
      List.drop_left' (by rw [List.length_append, hpd])]

/-- Retain the ordered operation list while binding every successful digest.
A missing digest returns no typed public record. -/
def bindDeliveryResult (pub : TypedPublic)
    (result : List DeliveryOperation × Option DeliveryDigest) :
    List DeliveryOperation × Option TypedPublic :=
  (result.1, result.2.map (bindPublic pub))

theorem bind_delivery_success (pub : TypedPublic)
    (result : List DeliveryOperation × Option DeliveryDigest) (d : DeliveryDigest)
    (hd : result.2 = some d) :
    bindDeliveryResult pub result = (result.1, some (bindPublic pub d)) := by
  simp only [bindDeliveryResult, hd, Option.map_some]

theorem bind_delivery_rejected (pub : TypedPublic)
    (result : List DeliveryOperation × Option DeliveryDigest) (hd : result.2 = none) :
    bindDeliveryResult pub result = (result.1, none) := by
  simp only [bindDeliveryResult, hd, Option.map_none]

open AspisV8R19.MemoizedProgramLaw (eval)

theorem bind_validated_withdrawal
    (p : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (compiled : I1.Compilation) (H : List U8 → DeliveryDigest) (c : ChangeCipher)
    (hc : validChange c = true) :
    let q := deliveryDomain ++ deliveryCiphertexts none c
    bindDeliveryResult (I3.publicOf32 (.Withdrawal p) compiled)
        (finishDelivery H (some (none, c))) =
      ([.validate .change, .digest q],
        some (I3.publicOf32 (bindPayment (.Withdrawal p) (H q)) compiled)) := by
  dsimp only
  rw [public_of_bound]
  simp [bindDeliveryResult, finishDelivery, checkCiphertexts, wrapCiphertexts, hc, eval]

theorem bind_validated_transfer
    (p : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (compiled : I1.Compilation) (H : List U8 → DeliveryDigest) (r : RecipientCipher)
    (c : ChangeCipher) (hc : validChange c = true) (hr : validRecipient r = true) :
    let q := deliveryDomain ++ deliveryCiphertexts (some r) c
    bindDeliveryResult (I3.publicOf32 (.PrivateTransfer p) compiled)
        (finishDelivery H (some (some r, c))) =
      ([.validate .change, .validate .recipient, .digest q],
        some (I3.publicOf32 (bindPayment (.PrivateTransfer p) (H q)) compiled)) := by
  dsimp only
  rw [public_of_bound]
  simp [bindDeliveryResult, finishDelivery, checkCiphertexts, wrapCiphertexts, hc, hr, eval]

/-- The serialized statement after filling the selected challenge slot is the
statement of the bound typed payment. This also applies to unselected rows. -/
theorem rendered_delivery_bytes (salts : List Key) (nk : Key) (pub : TypedPublic)
    (d : DeliveryDigest) (i : Option Nat) (hm : Matches salts nk pub i)
    (out : alloc.vec.Vec U8)
    (hs : (bindPublic pub d).public_bytes = .ok (.Ok out)) :
    (Compile.sourcePublic
      (fill (salts.map (R0P.nullifierHash nk)) (bindPublic (erase pub i) d) i)).pubBytes =
      out.val.map Compile.modelByte := by
  rw [fill_erase_bound salts nk pub d i hm]
  exact Compile.source_public_bytes _ out hs

#print axioms public_of_bound
#print axioms bind_matches
#print axioms fill_erase_bound
#print axioms put_public_bytes
#print axioms bound_public_bytes
#print axioms bind_delivery_success
#print axioms bind_delivery_rejected
#print axioms bind_validated_withdrawal
#print axioms bind_validated_transfer
#print axioms rendered_delivery_bytes

end AspisE2E.F2Night
