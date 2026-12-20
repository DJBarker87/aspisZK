import AspisDeliveryCarrierRequire26
import AspisV8R19.MemoizedProgramLaw

/-! The digest field over already formed v2 ciphertexts. The wallet digest
model follows delivery.rs: append the optional recipient and the change,
then hash the statement domain followed by those bytes. The carrier image
and emitted Pool check are from the existing v2 carrier refinement. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std AspisX2 AspisRefine.Carrier26
open AspisV8R19.MemoizedProgramLaw (Program eval)
open AspisX2.aspis_statement.pool_v1.delivery_digest

abbrev ChangeCipher := { bytes : List U8 // bytes.length = 136 }
abbrev RecipientCipher := { bytes : List U8 // bytes.length = 1232 }
abbrev DeliveryDigest := Array U8 32#usize

def deliveryCiphertexts (recipient : Option RecipientCipher) (change : ChangeCipher) : List U8 :=
  match recipient with
  | none => change.val
  | some r => r.val ++ change.val

def deliveryDomain : List U8 :=
  POOL_V1_DELIVERY_DIGEST_DOMAIN.val

theorem deliveryDomain_bytes :
    deliveryDomain =
      [97#u8, 115#u8, 112#u8, 105#u8, 115#u8, 45#u8, 100#u8, 101#u8, 108#u8,
       105#u8, 118#u8, 101#u8, 114#u8, 121#u8, 45#u8, 100#u8, 105#u8, 103#u8,
       101#u8, 115#u8, 116#u8, 45#u8, 118#u8, 49#u8] := by
  unfold deliveryDomain POOL_V1_DELIVERY_DIGEST_DOMAIN
  rfl

def buildDelivery (recipient : Option RecipientCipher) (change : ChangeCipher) :
    Program (List U8) DeliveryDigest DeliveryDigest :=
  .ask (deliveryDomain ++ deliveryCiphertexts recipient change) .done

theorem buildDelivery_eval (H : List U8 → DeliveryDigest)
    (recipient : Option RecipientCipher) (change : ChangeCipher) :
    let q := deliveryDomain ++ deliveryCiphertexts recipient change
    eval H (buildDelivery recipient change) = ([(q, H q)], H q) := rfl

theorem buildDelivery_count (H : List U8 → DeliveryDigest)
    (recipient : Option RecipientCipher) (change : ChangeCipher) :
    (eval H (buildDelivery recipient change)).1.length = 1 := rfl

theorem delivery_query_lengths (recipient : Option RecipientCipher) (change : ChangeCipher) :
    (deliveryDomain ++ deliveryCiphertexts recipient change).length =
      (if recipient.isSome then 1392 else 160) := by
  cases recipient with
  | none =>
    simp [deliveryDomain_bytes, deliveryCiphertexts, change.property]
  | some r =>
    simp [deliveryDomain_bytes, deliveryCiphertexts, change.property, r.property]

theorem withdrawal_delivery_suffix (p proof req cm : DeliveryDigest) (c : ChangeCipher) :
    (carrierW26 p proof req cm c.val).drop 208 = deliveryCiphertexts none c := by
  change (carrierW26 p proof req cm c.val).drop 208 = c.val
  rw [carrierW26, ← pre_len26 p proof req cm, List.drop_left]

theorem transfer_delivery_suffix (p proof req rcm cm : DeliveryDigest)
    (r : RecipientCipher) (c : ChangeCipher) :
    (carrierT26 p proof req rcm cm (r.val ++ c.val)).drop 208 =
      deliveryCiphertexts (some r) c := by
  change (carrierT26 p proof req rcm cm (r.val ++ c.val)).drop 208 = r.val ++ c.val
  rw [carrierT26, ← preT_len26 p proof req rcm cm, List.drop_left]

/-- The two SDK hash slices flatten to the precise wallet query. -/
theorem delivery_pool_hash_input (recipient : Option RecipientCipher) (change : ChangeCipher)
    (h : (deliveryCiphertexts recipient change).length ≤ Usize.max) :
    ((hashInput26 (deliveryCiphertexts recipient change) h).val.flatMap fun s => s.val) =
      deliveryDomain ++ deliveryCiphertexts recipient change := by
  simp only [hashInput26, Array.to_slice, Array.make_val, Slice.from_val,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, deliveryDomain]

theorem withdrawal_check_with_delivery (H : List U8 → DeliveryDigest)
    (s : Slice U8) (authority p proof req cm program : DeliveryDigest)
    (c : ChangeCipher) (metas wire : List U8) (hm : metas.length = 594) (hw : wire.length = 392)
    (hs : s.val = image26 authority p proof req cm program c.val metas wire)
    (out : solana_hash.Hash)
    (hh : solana_sha256_hasher.hashv (hashInput26 c.val (by rw [c.property]; scalar_tac)) = .ok out)
    (ht : solana_hash.Hash.to_bytes out = .ok (H (deliveryDomain ++ c.val))) :
    pair_forest.check_delivery_carrier_bytes_v1 s program true
      (eval H (buildDelivery none c)).2 = .ok (.Ok ()) :=
  carrier_accepts26 s authority p proof req cm program c.val metas wire c.property hm hw hs out _ hh ht

theorem transfer_check_with_delivery (H : List U8 → DeliveryDigest)
    (s : Slice U8) (authority p proof req rcm cm program : DeliveryDigest)
    (r : RecipientCipher) (c : ChangeCipher) (metas wire : List U8)
    (hm : metas.length = 594) (hw : wire.length = 392)
    (hs : s.val = imageT26 authority p proof req rcm cm program (r.val ++ c.val) metas wire)
    (out : solana_hash.Hash)
    (hh : solana_sha256_hasher.hashv (hashInput26 (r.val ++ c.val)
      (by rw [List.length_append, r.property, c.property]; scalar_tac)) = .ok out)
    (ht : solana_hash.Hash.to_bytes out = .ok (H (deliveryDomain ++ (r.val ++ c.val)))) :
    pair_forest.check_delivery_carrier_bytes_v1 s program false
      (eval H (buildDelivery (some r) c)).2 = .ok (.Ok ()) :=
  carrier_accepts_transfer26 s authority p proof req rcm cm program (r.val ++ c.val) metas wire
    (by rw [List.length_append, r.property, c.property]) hm hw hs out _ hh ht

#print axioms deliveryDomain_bytes
#print axioms buildDelivery_eval
#print axioms buildDelivery_count
#print axioms delivery_query_lengths
#print axioms withdrawal_delivery_suffix
#print axioms transfer_delivery_suffix
#print axioms delivery_pool_hash_input
#print axioms withdrawal_check_with_delivery
#print axioms transfer_check_with_delivery

end AspisE2E.F2Night
