import F2NightDeliveryCompile
import AspisCodecWord

/-! Typed request fields for the counted wallet candidate. The source
compiler, late statement and the joint schedule law have separate proofs. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.payment_relation
open AspisE2E.F2Fac (Words wordsOf Matches)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisR1 AspisR1.SpendRelation R0P
open PublicByteCodec (Bytes encodeDigest decodeDigest)
open AspisV8R15.ExactTowerBase (M31Exact)

private def wordOf (x : M31Exact) : U32 :=
  U32.ofNatCore x.val (by
    have h : x.val < 2147483647 := ZMod.val_lt x
    change x.val < 2 ^ 32
    omega)

private theorem encode_word (x : M31Exact) :
    (Compile.wordBytes (wordOf x)).map AspisRefine.codecByte =
      ExactLeafFieldCodec.encodeM31 x := by
  have hv : AspisRefine.codecRawWord (wordOf x) =
      RetainedFieldByteCodec.m31AsRawWord (RetainedExactLimbCodec.m31ResidueEquiv.symm x) := by
    apply Fin.ext
    rfl
  have hw := AspisRefine.codec_u32_to_le_bytes (wordOf x)
  rw [hv, ← RetainedFieldByteCodec.encodeM31LE] at hw
  have hb : (Compile.wordBytes (wordOf x)).length = 4 := Compile.word_bytes_length _
  apply List.ext_getElem
  · rw [List.length_map, hb, ExactLeafFieldCodec.encodeM31_length]
  · intro i hi hj
    have h : i < 4 := by simpa [List.length_map, hb] using hi
    have he := congrFun hw ⟨i, h⟩
    simpa only [List.getElem_map, Compile.wordBytes, AspisRefine.codecWordBytes,
      ExactLeafFieldCodec.encodeM31, ListFieldCodec.encodeM31Bytes, List.getElem_ofFn] using he

/-- The typed words have the same literal little-endian bytes as the
commitment in the sealing context. -/
theorem digest_words_bytes (k : Key) :
    (Compile.encodeWords (wordsOf k).val).map AspisRefine.codecByte = encodeDigest k := by
  change ((List.ofFn fun i => wordOf (k i)).flatMap Compile.wordBytes).map
      AspisRefine.codecByte = (List.ofFn (ExactLeafFieldCodec.encodeM31 ∘ k)).flatten
  rw [List.map_flatMap, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  exact encode_word (k i)

theorem decode_typed_digest (k : Key) :
    decodeDigest ((Compile.encodeWords (wordsOf k).val).map AspisRefine.codecByte) = some k := by
  rw [digest_words_bytes, PublicByteCodec.decodeDigest_encode]

/-- Update only the fields built from openings and the validated digest.
The shape check declines a mismatched request variant. -/
def paymentWithFields (template : I3.Payment32) (fields : HonestFields)
    (digest : DeliveryDigest) : Option I3.Payment32 :=
  match template, fields.recipient with
  | .PrivateTransfer p, some r => some (.PrivateTransfer
      { p with
        anchor_root := wordsOf fields.anchor
        nullifier := wordsOf fields.nullifier
        change_commitment := wordsOf fields.change
        recipient_commitment := wordsOf r
        delivery_digest := digest })
  | .Withdrawal p, none => some (.Withdrawal
      { p with
        anchor_root := wordsOf fields.anchor
        nullifier := wordsOf fields.nullifier
        change_commitment := wordsOf fields.change
        delivery_digest := digest })
  | _, _ => none

def finishTypedPayment (template : I3.Payment32) (fields : HonestFields)
    (result : List DeliveryOperation × Option DeliveryDigest) :
    List DeliveryOperation × Option I3.Payment32 :=
  (result.1, result.2.bind (paymentWithFields template fields))

def buildTypedDelivery (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs) (template : I3.Payment32) :
    List DeliveryOperation × Option I3.Payment32 :=
  let sealing := (buildFields pk nf a).bind fun f =>
    (sealFields okR okC finishR finishC pool domain idx a f).map fun sealed => (f, sealed)
  let (fields, sealed) := run F sealing
  let delivery := finishDelivery H sealed
  finishTypedPayment template fields ((qs F sealing).map .permutation ++ delivery.1, delivery.2)

theorem build_typed_delivery_trace (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs) (template : I3.Payment32) :
    buildTypedDelivery F H okR okC finishR finishC pool domain idx pk nf a template =
      finishTypedPayment template (run F (buildFields pk nf a))
        (buildWithDelivery F H okR okC finishR finishC pool domain idx pk nf a) := by
  simp only [buildTypedDelivery, buildWithDelivery, buildWithSeal, run_bind, run_map, qs_bind, qs_map]

/-- With a digest, both matching variants return a typed payload for any
template fields. The two cross-variant cases return none. -/
theorem payment_fields_returning (template : I3.Payment32) (fields : HonestFields)
    (digest : DeliveryDigest) :
    (paymentWithFields template fields digest).isSome =
      match template with
      | .PrivateTransfer _ => fields.recipient.isSome
      | .Withdrawal _ => fields.recipient.isNone := by
  cases fields with
  | mk nf anchor change recipient =>
    cases template <;> cases recipient <;> rfl

theorem payment_fields (template payment : I3.Payment32) (fields : HonestFields)
    (digest : DeliveryDigest) (compiled : I1.Compilation)
    (h : paymentWithFields template fields digest = some payment) :
    let view := Compile.semanticView (I3.publicOf32 payment compiled)
    view.anchor = wordsOf fields.anchor ∧ view.nullifier = wordsOf fields.nullifier ∧
      view.change = wordsOf fields.change ∧ view.recipient = fields.recipient.map wordsOf ∧
      view.delivery_digest = digest := by
  rcases fields with ⟨nf, anchor, change, recipient⟩
  cases template <;> cases recipient <;> simp [paymentWithFields] at h
  all_goals subst payment; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The field program and delivery program consume the same witness inputs.
Every action before failure remains in the first projection. -/
theorem typed_delivery_spend (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pub : Public M31Exact)
    (w : Wspend) (h : Rspend pub w) (template : I3.Payment32) :
    let F := poseidonPermutation
    let a := fromSpend pub w
    let fields := buildFields (ownerKey w.sk) (nullifierHash w.sk w.salt) a
    let f : HonestFields := ⟨pub.nullifier, pub.anchor, pub.change, pub.recipient⟩
    let sealing := sealFields okR okC finishR finishC pub.pool pub.deploymentDomain
      pub.nextPairIndex a f
    let delivery := finishDelivery H (run F sealing)
    buildTypedDelivery F H okR okC finishR finishC pub.pool pub.deploymentDomain
      pub.nextPairIndex (ownerKey w.sk) (nullifierHash w.sk w.salt) a template =
      ((qs F fields ++ qs F sealing).map .permutation ++ delivery.1,
        delivery.2.bind (paymentWithFields template f)) := by
  dsimp only
  rw [build_typed_delivery_trace, buildFields_spend pub w h,
    build_with_delivery_spend H okR okC finishR finishC pub w h]
  rfl

/-- Supply the salt occurrence demanded by the selected row of the mask. -/
theorem payment_matches_salt (pub : Public M31Exact) (w : Wspend) (h : Rspend pub w)
    (template payment : I3.Payment32) (compiled : I1.Compilation) (digest : DeliveryDigest)
    (salts : List Key) (i : Nat) (hs : salts[i]? = some w.salt)
    (hp : paymentWithFields template
      ⟨pub.nullifier, pub.anchor, pub.change, pub.recipient⟩ digest = some payment) :
    Matches salts w.sk (I3.publicOf32 payment compiled) (some i) := by
  have hf := (payment_fields template payment _ digest compiled hp).2.1
  exact ⟨w.salt, hs, hf.trans (congrArg wordsOf h.2.1.nullifier)⟩

theorem finish_typed_seal_failure (H : List U8 → DeliveryDigest) (template : I3.Payment32)
    (fields : HonestFields) (prior : List DeliveryOperation) :
    finishTypedPayment template fields (prior ++ (finishDelivery H none).1,
      (finishDelivery H none).2) = (prior, none) := by
  simp [finishDelivery, finishTypedPayment]

theorem finish_typed_change_framing_failure (H : List U8 → DeliveryDigest)
    (template : I3.Payment32) (fields : HonestFields) (prior : List DeliveryOperation)
    (r : Option RecipientCipher) (c : ChangeCipher) (hc : validChange c = false) :
    finishTypedPayment template fields (prior ++ (finishDelivery H (some (r, c))).1,
      (finishDelivery H (some (r, c))).2) = (prior ++ [.validate .change], none) := by
  simp [finishDelivery, finishTypedPayment, checkCiphertexts, wrapCiphertexts, hc,
    AspisV8R19.MemoizedProgramLaw.eval]

theorem finish_typed_recipient_framing_failure (H : List U8 → DeliveryDigest)
    (template : I3.Payment32) (fields : HonestFields) (prior : List DeliveryOperation)
    (r : RecipientCipher) (c : ChangeCipher) (hc : validChange c = true)
    (hr : validRecipient r = false) :
    finishTypedPayment template fields (prior ++ (finishDelivery H (some (some r, c))).1,
      (finishDelivery H (some (some r, c))).2) =
      (prior ++ [.validate .change, .validate .recipient], none) := by
  simp [finishDelivery, finishTypedPayment, checkCiphertexts, wrapCiphertexts, hc, hr,
    AspisV8R19.MemoizedProgramLaw.eval]

#print axioms digest_words_bytes
#print axioms decode_typed_digest
#print axioms build_typed_delivery_trace
#print axioms payment_fields_returning
#print axioms payment_fields
#print axioms typed_delivery_spend
#print axioms payment_matches_salt
#print axioms finish_typed_seal_failure
#print axioms finish_typed_change_framing_failure
#print axioms finish_typed_recipient_framing_failure

end AspisE2E.F2Night
