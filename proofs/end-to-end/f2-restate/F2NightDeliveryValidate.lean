import F2NightDelivery
import F2NightSpendSeal

/-! Public envelope framing and the ordered delivery digest suffix.
The header checks describe acceptance of the fixed-size Rust arrays.
The wallet maps either validation failure to InvalidBinding. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std
open AspisV8R19.MemoizedProgramLaw (Program eval)
open AspisR1.PublicByteCodec (Bytes)
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind run_map)
open AspisE2E.WitnessHardnessN1 (Key)
open R0P AspisR1 AspisR1.SpendRelation
open AspisV8R15.ExactTowerBase (M31Exact)

def envelopePrefix (kind kemHi kemLo : U8) : List U8 :=
  [65#u8, 83#u8, 78#u8, 69#u8, 2#u8, kind, kemHi, kemLo,
    0#u8, 1#u8, 0#u8, 3#u8, 0#u8, 96#u8, 0#u8]

def validChange (c : ChangeCipher) : Bool :=
  decide (c.val.take 15 = envelopePrefix 2#u8 0#u8 0#u8)

def validRecipient (r : RecipientCipher) : Bool :=
  decide (r.val.take 16 = envelopePrefix 1#u8 100#u8 122#u8 ++ [0#u8])

inductive EnvelopeCheck where
  | change
  | recipient
  deriving DecidableEq

/-- The framing calls in Rust order, paired with the wallet acceptance bit. -/
def checkCiphertexts (r : Option RecipientCipher) (c : ChangeCipher) :
    List EnvelopeCheck × Bool :=
  if validChange c then
    match r with
    | none => ([.change], true)
    | some rc => ([.change, .recipient], validRecipient rc)
  else ([.change], false)

def wrapCiphertexts (r : Option RecipientCipher) (c : ChangeCipher) :
    Program (List U8) DeliveryDigest (Option DeliveryDigest) :=
  if (checkCiphertexts r c).2 then
    .ask (deliveryDomain ++ deliveryCiphertexts r c) (fun d => .done (some d))
  else .done none

theorem wrap_change_rejected (H : List U8 → DeliveryDigest) (r : Option RecipientCipher)
    (c : ChangeCipher) (hc : validChange c = false) :
    checkCiphertexts r c = ([.change], false) ∧
      eval H (wrapCiphertexts r c) = ([], none) := by
  simp [checkCiphertexts, wrapCiphertexts, hc, eval]

theorem wrap_withdrawal (H : List U8 → DeliveryDigest) (c : ChangeCipher)
    (hc : validChange c = true) :
    let (trace, digest) := eval H (buildDelivery none c)
    checkCiphertexts none c = ([.change], true) ∧
      eval H (wrapCiphertexts none c) = (trace, some digest) := by
  simp [checkCiphertexts, wrapCiphertexts, hc, buildDelivery_eval, eval]

theorem wrap_transfer (H : List U8 → DeliveryDigest) (r : RecipientCipher)
    (c : ChangeCipher) (hc : validChange c = true) :
    let (trace, digest) := eval H (buildDelivery (some r) c)
    checkCiphertexts (some r) c = ([.change, .recipient], validRecipient r) ∧
      eval H (wrapCiphertexts (some r) c) =
        (if validRecipient r then (trace, some digest) else ([], none)) := by
  cases hr : validRecipient r <;>
    simp [checkCiphertexts, wrapCiphertexts, hc, hr, buildDelivery_eval, eval]

/-- One ordered audit list for the explicitly modeled operations on both sides
of the sealing result. This observes the digest call, not the internals of SHA. -/
inductive DeliveryOperation where
  | permutation (q : PState)
  | validate (kind : EnvelopeCheck)
  | digest (input : List U8)

def finishDelivery (H : List U8 → DeliveryDigest) :
    Option (Option RecipientCipher × ChangeCipher) →
      List DeliveryOperation × Option DeliveryDigest
  | none => ([], none)
  | some (r, c) =>
    let checks := checkCiphertexts r c
    let hashed := eval H (wrapCiphertexts r c)
    (checks.1.map .validate ++ hashed.1.map (fun q => .digest q.1), hashed.2)

def buildWithDelivery (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs) : List DeliveryOperation × Option DeliveryDigest :=
  let sealing := buildWithSeal okR okC finishR finishC pool domain idx pk nf a
  let delivery := finishDelivery H (run F sealing)
  ((qs F sealing).map .permutation ++ delivery.1, delivery.2)

theorem build_with_delivery_spend (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pub : Public M31Exact)
    (w : Wspend) (h : Rspend pub w) :
    let F := poseidonPermutation
    let a := fromSpend pub w
    let fields := buildFields (ownerKey w.sk) (nullifierHash w.sk w.salt) a
    let sealing := sealFields okR okC finishR finishC pub.pool pub.deploymentDomain
      pub.nextPairIndex a ⟨pub.nullifier, pub.anchor, pub.change, pub.recipient⟩
    let delivery := finishDelivery H (run F sealing)
    buildWithDelivery F H okR okC finishR finishC pub.pool pub.deploymentDomain pub.nextPairIndex
        (ownerKey w.sk) (nullifierHash w.sk w.salt) a =
      ((qs F fields ++ qs F sealing).map .permutation ++ delivery.1, delivery.2) := by
  dsimp only
  have hj := buildWithSeal_spend okR okC finishR finishC pub w h
  dsimp only at hj
  have hr := congrArg Prod.fst hj
  have hq := congrArg Prod.snd hj
  dsimp only at hr hq
  rw [buildWithDelivery, hr, hq]

theorem finish_delivery_count (H : List U8 → DeliveryDigest)
    (sealed : Option (Option RecipientCipher × ChangeCipher)) :
    (finishDelivery H sealed).1.length ≤
      (match sealed with
        | none => 0
        | some (r, _) => if r.isSome then 3 else 2) := by
  rcases sealed with _ | ⟨r, c⟩
  · simp [finishDelivery]
  · cases hc : validChange c
    · cases r <;> simp [finishDelivery, checkCiphertexts, wrapCiphertexts, hc, eval]
    · cases r with
      | none => simp [finishDelivery, checkCiphertexts, wrapCiphertexts, hc, eval]
      | some r =>
        cases hr : validRecipient r <;>
          simp [finishDelivery, checkCiphertexts, wrapCiphertexts, hc, hr, eval]

private theorem no_sealed_recipient (F : PState → PState) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs) (ha : a.recipient = none)
    (r : RecipientCipher) (c : ChangeCipher) :
    run F (buildWithSeal okR okC finishR finishC pool domain idx pk nf a) ≠
      some (some r, c) := by
  rw [buildWithSeal, run_bind]
  simp only [sealFields, ha, Option.map_none, runSealCommitments]
  split
  · simp [run]
  · cases hr : (run F (buildFields pk nf a)).recipient with
    | none =>
      rw [run_map]
      generalize run F _ = result
      cases result <;> simp
    | some _ => simp [run]

theorem build_with_delivery_count (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs) :
    (buildWithDelivery F H okR okC finishR finishC pool domain idx pk nf a).1.length ≤
      (if a.recipient.isSome then 42 else 35) := by
  rw [buildWithDelivery, List.length_append, List.length_map]
  have hp := buildWithSeal_count_le F okR okC finishR finishC pool domain idx pk nf a
  have hd := finish_delivery_count H
    (run F (buildWithSeal okR okC finishR finishC pool domain idx pk nf a))
  cases hs : run F (buildWithSeal okR okC finishR finishC pool domain idx pk nf a) with
  | none =>
    rw [hs] at hd
    split at hp <;> simp_all <;> omega
  | some pair =>
    rcases pair with ⟨r, c⟩
    rw [hs] at hd
    cases r with
    | none => split at hp <;> simp_all <;> omega
    | some r =>
      cases ha : a.recipient with
      | none => exact (no_sealed_recipient F okR okC finishR finishC pool domain idx pk nf
          a ha r c hs).elim
      | some _ => simp_all; omega

/-- Fixed-size framing witnesses. Change explicitly exercises the allowed
nonzero view tag. The remaining bytes can be arbitrary. -/
theorem delivery_framing_examples :
    ∃ c : ChangeCipher, ∃ r : RecipientCipher,
      validChange c = true ∧ validRecipient r = true := by
  refine ⟨⟨envelopePrefix 2#u8 0#u8 0#u8 ++ (7#u8 :: List.replicate 120 0#u8),
      by rw [List.length_append, List.length_cons, List.length_replicate]; rfl⟩,
    ⟨(envelopePrefix 1#u8 100#u8 122#u8 ++ [0#u8]) ++ List.replicate 1216 0#u8,
      by rw [List.length_append, List.length_replicate]; rfl⟩, ?_, ?_⟩
  · rw [validChange, List.take_left' (by rfl)]
    simp
  · rw [validRecipient, List.take_left' (by rfl)]
    simp

#print axioms wrap_change_rejected
#print axioms wrap_withdrawal
#print axioms wrap_transfer
#print axioms build_with_delivery_spend
#print axioms finish_delivery_count
#print axioms build_with_delivery_count
#print axioms delivery_framing_examples

end AspisE2E.F2Night
