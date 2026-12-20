import F2NightNullifierEntry
import F2NightDeliveryBind

/-! Nullifier attribution for returned depth-20 wallet payloads.
The salt occurrence is supplied by the caller on the same input as delivery. -/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std ProverAspis PTOP.R2L ManySpend.RrFix
open AspisR1.PublicByteCodec (Bytes)
open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisE2E.F2Fac (Matches wordsOf fill erase)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R19.MemoizedProgramLaw (eval)
open PTOP.R2L.Inhab3 (StdChunks16)
open R0P (poseidonPermutation nullifierHash)

attribute [local irreducible] R0P.poseidonPermutation

private theorem outputFields20_nullifier (F : PState → PState)
    (nf anchor : Key) (a : FieldInputs20) :
    (run F (outputFields20 nf anchor a)).nullifier = nf := by
  rw [outputFields20, run_bind]
  cases a.recipient <;> simp [run, run_map]

private theorem buildFields20_nullifier (F : PState → PState) (pk nf : Key)
    (a : FieldInputs20) (f : HonestFields) (hf : run F (buildFields20 pk nf a) = some f) :
    f.nullifier = nf := by
  rw [buildFields20, run_bind] at hf
  cases hm : run F (inputMembership20 pk a.inputValue a.asset a.inputSalt a.index a.siblings) with
  | none => simp [hm, run] at hf
  | some pair =>
    rcases pair with ⟨leaf, anchor⟩
    rw [hm, run_map] at hf
    rw [← Option.some.inj hf, outputFields20_nullifier]

theorem buildTypedDelivery20_nullifier (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template payment : I3.Payment32)
    (compiled : I1.Compilation)
    (hp : (buildTypedDelivery20 F H okR okC finishR finishC pool domain idx pk nf a template).2 =
      some payment) :
    (Compile.semanticView (I3.publicOf32 payment compiled)).nullifier = wordsOf nf := by
  cases hf : run F (buildFields20 pk nf a) with
  | none => simp [buildTypedDelivery20, hf] at hp
  | some f =>
    rw [buildTypedDelivery20_after_fields F H okR okC finishR finishC pool domain idx
      pk nf a template f hf] at hp
    cases hd : (finishDelivery H
        (run F (sealFields20 okR okC finishR finishC pool domain idx a f))).2 with
    | none => simp [hd] at hp
    | some digest =>
      rw [hd] at hp
      change paymentWithFields template f digest = some payment at hp
      rw [(payment_fields template payment f digest compiled hp).2.1,
        buildFields20_nullifier F pk nf a f hf]

theorem buildTypedDelivery20_matches (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nk : Key) (a : FieldInputs20) (template payment : I3.Payment32)
    (compiled : I1.Compilation) (salts : List Key) (i : Nat)
    (hs : salts[i]? = some a.inputSalt)
    (hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC pool domain idx pk
      (nullifierHash nk a.inputSalt) a template).2 = some payment) :
    Matches salts nk (I3.publicOf32 payment compiled) (some i) :=
  ⟨a.inputSalt, hs, buildTypedDelivery20_nullifier _ H okR okC finishR finishC pool domain idx
    pk _ a template payment compiled hp⟩

/-- The extracted client's nullifier words are the words at the selected
salt occurrence in the returned public payload. -/
theorem buildTypedDelivery20_source_salt (chunks : StdChunks16)
    (nk salt : Digest12) (hnk : CanonicalWords11 nk) (hsalt : CanonicalWords11 salt)
    (H : List U8 → DeliveryDigest) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher) (finishC : SealContext → Option ChangeCipher)
    (pool domain : Bytes) (idx : Nat) (pk : Key) (a : FieldInputs20)
    (template payment : I3.Payment32) (compiled : I1.Compilation) (salts : List Key) (i : Nat)
    (ha : a.inputSalt = absDigest salt) (hs : salts[i]? = some a.inputSalt)
    (hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC pool domain idx pk
      (nullifierHash (absDigest nk) a.inputSalt) a template).2 = some payment) :
    let pub := I3.publicOf32 payment compiled
    let nf := (Compile.semanticView pub).nullifier
    aspis_statement.pool_v1.format.pool_v1_nullifier nk salt = .ok nf ∧
      Matches salts (absDigest nk) pub (some i) ∧
      fill (salts.map (nullifierHash (absDigest nk))) (erase pub (some i)) (some i) = pub := by
  dsimp only
  obtain ⟨nf, he, _, _, hw⟩ := poolNullifier_counted_words chunks nk salt hnk hsalt
  have hr : run poseidonPermutation (nullifierHashQ (absDigest nk) (absDigest salt)) =
      nullifierHash (absDigest nk) (absDigest salt) :=
    (congrArg Prod.fst (eval_nullifierHash poseidonPermutation (absDigest nk) (absDigest salt))).trans
      (nullifierHashP_fst (absDigest nk) (absDigest salt))
  rw [hr, ← ha] at hw
  have hm := buildTypedDelivery20_matches H okR okC finishR finishC pool domain idx pk
    (absDigest nk) a template payment compiled salts i hs hp
  have hf := buildTypedDelivery20_nullifier _ H okR okC finishR finishC pool domain idx pk
    _ a template payment compiled hp
  exact ⟨(hf.trans hw).symm ▸ he, hm, F2Fac.fill_erase salts (absDigest nk) _ _ hm⟩

/-- The change check stops before any recipient validation or SHA query. -/
theorem buildTypedDelivery20_change_framing_stop (F : PState → PState)
    (H : List U8 → DeliveryDigest) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher) (finishC : SealContext → Option ChangeCipher)
    (pool domain : Bytes) (idx : Nat) (pk nf : Key) (a : FieldInputs20)
    (template : I3.Payment32) (f : HonestFields) (r : Option RecipientCipher) (c : ChangeCipher)
    (hf : run F (buildFields20 pk nf a) = some f)
    (hs : run F (sealFields20 okR okC finishR finishC pool domain idx a f) = some (r, c))
    (hc : validChange c = false) :
    buildTypedDelivery20 F H okR okC finishR finishC pool domain idx pk nf a template =
      ((qs F (buildFields20 pk nf a) ++
        qs F (sealFields20 okR okC finishR finishC pool domain idx a f)).map .permutation ++
        [.validate .change], none) := by
  rw [buildTypedDelivery20_after_fields F H okR okC finishR finishC pool domain idx
    pk nf a template f hf]
  simp [hs, finishDelivery, checkCiphertexts, wrapCiphertexts, hc, eval]

/-- With a valid change envelope, an invalid recipient envelope stops after
both ordered validation calls. -/
theorem buildTypedDelivery20_recipient_framing_stop (F : PState → PState)
    (H : List U8 → DeliveryDigest) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher) (finishC : SealContext → Option ChangeCipher)
    (pool domain : Bytes) (idx : Nat) (pk nf : Key) (a : FieldInputs20)
    (template : I3.Payment32) (f : HonestFields) (r : RecipientCipher) (c : ChangeCipher)
    (hf : run F (buildFields20 pk nf a) = some f)
    (hs : run F (sealFields20 okR okC finishR finishC pool domain idx a f) = some (some r, c))
    (hc : validChange c = true) (hr : validRecipient r = false) :
    buildTypedDelivery20 F H okR okC finishR finishC pool domain idx pk nf a template =
      ((qs F (buildFields20 pk nf a) ++
        qs F (sealFields20 okR okC finishR finishC pool domain idx a f)).map .permutation ++
        [.validate .change, .validate .recipient], none) := by
  rw [buildTypedDelivery20_after_fields F H okR okC finishR finishC pool domain idx
    pk nf a template f hf]
  simp [hs, finishDelivery, checkCiphertexts, wrapCiphertexts, hc, hr, eval]

#print axioms buildTypedDelivery20_nullifier
#print axioms buildTypedDelivery20_matches
#print axioms buildTypedDelivery20_source_salt
#print axioms buildTypedDelivery20_change_framing_stop
#print axioms buildTypedDelivery20_recipient_framing_stop

end AspisE2E.F2Night
