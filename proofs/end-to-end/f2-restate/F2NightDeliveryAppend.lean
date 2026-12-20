import F2NightAppendReturn

/-! Successful candidate sealing supplies the wallet's commitment sentinel
for the append correspondence. -/

set_option autoImplicit false
set_option maxRecDepth 8192

noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std
open AspisR1.PublicByteCodec (Bytes)
open AspisRefine.G37 (WalletBuilt)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisE2E.IdealKeyRecovery AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_map)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2Fac (wordsOf)
open R0P (poseidonPermutation)

attribute [local irreducible] R0P.poseidonPermutation

private theorem seventh_word_nonzero (k : Key) (h : k 7 ≠ 0) :
    ((wordsOf k)[7]!).val ≠ 0 := by
  have hi : 7 < (wordsOf k).val.length := by simp
  have he : (wordsOf k).val[7]! = (wordsOf k).val[7]'hi :=
    getElem!_pos (wordsOf k).val 7 hi
  rw [Array.getElem!_Nat_eq, he]
  simp only [wordsOf, Array.make_val, List.getElem_ofFn]
  intro hzero
  change (k 7).val = 0 at hzero
  apply h
  rw [← ZMod.natCast_zmod_val (k 7), hzero, Nat.cast_zero]

private theorem zero_change_stops (F : PState → PState) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher) (finishC : SealContext → Option ChangeCipher)
    (pool domain : Bytes) (idx : Nat) (a : FieldInputs20) (f : HonestFields)
    (hr : f.recipient = none) (hz : f.change 7 = 0) :
    run F (sealFields20 okR okC finishR finishC pool domain idx a f) = none := by
  unfold sealFields20
  rw [hr]
  cases a.recipient with
  | some r => simp [runSealCommitments, run]
  | none =>
    simp only [Option.map_none, runSealCommitments, Option.isSome_none, ne_self_iff_false,
      or_false]
    split
    · rfl
    · change run F ((show PermQ M31Exact (Option ChangeCipher) from
        match prepareSealContext pool domain (2 * idx) f.change with
        | none => .ret none
        | some c => sealCommitment okC finishC (sealOpeningBytes a.asset a.change) c).map
          (Option.map fun c => (none, c))) = none
      simp [prepareSealContext, hz, run_map, run]

private theorem zero_recipient_stops (F : PState → PState) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher) (finishC : SealContext → Option ChangeCipher)
    (pool domain : Bytes) (idx : Nat) (a : FieldInputs20) (f : HonestFields) (r : Key)
    (hr : f.recipient = some r) (hz : r 7 = 0) :
    run F (sealFields20 okR okC finishR finishC pool domain idx a f) = none := by
  unfold sealFields20
  rw [hr]
  cases a.recipient with
  | none => simp [runSealCommitments, run]
  | some o =>
    simp only [Option.map_some, runSealCommitments, Option.isSome_some, ne_self_iff_false,
      or_false]
    split
    · rfl
    · simp [prepareSealContext, hz, run]

private theorem payment_walletBuilt (F : PState → PState) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher) (finishC : SealContext → Option ChangeCipher)
    (pool domain : Bytes) (idx : Nat) (a : FieldInputs20) (f : HonestFields)
    (d : DeliveryDigest) (template payment : I3.Payment32)
    (hp : paymentWithFields template f d = some payment)
    (hs : (run F (sealFields20 okR okC finishR finishC pool domain idx a f)).isSome = true) :
    WalletBuilt payment := by
  cases hr : f.recipient with
  | none =>
    have hz : f.change 7 ≠ 0 := by
      intro hz
      rw [zero_change_stops F okR okC finishR finishC pool domain idx a f hr hz] at hs
      cases hs
    cases template <;> simp [paymentWithFields, hr] at hp
    subst payment
    exact seventh_word_nonzero _ hz
  | some r =>
    have hz : r 7 ≠ 0 := by
      intro hz
      rw [zero_recipient_stops F okR okC finishR finishC pool domain idx a f r hr hz] at hs
      cases hs
    cases template <;> simp [paymentWithFields, hr] at hp
    subst payment
    exact seventh_word_nonzero _ hz

theorem buildTypedDelivery20_walletBuilt (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template payment : I3.Payment32)
    (hp : (buildTypedDelivery20 F H okR okC finishR finishC pool domain idx pk nf a template).2 =
      some payment) :
    WalletBuilt payment := by
  cases hf : run F (buildFields20 pk nf a) with
  | none => simp [buildTypedDelivery20, hf] at hp
  | some f =>
    rw [buildTypedDelivery20_after_fields F H okR okC finishR finishC pool domain idx
      pk nf a template f hf] at hp
    cases hs : run F (sealFields20 okR okC finishR finishC pool domain idx a f) with
    | none => simp [hs, finishDelivery] at hp
    | some c =>
      rw [hs] at hp
      cases hd : (finishDelivery H (some c)).2 with
      | none => simp [hd] at hp
      | some d =>
        rw [hd] at hp
        apply payment_walletBuilt F okR okC finishR finishC pool domain idx a f d template payment hp
        rw [hs]
        rfl

/-- The returning builder itself supplies the wallet's nonzero limb check. -/
theorem buildTypedDelivery20_append_words (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template payment : I3.Payment32)
    (compiled : I1.Compilation)
    (hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC
      pool domain idx pk nf a template).2 = some payment)
    (hc : I3.CompileReturn32 payment compiled) :
    ∃ f, run poseidonPermutation (buildFields20 pk nf a) = some f ∧
      let v := PTOP.R2L.Compile.semanticView (I3.publicOf32 payment compiled)
      appendWords (run poseidonPermutation
        (buildAppend (typedAppendInputs v) f.change f.recipient)) = typedAppendWords v :=
  buildTypedDelivery20_compile_append H okR okC finishR finishC pool domain idx
    pk nf a template payment compiled hp hc
    (buildTypedDelivery20_walletBuilt _ H okR okC finishR finishC pool domain idx
      pk nf a template payment hp)

#print axioms buildTypedDelivery20_walletBuilt
#print axioms buildTypedDelivery20_append_words

end AspisE2E.F2Night
