import F2NightDeliverySalt

/-! Construct a selected depth-20 public row with a zero nullifier. Both
candidate runs use the same input and the same sealing continuations. -/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open AspisR1.PublicByteCodec (Bytes)
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisE2E.F2Fac (Matches wordsOf put erase fill)
open AspisE2E.WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)

attribute [local irreducible] R0P.poseidonPermutation

private theorem outputFields20_replace (F : PState → PState) (nf new anchor : Key)
    (a : FieldInputs20) :
    run F (outputFields20 new anchor a) =
        {run F (outputFields20 nf anchor a) with nullifier := new} ∧
      qs F (outputFields20 new anchor a) = qs F (outputFields20 nf anchor a) := by
  simp only [outputFields20, run_bind, qs_bind]
  cases a.recipient <;> simp [run, qs, run_map, qs_map]

private theorem buildFields20_replace (F : PState → PState) (pk nf new : Key)
    (a : FieldInputs20) :
    run F (buildFields20 pk new a) = (run F (buildFields20 pk nf a)).map
        (fun f => {f with nullifier := new}) ∧
      qs F (buildFields20 pk new a) = qs F (buildFields20 pk nf a) := by
  simp only [buildFields20, run_bind, qs_bind]
  cases run F (inputMembership20 pk a.inputValue a.asset a.inputSalt a.index a.siblings) with
  | none => exact ⟨rfl, rfl⟩
  | some pair =>
    rcases pair with ⟨_, anchor⟩
    obtain ⟨hr, hq⟩ := outputFields20_replace F nf new anchor a
    simp only [run_map, qs_map, Option.map_some, hr, hq, and_self]

private theorem paymentWithFields_replace (template : I3.Payment32) (f : HonestFields)
    (new : Key) (digest : DeliveryDigest) (compiled : I1.Compilation) :
    (paymentWithFields template {f with nullifier := new} digest).map
        (fun p => I3.publicOf32 p compiled) =
      (paymentWithFields template f digest).map
        (fun p => put (I3.publicOf32 p compiled) (wordsOf new)) := by
  rcases f with ⟨_, _, _, recipient⟩
  cases template <;> cases recipient <;> rfl

/-- Replacing the supplied nullifier preserves the ordered operation list
and all public fields except those eight words, on both returns and stops. -/
theorem buildTypedDelivery20_replace (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf new : Key) (a : FieldInputs20) (template : I3.Payment32) (compiled : I1.Compilation) :
    let real := buildTypedDelivery20 F H okR okC finishR finishC pool domain idx pk nf a template
    let changed := buildTypedDelivery20 F H okR okC finishR finishC pool domain idx pk new a template
    changed.1 = real.1 ∧
      changed.2.map (fun p => I3.publicOf32 p compiled) =
        real.2.map (fun p => put (I3.publicOf32 p compiled) (wordsOf new)) := by
  dsimp only
  obtain ⟨hr, hq⟩ := buildFields20_replace F pk nf new a
  cases hf : run F (buildFields20 pk nf a) with
  | none =>
    rw [hf] at hr
    simp only [buildTypedDelivery20, hf, hr, hq, Option.map_none, and_self]
  | some f =>
    rw [hf] at hr
    change run F (buildFields20 pk new a) = some {f with nullifier := new} at hr
    rw [buildTypedDelivery20_after_fields F H okR okC finishR finishC pool domain idx
      pk new a template _ hr,
      buildTypedDelivery20_after_fields F H okR okC finishR finishC pool domain idx
        pk nf a template f hf, hq]
    have hseal : sealFields20 okR okC finishR finishC pool domain idx a {f with nullifier := new} =
        sealFields20 okR okC finishR finishC pool domain idx a f := rfl
    simp only [hseal, true_and]
    cases (finishDelivery H (run F (sealFields20 okR okC finishR finishC pool domain idx a f))).2 with
    | none => rfl
    | some digest => exact paymentWithFields_replace template f new digest compiled

/-- A caller that supplies a valid occurrence can construct the erased row
without the nullifier digest and recover the original row by filling it. -/
theorem buildTypedDelivery20_selected_mask (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nk : Key) (a : FieldInputs20) (template : I3.Payment32) (compiled : I1.Compilation)
    (salts : List Key) (i : Nat) (hs : salts[i]? = some a.inputSalt) :
    let real := buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC pool domain idx
      pk (nullifierHash nk a.inputSalt) a template
    let masked := buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC pool domain idx
      pk 0 a template
    masked.1 = real.1 ∧
      masked.2.map (fun p => I3.publicOf32 p compiled) =
        real.2.map (fun p => erase (I3.publicOf32 p compiled) (some i)) ∧
      masked.2.map (fun p => fill (salts.map (nullifierHash nk)) (I3.publicOf32 p compiled) (some i)) =
        real.2.map (fun p => I3.publicOf32 p compiled) := by
  dsimp only
  obtain ⟨hq, hm⟩ := buildTypedDelivery20_replace poseidonPermutation H okR okC finishR finishC
    pool domain idx pk (nullifierHash nk a.inputSalt) 0 a template compiled
  change _ = _ at hq
  change _ = _ at hm
  refine ⟨hq, hm, ?_⟩
  have hf : ∀ p, (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC pool domain idx
      pk (nullifierHash nk a.inputSalt) a template).2 = some p →
      fill (salts.map (nullifierHash nk)) (erase (I3.publicOf32 p compiled) (some i)) (some i) =
        I3.publicOf32 p compiled := fun p hp =>
    F2Fac.fill_erase salts nk _ _
      (buildTypedDelivery20_matches H okR okC finishR finishC pool domain idx pk nk a template
        p compiled salts i hs hp)
  have hfilled := congrArg (Option.map (fun p => fill (salts.map (nullifierHash nk)) p (some i))) hm
  simp only [Option.map_map, Function.comp_def] at hfilled
  rw [hfilled]
  cases hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC pool domain idx
      pk (nullifierHash nk a.inputSalt) a template).2 with
  | none => rfl
  | some p => exact congrArg some (hf p hp)

#print axioms buildTypedDelivery20_replace
#print axioms buildTypedDelivery20_selected_mask

end AspisE2E.F2Night
