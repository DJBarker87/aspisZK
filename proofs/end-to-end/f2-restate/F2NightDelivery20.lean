import F2NightInputMembership
import F2NightDeliveryFields

/-! Depth-20 input witness construction for the separate delivery candidate. -/

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open AspisR1.PublicByteCodec (Bytes)
open AspisE2E.IdealKeyRecovery AspisE2E.ExtractorCost AspisE2E.F2CountExt
open AspisE2E.F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation noteCommitment)

structure FieldInputs20 where
  asset : M31Exact
  inputValue : M31Exact
  inputSalt : Key
  index : U32
  siblings : Fin 20 → Key
  change : OutputOpening
  recipient : Option OutputOpening

def outputFields20 (nf anchor : Key) (a : FieldInputs20) : PermQ M31Exact HonestFields :=
  (outputCommitment a.asset a.change).bind fun change =>
    match a.recipient with
    | none => .ret ⟨nf, anchor, change, none⟩
    | some o => (outputCommitment a.asset o).map fun r => ⟨nf, anchor, change, some r⟩

def buildFields20 (pk nf : Key) (a : FieldInputs20) : PermQ M31Exact (Option HonestFields) :=
  (inputMembership20 pk a.inputValue a.asset a.inputSalt a.index a.siblings).bind
    fun result => match result with
    | none => .ret none
    | some (_, anchor) => (outputFields20 nf anchor a).map some

def sealFields20 (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (a : FieldInputs20) (f : HonestFields) :
    PermQ M31Exact (Option (Option RecipientCipher × ChangeCipher)) :=
  runSealCommitments okR okC finishR finishC pool domain idx
    (sealOpeningBytes a.asset a.change, f.change)
    (a.recipient.map (sealOpeningBytes a.asset)) f.recipient

def buildTypedDelivery20 (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template : I3.Payment32) :
    List DeliveryOperation × Option I3.Payment32 :=
  let fields := buildFields20 pk nf a
  let prior := (qs F fields).map DeliveryOperation.permutation
  match run F fields with
  | none => (prior, none)
  | some f =>
    let sealing := sealFields20 okR okC finishR finishC pool domain idx a f
    let delivery := finishDelivery H (run F sealing)
    finishTypedPayment template f (prior ++ (qs F sealing).map .permutation ++ delivery.1, delivery.2)

private theorem outputCommitment_count (F : PState → PState) (asset : M31Exact)
    (opening : OutputOpening) :
    (qs F (outputCommitment asset opening)).length = 3 :=
  (congrArg Prod.snd (eval_noteCommitment F opening.owner opening.value asset opening.salt)).trans
    (noteCommitmentP_snd F opening.owner opening.value asset opening.salt)

theorem outputFields20_count (F : PState → PState) (nf anchor : Key) (a : FieldInputs20) :
    (qs F (outputFields20 nf anchor a)).length = if a.recipient.isSome then 6 else 3 := by
  rw [outputFields20, qs_bind, List.length_append, outputCommitment_count]
  cases a.recipient <;> simp [qs_map, outputCommitment_count, qs]

theorem buildFields20_phases (F : PState → PState) (pk nf : Key) (a : FieldInputs20) :
    let p := inputMembership20 pk a.inputValue a.asset a.inputSalt a.index a.siblings
    qs F (buildFields20 pk nf a) =
      qs F p ++ match run F p with
        | none => []
        | some (_, anchor) => qs F (outputFields20 nf anchor a) := by
  dsimp only
  rw [buildFields20, qs_bind]
  cases run F _ with
  | none => rfl
  | some pair => cases pair; simp [qs_map]

theorem buildFields20_count (F : PState → PState) (pk nf : Key) (a : FieldInputs20) :
    (qs F (buildFields20 pk nf a)).length =
      if a.index.val < 2 ^ 20 then 23 + (if a.recipient.isSome then 6 else 3) else 0 := by
  rw [buildFields20_phases, List.length_append, inputMembership20_count]
  split
  · rename_i hi
    have hr : ∃ leaf anchor, run F (inputMembership20 pk a.inputValue a.asset a.inputSalt
        a.index a.siblings) = some (leaf, anchor) := by
      simp only [inputMembership20, membershipQuery, ite_eq_left hi, run_bind, run_map]
      exact ⟨_, _, rfl⟩
    obtain ⟨leaf, anchor, hr⟩ := hr
    rw [hr, outputFields20_count]
  · rename_i hi
    rw [(inputMembership20_out_of_range F pk a.inputValue a.asset a.inputSalt
      a.index a.siblings (Nat.le_of_not_gt hi)).1]
    rfl

theorem sealFields20_count_le (F : PState → PState) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher) (finishC : SealContext → Option ChangeCipher)
    (pool domain : Bytes) (idx : Nat) (a : FieldInputs20) (f : HonestFields) :
    (qs F (sealFields20 okR okC finishR finishC pool domain idx a f)).length ≤
      if a.recipient.isSome then 6 else 3 := by
  have h := seal_commitments_count_le F okR okC finishR finishC pool domain idx
    (sealOpeningBytes a.asset a.change, f.change)
    (a.recipient.map (sealOpeningBytes a.asset)) f.recipient
  simp only [Option.isSome_map] at h
  unfold sealFields20
  split <;> simp_all

theorem buildTypedDelivery20_out_of_range (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template : I3.Payment32) (hi : 2 ^ 20 ≤ a.index.val) :
    buildTypedDelivery20 F H okR okC finishR finishC pool domain idx pk nf a template =
      ([], none) := by
  have hr := (inputMembership20_out_of_range F pk a.inputValue a.asset a.inputSalt
    a.index a.siblings hi).1
  simp only [buildTypedDelivery20]
  have hq : qs F (buildFields20 pk nf a) = [] := by
    apply List.length_eq_zero_iff.mp
    rw [buildFields20_count, ite_eq_right (Nat.not_lt.mpr hi)]
  rw [hq]
  simp [buildFields20, run_bind, hr, run]

open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisE2E.PoseidonBridge
open AspisContracts.CoreSliceIteratorModel

private theorem output_commitment_run (o : OutputOpening) (asset : M31Exact) :
    run poseidonPermutation (outputCommitment asset o) =
      noteCommitment o.owner o.value asset o.salt :=
  (congrArg Prod.fst (eval_noteCommitment poseidonPermutation o.owner o.value asset o.salt)).trans
    (noteCommitmentP_fst o.owner o.value asset o.salt)

theorem buildFields20_refines (view : FieldView2) (proj : FieldProjection2 view)
    (owner salt leaf : Digest12) (value asset index : U32) (siblings : Fin 20 → Digest12)
    (ho : CanonicalWords11 owner) (hs : CanonicalWords11 salt)
    (hv : Canon value) (ha : Canon asset) (hi : index.val < 2 ^ 20)
    (hpath : ∀ i, CanonicalWords11 (siblings i))
    (hleaf : AspisX2.aspis_statement.pool_v1.format.pool_v1_note_commitment
      owner value asset salt = .ok leaf)
    (nf : Key) (change : OutputOpening) (recipient : Option OutputOpening) :
    let a : FieldInputs20 := ⟨absM31 asset, absM31 value, absDigest salt,
      index, absDigest ∘ siblings, change, recipient⟩
    let p := buildFields20 (absDigest owner) nf a
    let leafQ := noteCommitmentQ (absDigest owner) a.inputValue a.asset a.inputSalt
    ∃ root trace, membershipSource index siblings leaf = .ok (.root root trace) ∧
      CanonicalWords11 root ∧
      run poseidonPermutation p = some ⟨nf, absDigest root,
        noteCommitment change.owner change.value a.asset change.salt,
        recipient.map (fun o => noteCommitment o.owner o.value a.asset o.salt)⟩ ∧
      qs poseidonPermutation p = qs poseidonPermutation leafQ ++ trace.map absState16 ++
        qs poseidonPermutation (outputFields20 nf (absDigest root) a) := by
  dsimp only
  obtain ⟨root, trace, hsrc, hc, hrun, htrace⟩ :=
    inputMembership20_refines view proj owner salt leaf value asset index siblings
      ho hs hv ha hi hpath hleaf
  refine ⟨root, trace, hsrc, hc, ?_, ?_⟩
  · rw [buildFields20, run_bind, hrun, run_map, outputFields20, run_bind, output_commitment_run]
    cases recipient <;> simp [run, run_map, output_commitment_run]
  · rw [buildFields20_phases, hrun, htrace]

theorem buildTypedDelivery20_after_fields (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template : I3.Payment32) (f : HonestFields)
    (hf : run F (buildFields20 pk nf a) = some f) :
    let p := sealFields20 okR okC finishR finishC pool domain idx a f
    let d := finishDelivery H (run F p)
    buildTypedDelivery20 F H okR okC finishR finishC pool domain idx pk nf a template =
      ((qs F (buildFields20 pk nf a) ++ qs F p).map .permutation ++ d.1,
        d.2.bind (paymentWithFields template f)) := by
  simp [buildTypedDelivery20, hf, finishTypedPayment, List.map_append]

theorem wordsOf_absDigest (d : Digest12) (hd : CanonicalWords11 d) :
    AspisE2E.F2Fac.wordsOf (absDigest d) = d := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi8 : i < 8 := by simpa using hj
  apply UScalar.eq_of_val_eq
  simp only [AspisE2E.F2Fac.wordsOf, Array.make_val, List.getElem_ofFn]
  change (absM31 (arrayAt d ⟨i, hi8⟩)).val = d.val[i].val
  rw [absM31_eq_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (canon_of_canonicalWords11 d hd ⟨i, hi8⟩)]
  rfl

/-- A returned request carries the literal canonical anchor words of the
source-mirror root, and the digest returned by the framing and hash phase. -/
theorem buildTypedDelivery20_anchor (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template payment : I3.Payment32)
    (compiled : I1.Compilation) (f : HonestFields) (root : Digest12)
    (hf : run F (buildFields20 pk nf a) = some f) (hc : CanonicalWords11 root)
    (ha : f.anchor = absDigest root)
    (hp : (buildTypedDelivery20 F H okR okC finishR finishC pool domain idx pk nf a template).2 =
      some payment) :
    let v := Compile.semanticView (I3.publicOf32 payment compiled)
    v.anchor = root ∧
      (finishDelivery H (run F (sealFields20 okR okC finishR finishC pool domain idx a f))).2 =
        some v.delivery_digest := by
  dsimp only
  rw [buildTypedDelivery20_after_fields F H okR okC finishR finishC pool domain idx
    pk nf a template f hf] at hp
  cases h : (finishDelivery H
      (run F (sealFields20 okR okC finishR finishC pool domain idx a f))).2 with
  | none => simp [h] at hp
  | some digest =>
    rw [h] at hp
    change paymentWithFields template f digest = some payment at hp
    obtain ⟨hanchor, _, _, _, hdigest⟩ := payment_fields template payment f digest compiled hp
    refine ⟨?_, congrArg some hdigest.symm⟩
    rw [hanchor, ha, wordsOf_absDigest root hc]

theorem buildFields20_in_range_returns (F : PState → PState) (pk nf : Key)
    (a : FieldInputs20) (hi : a.index.val < 2 ^ 20) :
    ∃ f, run F (buildFields20 pk nf a) = some f := by
  simp only [buildFields20, inputMembership20, membershipQuery, ite_eq_left hi,
    run_bind, run_map, Option.map_some]
  exact ⟨_, rfl⟩

theorem buildTypedDelivery20_failed_seal (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template : I3.Payment32) (f : HonestFields)
    (hf : run F (buildFields20 pk nf a) = some f)
    (hs : run F (sealFields20 okR okC finishR finishC pool domain idx a f) = none) :
    buildTypedDelivery20 F H okR okC finishR finishC pool domain idx pk nf a template =
      ((qs F (buildFields20 pk nf a) ++
        qs F (sealFields20 okR okC finishR finishC pool domain idx a f)).map .permutation, none) := by
  rw [buildTypedDelivery20_after_fields F H okR okC finishR finishC pool domain idx
    pk nf a template f hf]
  simp [hs, finishDelivery]

#print axioms outputFields20_count
#print axioms buildFields20_phases
#print axioms buildFields20_count
#print axioms sealFields20_count_le
#print axioms buildTypedDelivery20_out_of_range
#print axioms buildFields20_refines
#print axioms buildTypedDelivery20_after_fields
#print axioms wordsOf_absDigest
#print axioms buildTypedDelivery20_anchor
#print axioms buildFields20_in_range_returns
#print axioms buildTypedDelivery20_failed_seal

end AspisE2E.F2Night
