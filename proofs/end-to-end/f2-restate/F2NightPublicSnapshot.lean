import F2NightDeliverySnapshot
import F2NightDeliveryMask

/-! Construct a complete selected typed public row from delivery and the
assigned input snapshot, and fill it at the original salt occurrence. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std ProverAspis PTOP.R2L ManySpend.RrFix
open aspis_statement.pool_v1
open pair_tree_profile pair_terminal
open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisR1.PublicByteCodec (Bytes)
open AspisE2E.IdealKeyRecovery AspisE2E.F2CountExt
open AspisE2E.F2Fac (Matches erase fill)
open AspisE2E.WitnessHardnessN1 (Key)
open PTOP.R2L.Inhab3 (StdChunks16)
open R0P (poseidonPermutation nullifierHash)

attribute [local irreducible] R0P.poseidonPermutation

def snapshotPublic (s : PoolV1PairLiveSnapshotV1) (r : I3.Payment32 × AfterstateWords) :
    TypedPublic :=
  let after : PoolV1PairVerifiedAfterstateV1 :=
    ⟨U64.wrapping_add s.next_pair_index 1#u64, r.2.2.1, r.2.2.2⟩
  let late : PoolV1PairLatePublicStatementV1 := ⟨s, after⟩
  match r.1 with
  | .PrivateTransfer p => .Transfer p late
  | .Withdrawal p => .Withdrawal p late

def buildSnapshotPublic20 (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes)
    (s : PoolV1PairLiveSnapshotV1) (pk nf : Key) (a : FieldInputs20) (template : I3.Payment32) :
    List DeliveryOperation × Option TypedPublic :=
  let r := buildDeliveryAppend20 F H okR okC finishR finishC pool domain s pk nf a template
  (r.1, r.2.map (snapshotPublic s))

theorem buildSnapshotPublic20_isSome (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes)
    (s : PoolV1PairLiveSnapshotV1) (pk nf : Key) (a : FieldInputs20) (template : I3.Payment32) :
    (buildSnapshotPublic20 F H okR okC finishR finishC pool domain s pk nf a template).2.isSome =
      (buildTypedDelivery20 F H okR okC finishR finishC pool domain s.next_pair_index.val
        pk nf a template).2.isSome := by
  dsimp only [buildSnapshotPublic20, buildDeliveryAppend20]
  cases (buildTypedDelivery20 F H okR okC finishR finishC pool domain s.next_pair_index.val
    pk nf a template).2 <;> rfl

private theorem snapshotPublic_compilation (s : PoolV1PairLiveSnapshotV1)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hc : CompileReturnAt payment s compiled) :
    snapshotPublic s (payment, typedAfterstateWords (Compile.semanticView (I3.publicOf32 payment compiled))) =
      I3.publicOf32 payment compiled := by
  obtain ⟨hc', hs⟩ := compileReturnAt_snapshot payment s compiled hc
  have hi := compile_append_index payment compiled hc'
  rw [hs] at hi
  let late := compiled.public_statement
  have hlate :
      (⟨s, ⟨U64.wrapping_add s.next_pair_index 1#u64, late.candidate_afterstate.next_root,
        late.candidate_afterstate.next_frontier⟩⟩ : PoolV1PairLatePublicStatementV1) = late := by
    change _ = compiled.public_statement
    rw [← hi, ← hs]
  have hb := congrArg (fun t : PoolV1PairLatePublicStatementV1 => (show TypedPublic from
    match payment with
    | .PrivateTransfer p => .Transfer p t
    | .Withdrawal p => .Withdrawal p t)) hlate
  simp only [typedAfterstateWords, Compile.semantic_transition]
  cases payment <;> exact hb

theorem buildSnapshotPublic20_compiler (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes)
    (s : PoolV1PairLiveSnapshotV1) (pk nf : Key) (a : FieldInputs20)
    (template payment : I3.Payment32) (compiled : I1.Compilation)
    (hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC
      pool domain s.next_pair_index.val pk nf a template).2 = some payment)
    (hc : CompileReturnAt payment s compiled) :
    (buildSnapshotPublic20 poseidonPermutation H okR okC finishR finishC
      pool domain s pk nf a template).2 = some (I3.publicOf32 payment compiled) := by
  dsimp only [buildSnapshotPublic20]
  rw [buildDeliveryAppend20_compiler H okR okC finishR finishC pool domain s pk nf a
    template payment compiled hp hc, Option.map_some, snapshotPublic_compilation s payment compiled hc]

private theorem masked_payment_append (s : PoolV1PairLiveSnapshotV1)
    (payment masked : I3.Payment32) (compiled : I1.Compilation) (i : Nat)
    (h : I3.publicOf32 masked compiled = erase (I3.publicOf32 payment compiled) (some i)) :
    paymentAppendQuery s masked = paymentAppendQuery s payment ∧
      ∀ words, snapshotPublic s (masked, words) =
        erase (snapshotPublic s (payment, words)) (some i) := by
  cases payment <;> cases masked <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩

theorem buildSnapshotPublic20_selected (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes)
    (s : PoolV1PairLiveSnapshotV1) (pk nk : Key) (a : FieldInputs20)
    (template payment : I3.Payment32) (compiled : I1.Compilation)
    (salts : List Key) (i : Nat) (hs : salts[i]? = some a.inputSalt)
    (hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC
      pool domain s.next_pair_index.val pk (nullifierHash nk a.inputSalt) a template).2 = some payment)
    (hc : CompileReturnAt payment s compiled) :
    let r := buildSnapshotPublic20 poseidonPermutation H okR okC finishR finishC
      pool domain s pk 0 a template
    let p := I3.publicOf32 payment compiled
    r.2 = some (erase p (some i)) ∧ Matches salts nk p (some i) ∧
      r.2.map (fun erased => fill (salts.map (nullifierHash nk)) erased (some i)) = some p ∧
      r.1 = (buildSnapshotPublic20 poseidonPermutation H okR okC finishR finishC pool domain
        s pk (nullifierHash nk a.inputSalt) a template).1 := by
  dsimp only
  obtain ⟨ht, hm, _⟩ := buildTypedDelivery20_selected_mask H okR okC finishR finishC pool domain
    s.next_pair_index.val pk nk a template compiled salts i hs
  rw [hp, Option.map_some] at hm
  cases hz : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC pool domain
      s.next_pair_index.val pk 0 a template).2 with
  | none => simp [hz] at hm
  | some masked =>
    simp only [hz, Option.map_some] at hm
    obtain ⟨hq, hmasked⟩ := masked_payment_append s payment masked compiled i (Option.some.inj hm)
    have hreal := buildSnapshotPublic20_compiler H okR okC finishR finishC pool domain
      s pk (nullifierHash nk a.inputSalt) a template payment compiled hp hc
    dsimp only [buildSnapshotPublic20, buildDeliveryAppend20] at hreal
    rw [hp] at hreal
    have he : (buildSnapshotPublic20 poseidonPermutation H okR okC finishR finishC pool domain
        s pk 0 a template).2 = some (erase (I3.publicOf32 payment compiled) (some i)) := by
      dsimp only [buildSnapshotPublic20, buildDeliveryAppend20]
      rw [hz]
      simp only [Option.map_some, hq, hmasked]
      exact congrArg (Option.map (fun p => erase p (some i))) hreal
    have hmatch := buildTypedDelivery20_matches H okR okC finishR finishC pool domain
      s.next_pair_index.val pk nk a template payment compiled salts i hs hp
    refine ⟨he, hmatch, ?_, ?_⟩
    · rw [he, Option.map_some, F2Fac.fill_erase salts nk _ _ hmatch]
    · dsimp only [buildSnapshotPublic20, buildDeliveryAppend20]
      rw [hp, hz]
      simp only [ht, hq]

/-- At a canonical source salt occurrence, fill restores the compiler row
whose semantic nullifier is the literal client nullifier output. -/
theorem buildSnapshotPublic20_source_salt (chunks : StdChunks16)
    (nk salt : Digest12) (hnk : CanonicalWords11 nk) (hsalt : CanonicalWords11 salt)
    (H : List U8 → DeliveryDigest) (okR okC : Bool)
    (finishR : SealContext → Option RecipientCipher) (finishC : SealContext → Option ChangeCipher)
    (pool domain : Bytes) (s : PoolV1PairLiveSnapshotV1) (pk : Key) (a : FieldInputs20)
    (template payment : I3.Payment32) (compiled : I1.Compilation) (salts : List Key) (i : Nat)
    (ha : a.inputSalt = absDigest salt) (hs : salts[i]? = some a.inputSalt)
    (hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC pool domain
      s.next_pair_index.val pk (nullifierHash (absDigest nk) a.inputSalt) a template).2 =
        some payment)
    (hc : CompileReturnAt payment s compiled) :
    let pub := I3.publicOf32 payment compiled
    let r := buildSnapshotPublic20 poseidonPermutation H okR okC finishR finishC
      pool domain s pk 0 a template
    aspis_statement.pool_v1.format.pool_v1_nullifier nk salt =
      .ok (Compile.semanticView pub).nullifier ∧
      Matches salts (absDigest nk) pub (some i) ∧
      r.2 = some (erase pub (some i)) ∧
      r.2.map (fun row => fill (salts.map (nullifierHash (absDigest nk))) row (some i)) =
        some pub := by
  obtain ⟨hsource, _, _⟩ := buildTypedDelivery20_source_salt chunks nk salt hnk hsalt
    H okR okC finishR finishC pool domain s.next_pair_index.val pk a template payment compiled
    salts i ha hs hp
  obtain ⟨herase, hm, hfill, _⟩ := buildSnapshotPublic20_selected H okR okC finishR finishC
    pool domain s pk (absDigest nk) a template payment compiled salts i hs hp hc
  exact ⟨hsource, hm, herase, hfill⟩

#print axioms buildSnapshotPublic20_isSome
#print axioms snapshotPublic_compilation
#print axioms buildSnapshotPublic20_compiler
#print axioms buildSnapshotPublic20_selected
#print axioms buildSnapshotPublic20_source_salt

end AspisE2E.F2Night
