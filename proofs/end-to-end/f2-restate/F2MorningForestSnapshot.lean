import F2MorningForestDelivery
import F2NightPublicSnapshot

/-! Reuse the executable append and the exact compiler snapshot equation
after the full 24-level wallet delivery phase. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning

open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_tree_profile
open AspisRefine AspisRefine.G37 AspisRefine.Semantic
open AspisE2E.F2Night AspisE2E.F2CountExt
open AspisE2E.IdealKeyRecovery
open AspisE2E.F2WitnessIdeal (run_bind run_map qs_bind qs_map)
open AspisE2E.F2Fac (erase wordsOf)
open AspisE2E.WitnessHardnessN1 (Key)
open ManySpend.RrFix
open R0P (poseidonPermutation)

attribute [local irreducible] R0P.poseidonPermutation

def finishForestSnapshot (F : PState → PState) (s : PoolV1PairLiveSnapshotV1) :
    List DeliveryOperation × Option I3.Payment32 →
      List DeliveryOperation × Option TypedPublic
  | (trace, none) => (trace, none)
  | (trace, some payment) =>
    let p := paymentAppendQuery s payment
    let words := appendAfterstateWords (snapshotAppendInputs s) (appendWords (run F p))
    (trace ++ (qs F p).map .permutation, some (snapshotPublic s (payment, words)))

theorem finishForestSnapshot_compiler (s : PoolV1PairLiveSnapshotV1)
    (d : List DeliveryOperation × Option I3.Payment32)
    (payment : I3.Payment32) (c : I1.Compilation)
    (hd : d.2 = some payment) (hc : CompileReturnAt payment s c) (hw : WalletBuilt payment) :
    (finishForestSnapshot poseidonPermutation s d).2 = some (I3.publicOf32 payment c) := by
  obtain ⟨returns, hs⟩ := compileReturnAt_snapshot payment s c hc
  let v := Compile.semanticView (I3.publicOf32 payment c)
  have hv : typedAppendInputs v = snapshotAppendInputs s := by
    simp only [v, typedAppendInputs, snapshotAppendInputs, Compile.semantic_transition, hs]
  have hq : paymentAppendQuery s payment =
      buildAppend (snapshotAppendInputs s) (absDigest v.change) (v.recipient.map absDigest) := by
    cases payment <;> rfl
  have hr := compile_return_append payment c returns hw
  change appendWords (run poseidonPermutation
    (buildAppend (typedAppendInputs v) (absDigest v.change) (v.recipient.map absDigest))) =
      typedAppendWords v at hr
  rw [hv, ← hq] at hr
  have hf := compile_append_frontier payment c returns hw
  change appendFrontierWords (typedAppendInputs v) (typedAppendWords v).2 =
    v.transition.candidate_afterstate.next_frontier at hf
  rw [hv] at hf
  have hi := compile_append_index payment c returns
  have hin := compile_append_index_val payment c returns hw
  rw [hs] at hi hin
  have ht : v.transition = c.public_statement := Compile.semantic_transition _ _
  have hl :
      (⟨s, ⟨U64.wrapping_add s.next_pair_index 1#u64,
        v.transition.candidate_afterstate.next_root,
        v.transition.candidate_afterstate.next_frontier⟩⟩ : PoolV1PairLatePublicStatementV1) =
      c.public_statement := by
    rw [ht, ← hi, ← hs]
  have hPub : snapshotPublic s (payment, typedAfterstateWords v) = I3.publicOf32 payment c := by
    have h := congrArg (fun t : PoolV1PairLatePublicStatementV1 => (show TypedPublic from
      match payment with
      | .PrivateTransfer p => .Transfer p t
      | .Withdrawal p => .Withdrawal p t)) hl
    cases payment <;> exact h
  have hwords : appendAfterstateWords (snapshotAppendInputs s) (typedAppendWords v) =
      typedAfterstateWords v := by
    unfold appendAfterstateWords typedAfterstateWords
    rw [hf]
    change (s.next_pair_index.val + 1, _, _) =
      (v.transition.candidate_afterstate.next_pair_index.val, _, _)
    simp only [typedAppendWords, ht, hin]
  rcases d with ⟨trace, opt⟩
  dsimp only at hd
  rw [hd]
  change some (snapshotPublic s (payment, appendAfterstateWords (snapshotAppendInputs s)
    (appendWords (run poseidonPermutation (paymentAppendQuery s payment))))) = _
  rw [hr, hwords, hPub]

private def eraseForestPayment : I3.Payment32 → I3.Payment32
  | .PrivateTransfer p => .PrivateTransfer { p with nullifier := wordsOf 0 }
  | .Withdrawal p => .Withdrawal { p with nullifier := wordsOf 0 }

theorem finishForestSnapshot_erased (F : PState → PState) (s : PoolV1PairLiveSnapshotV1)
    (d : List DeliveryOperation × Option I3.Payment32) (slot : Nat) :
    finishForestSnapshot F s (d.1, d.2.map eraseForestPayment) =
      let out := finishForestSnapshot F s d
      (out.1, out.2.map (fun pub => erase pub (some slot))) := by
  rcases d with ⟨trace, result⟩
  cases result with
  | none => rfl
  | some payment => cases payment <;> rfl

private theorem forestFields_erase (F : PState → PState) (pk nf : Key) (a : FieldInputs) :
    run F (buildFields pk 0 a) = { run F (buildFields pk nf a) with nullifier := 0 } ∧
      qs F (buildFields pk 0 a) = qs F (buildFields pk nf a) := by
  cases hr : a.recipient <;>
    simp [buildFields, hr, run_bind, qs_bind, run_map, qs_map, run, qs]

private theorem finishTypedPayment_erase (template : I3.Payment32) (f : HonestFields)
    (delivery : List DeliveryOperation × Option DeliveryDigest) :
    finishTypedPayment template { f with nullifier := 0 } delivery =
      let real := finishTypedPayment template f delivery
      (real.1, real.2.map eraseForestPayment) := by
  rcases delivery with ⟨trace, digest⟩
  rcases f with ⟨nf, anchor, change, recipient⟩
  cases digest <;> cases template <;> cases recipient <;> rfl

private theorem sealFields_erase (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : AspisR1.PublicByteCodec.Bytes)
    (idx : Nat) (a : FieldInputs) (f : HonestFields) :
    sealFields okR okC finishR finishC pool domain idx a { f with nullifier := 0 } =
      sealFields okR okC finishR finishC pool domain idx a f := by
  cases f
  rfl

attribute [local irreducible] buildFields
theorem buildTypedForestDelivery_erase (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : AspisR1.PublicByteCodec.Bytes)
    (idx : Nat) (pk nf : Key) (fields : FieldInputs) (template : I3.Payment32) :
    buildTypedDelivery F H okR okC finishR finishC pool domain idx pk 0 fields template =
      let real := buildTypedDelivery F H okR okC finishR finishC pool domain idx pk nf fields template
      (real.1, real.2.map eraseForestPayment) := by
  simp only [build_typed_delivery_trace]
  obtain ⟨hr, hq⟩ := forestFields_erase F pk nf fields
  simp only [buildWithDelivery, buildWithSeal, run_bind, qs_bind]
  rw [hr, hq]
  rw [sealFields_erase]
  exact finishTypedPayment_erase _ _ _

theorem selectedForestSnapshot_exact (s : PoolV1PairLiveSnapshotV1) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : AspisR1.PublicByteCodec.Bytes)
    (pk nf : Key) (fields : FieldInputs) (template payment : I3.Payment32) (c : I1.Compilation)
    (slot : Nat) (hc : CompileReturnAt payment s c) (hw : WalletBuilt payment)
    (h : (buildTypedDelivery poseidonPermutation H okR okC finishR finishC pool domain
      s.next_pair_index.val pk nf fields template).2 = some payment) :
    let source := finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation H okR okC finishR finishC pool domain
        s.next_pair_index.val pk nf fields template)
    let masked := finishForestSnapshot poseidonPermutation s
      (buildTypedDelivery poseidonPermutation H okR okC finishR finishC pool domain
        s.next_pair_index.val pk 0 fields template)
    masked.1 = source.1 ∧ masked.2 = some (erase (I3.publicOf32 payment c) (some slot)) := by
  dsimp only
  rw [buildTypedForestDelivery_erase poseidonPermutation H okR okC finishR finishC
    pool domain s.next_pair_index.val pk nf fields template]
  rw [finishForestSnapshot_erased _ _ _ slot]
  refine ⟨rfl, ?_⟩
  change Option.map (fun pub => erase pub (some slot)) _ = _
  rw [finishForestSnapshot_compiler s _ payment c h hc hw, Option.map_some]

#print axioms finishForestSnapshot_compiler
#print axioms finishForestSnapshot_erased
#print axioms buildTypedForestDelivery_erase
#print axioms selectedForestSnapshot_exact
end AspisE2E.F2Morning
