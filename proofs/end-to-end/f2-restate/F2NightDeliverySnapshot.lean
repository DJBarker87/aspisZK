import F2NightAppendIndex

/-! Compute the delivery and its appended afterstate from the input snapshot.
The emitted compiler equation is used only to verify the result. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L
open aspis_statement.pool_v1
open pair_forest_trace pair_tree_profile
open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisE2E.IdealKeyRecovery AspisE2E.F2CountExt
open AspisE2E.WitnessHardnessN1 (Key)
open AspisR1.PublicByteCodec (Bytes)
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (digestCarry poseidonPermutation)

attribute [local irreducible] R0P.poseidonPermutation

def CompileReturnAt (payment : I3.Payment32) (s : PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation) : Prop :=
  match payment with
  | .PrivateTransfer p => ∃ w ctx,
      compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok compiled)
  | .Withdrawal p => ∃ w ctx,
      compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok compiled)

theorem compileReturnAt_snapshot (payment : I3.Payment32) (s : PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation) (hc : CompileReturnAt payment s compiled) :
    I3.CompileReturn32 payment compiled ∧ compiled.public_statement.live_snapshot = s := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, h⟩ := hc
    obtain ⟨_, hf, _⟩ := I2.transfer_entry28 p w ctx s compiled h
    obtain ⟨_, _, _, _, _, _, _, hs⟩ := I2.compile_late30 _ _ _ _ _ _ _ compiled hf
    exact ⟨⟨w, ctx, s, h⟩, hs⟩
  | Withdrawal p =>
    obtain ⟨w, ctx, h⟩ := hc
    obtain ⟨_, hf, _⟩ := I2.withdrawal_entry28 p w ctx s compiled h
    obtain ⟨_, _, _, _, _, _, _, hs⟩ := I2.compile_late30 _ _ _ _ _ _ _ compiled hf
    exact ⟨⟨w, ctx, s, h⟩, hs⟩

def snapshotAppendInputs (s : PoolV1PairLiveSnapshotV1) : AppendInputs :=
  ⟨s.next_pair_index.val, absFrontier s.frontier⟩

def paymentAppendQuery (s : PoolV1PairLiveSnapshotV1) (payment : I3.Payment32) :
    PermQ M31Exact AppendFields :=
  match payment with
  | .PrivateTransfer p => buildAppend (snapshotAppendInputs s)
      (absDigest p.change_commitment) (some (absDigest p.recipient_commitment))
  | .Withdrawal p => buildAppend (snapshotAppendInputs s) (absDigest p.change_commitment) none

abbrev AfterstateWords := Nat × Digest12 × FrontierArray

/-- Keep the entire delivery trace. Run the append only after a typed
payment returns, using its literal commitment words. -/
def buildDeliveryAppend20 (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes)
    (s : PoolV1PairLiveSnapshotV1) (pk nf : Key) (a : FieldInputs20) (template : I3.Payment32) :
    List DeliveryOperation × Option (I3.Payment32 × AfterstateWords) :=
  let d := buildTypedDelivery20 F H okR okC finishR finishC pool domain s.next_pair_index.val
    pk nf a template
  match d.2 with
  | none => (d.1, none)
  | some payment =>
    let p := paymentAppendQuery s payment
    let words := appendAfterstateWords (snapshotAppendInputs s) (appendWords (run F p))
    (d.1 ++ (qs F p).map .permutation, some (payment, words))

theorem paymentAppendQuery_count (F : PState → PState) (s : PoolV1PairLiveSnapshotV1)
    (payment : I3.Payment32) :
    (qs F (paymentAppendQuery s payment)).length =
      21 + (if digestCarry s.next_pair_index.val < 20 then digestCarry s.next_pair_index.val else 0) := by
  cases payment <;> rw [paymentAppendQuery, buildAppend_count] <;> rfl

theorem buildDeliveryAppend20_trace (F : PState → PState) (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes)
    (s : PoolV1PairLiveSnapshotV1) (pk nf : Key) (a : FieldInputs20) (template : I3.Payment32) :
    let d := buildTypedDelivery20 F H okR okC finishR finishC pool domain s.next_pair_index.val
      pk nf a template
    let r := buildDeliveryAppend20 F H okR okC finishR finishC pool domain s pk nf a template
    r.1 = d.1 ++ (d.2.toList.flatMap fun p => (qs F (paymentAppendQuery s p)).map .permutation) ∧
      r.1.length ≤ d.1.length + 40 := by
  dsimp only [buildDeliveryAppend20]
  cases h : (buildTypedDelivery20 F H okR okC finishR finishC pool domain s.next_pair_index.val
      pk nf a template).2 with
  | none => simp
  | some payment =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_map, true_and]
    rw [paymentAppendQuery_count]
    split <;> omega

/-- In either emitted compiler entry, the independently computed afterstate
agrees on the pair index, root and every frontier row. -/
theorem buildDeliveryAppend20_compiler (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes)
    (s : PoolV1PairLiveSnapshotV1) (pk nf : Key) (a : FieldInputs20)
    (template payment : I3.Payment32) (compiled : I1.Compilation)
    (hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC
      pool domain s.next_pair_index.val pk nf a template).2 = some payment)
    (hc : CompileReturnAt payment s compiled) :
    (buildDeliveryAppend20 poseidonPermutation H okR okC finishR finishC pool domain
      s pk nf a template).2 =
      some (payment, typedAfterstateWords (Compile.semanticView (I3.publicOf32 payment compiled))) := by
  obtain ⟨hc', hs⟩ := compileReturnAt_snapshot payment s compiled hc
  let v := Compile.semanticView (I3.publicOf32 payment compiled)
  have hv : typedAppendInputs v = snapshotAppendInputs s := by
    simp only [v, typedAppendInputs, snapshotAppendInputs, Compile.semantic_transition, hs]
  have hq : paymentAppendQuery s payment =
      buildAppend (snapshotAppendInputs s) (absDigest v.change) (v.recipient.map absDigest) := by
    cases payment <;> rfl
  have hw := buildTypedDelivery20_walletBuilt _ H okR okC finishR finishC pool domain
    s.next_pair_index.val pk nf a template payment hp
  have hwords := compile_return_append payment compiled hc' hw
  change appendWords (run poseidonPermutation
    (buildAppend (typedAppendInputs v) (absDigest v.change) (v.recipient.map absDigest))) =
    typedAppendWords v at hwords
  rw [hv, ← hq] at hwords
  have hf := compile_append_frontier payment compiled hc' hw
  change appendFrontierWords (typedAppendInputs v) (typedAppendWords v).2 =
    v.transition.candidate_afterstate.next_frontier at hf
  rw [hv] at hf
  have hi := compile_append_index_val payment compiled hc' hw
  rw [hs] at hi
  dsimp only [buildDeliveryAppend20]
  rw [hp]
  change some (payment, appendAfterstateWords (snapshotAppendInputs s)
    (appendWords (run poseidonPermutation (paymentAppendQuery s payment)))) =
      some (payment, typedAfterstateWords v)
  rw [hwords]
  unfold appendAfterstateWords typedAfterstateWords
  rw [hf]
  change some (payment, (s.next_pair_index.val + 1, _)) =
    some (payment, (v.transition.candidate_afterstate.next_pair_index.val, _))
  simp only [typedAppendWords, show v.transition = compiled.public_statement from
    Compile.semantic_transition _ _, hi]

#print axioms compileReturnAt_snapshot
#print axioms paymentAppendQuery_count
#print axioms buildDeliveryAppend20_trace
#print axioms buildDeliveryAppend20_compiler

end AspisE2E.F2Night
