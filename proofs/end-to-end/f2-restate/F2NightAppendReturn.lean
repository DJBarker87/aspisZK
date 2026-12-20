import F2NightAppend
import F2NightDelivery20
import G37WalletLinkNamed
import R2LCompileCanonicalComplete

/-! The counted append from the delivered commitments and the compiler's
live snapshot agrees with the literal root and carry row in its return. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_semantic_terminal (SemanticPublic)
open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisE2E.IdealKeyRecovery AspisE2E.F2CountExt
open AspisE2E.WitnessHardnessN1 (Key)
open AspisE2E.F2Fac (wordsOf)
open AspisR1.PublicByteCodec (Bytes)
open R0P AspisR1

attribute [local irreducible] R0P.poseidonPermutation

private theorem absDigest_wordsOf (k : Key) : absDigest (wordsOf k) = k := by
  funext i
  simp only [absDigest, absM31, arrayAt, wordsOf, Array.make_val, List.getElem_ofFn]
  exact ZMod.natCast_zmod_val (k i)

def typedAppendInputs (v : SemanticPublic) : AppendInputs :=
  ⟨v.transition.live_snapshot.next_pair_index.val,
    absFrontier v.transition.live_snapshot.frontier⟩

/-- Project only the root and the carry row. The full frontier has other rows. -/
def typedAppendWords (v : SemanticPublic) : Digest12 × Option Digest12 :=
  let t := v.transition.candidate_afterstate
  (t.next_root, if hc : digestCarry (typedAppendInputs v).index < 20 then
    some (arrayAt t.next_frontier ⟨_, hc⟩) else none)

def appendWords (a : AppendFields) : Digest12 × Option Digest12 :=
  (wordsOf a.root, a.carry.map wordsOf)

private theorem frontier_row_mem (f : FrontierArray) (i : Fin 20) :
    (arrayAt f i).val ∈ Compile.frontierWords f := by
  fin_cases i <;> simp [Compile.frontierWords, arrayAt, Array.getElem!_Nat_eq, getElem!_pos]

theorem compile_return_append (payment : I3.Payment32) (compiled : I1.Compilation)
    (hc : I3.CompileReturn32 payment compiled) (hw : G37.WalletBuilt payment) :
    let v := Compile.semanticView (I3.publicOf32 payment compiled)
    appendWords (run poseidonPermutation
      (buildAppend (typedAppendInputs v) (absDigest v.change) (v.recipient.map absDigest))) =
      typedAppendWords v := by
  let v := Compile.semanticView (I3.publicOf32 payment compiled)
  obtain ⟨_, hrspend⟩ : ∃ w, SpendRelation.Rspend (G37.modelPublicOf32 payment compiled) w := by
    cases payment with
    | PrivateTransfer p =>
      obtain ⟨wr, ctx, s, h⟩ := hc
      obtain ⟨_, _, _, hh⟩ := G37.compile_transfer_to_walletHonest20 p wr ctx s compiled h hw
      exact ⟨_, hh.1.1.1.1⟩
    | Withdrawal p =>
      obtain ⟨wr, ctx, s, h⟩ := hc
      obtain ⟨_, _, _, hh⟩ := G37.compile_withdrawal_to_walletHonest20 p wr ctx s compiled h hw
      exact ⟨_, hh.1.1.1.1⟩
  let p := G37.modelPublicOf32 payment compiled
  have ha : appendInputs p = typedAppendInputs v := by cases payment <;> rfl
  have hch : p.change = absDigest v.change := by cases payment <;> rfl
  have hre : p.recipient = v.recipient.map absDigest := by cases payment <;> rfl
  have hrt : p.nextRoot = absDigest v.transition.candidate_afterstate.next_root := by
    cases payment <;> rfl
  have hfr (i : Fin 20) :
      p.nextFrontier i = absDigest (arrayAt v.transition.candidate_afterstate.next_frontier i) := by
    cases payment <;> rfl
  have hr := buildAppend_binding p hrspend.1 hrspend.2.2.2.2.2
  change appendWords (run poseidonPermutation
    (buildAppend (typedAppendInputs v) (absDigest v.change) (v.recipient.map absDigest))) =
    typedAppendWords v
  rw [← ha, ← hch, ← hre, hr]
  have canon := Compile.compile_canonical_rest platformWord_holds payment compiled hc
  have hcroot : CanonicalWords11 v.transition.candidate_afterstate.next_root := by
    intro x hx
    exact (Compile.canon_word_iff x).mpr (canon.root x hx)
  have hcfront (i : Fin 20) :
      CanonicalWords11 (arrayAt v.transition.candidate_afterstate.next_frontier i) := by
    intro x hx
    exact (Compile.canon_word_iff x).mpr (canon.frontier _ (frontier_row_mem _ i) x hx)
  unfold appendWords typedAppendWords
  rw [← ha, hrt, wordsOf_absDigest _ hcroot]
  change (_, (if hc : digestCarry p.nextPairIndex < 20 then some (p.nextFrontier ⟨_, hc⟩)
    else none).map wordsOf) = _
  by_cases hcarry : digestCarry p.nextPairIndex < 20
  · simp only [appendInputs, dite_eq_left hcarry, Option.map_some, hfr, wordsOf_absDigest _ (hcfront _)]
  · simp only [appendInputs, dite_eq_right hcarry, Option.map_none]

/-- Use the same fields that were committed into the returned payment. -/
theorem payment_fields_compile_append (template payment : I3.Payment32)
    (fields : HonestFields) (digest : DeliveryDigest)
    (compiled : I1.Compilation)
    (hp : paymentWithFields template fields digest = some payment)
    (hc : I3.CompileReturn32 payment compiled) (hw : G37.WalletBuilt payment) :
    let v := Compile.semanticView (I3.publicOf32 payment compiled)
    appendWords (run poseidonPermutation
      (buildAppend (typedAppendInputs v) fields.change fields.recipient)) = typedAppendWords v := by
  dsimp only
  obtain ⟨_, _, hch, hre, _⟩ := payment_fields template payment fields digest compiled hp
  have h := compile_return_append payment compiled hc hw
  dsimp only at h
  rw [hch, hre, absDigest_wordsOf, Option.map_map] at h
  cases hr : fields.recipient <;>
    simpa only [hr, Option.map_none, Option.map_some, Function.comp_def, absDigest_wordsOf] using h

/-- Successful depth-20 delivery identifies the exact openings whose
commitments are the inputs of the counted append. -/
theorem buildTypedDelivery20_compile_append (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template payment : I3.Payment32)
    (compiled : I1.Compilation)
    (hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC
      pool domain idx pk nf a template).2 = some payment)
    (hc : I3.CompileReturn32 payment compiled) (hw : G37.WalletBuilt payment) :
    ∃ f, run poseidonPermutation (buildFields20 pk nf a) = some f ∧
      let v := Compile.semanticView (I3.publicOf32 payment compiled)
      appendWords (run poseidonPermutation
        (buildAppend (typedAppendInputs v) f.change f.recipient)) = typedAppendWords v := by
  cases hf : run poseidonPermutation (buildFields20 pk nf a) with
  | none => simp [buildTypedDelivery20, hf] at hp
  | some f =>
    rw [buildTypedDelivery20_after_fields _ H okR okC finishR finishC pool domain idx
      pk nf a template f hf] at hp
    cases hd : (finishDelivery H (run poseidonPermutation
        (sealFields20 okR okC finishR finishC pool domain idx a f))).2 with
    | none => simp [hd] at hp
    | some d =>
      rw [hd] at hp
      exact ⟨f, rfl, payment_fields_compile_append template payment f d compiled hp hc hw⟩

#print axioms compile_return_append
#print axioms payment_fields_compile_append
#print axioms buildTypedDelivery20_compile_append

end AspisE2E.F2Night
