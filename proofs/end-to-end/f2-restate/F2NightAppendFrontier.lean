import F2NightDeliveryAppend

/-! Complete the counted append's root and carry with the compiler's
non-carry frontier rule. This projection issues no permutation queries. -/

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

/-- Render the frontier using the carry result, frozen empties, and live rows.
An absent carry has no effect for an append at the final index. -/
def appendFrontierWords (a : AppendInputs) (carry : Option Digest12) : FrontierArray :=
  TerminalW7.arrOf fun level : Fin 20 =>
    if level.val = digestCarry a.index then
      carry.getD (wordsOf (AppendNode.frozenEmpty level.castSucc))
    else if level.val < digestCarry a.index ∨ ((a.index >>> level.val) &&& 1) = 0 then
      wordsOf (AppendNode.frozenEmpty level.castSucc)
    else wordsOf (a.frontier level)

private theorem compile_nonCarry (payment : I3.Payment32) (compiled : I1.Compilation)
    (hc : I3.CompileReturn32 payment compiled) (hw : G37.WalletBuilt payment) :
    WalletW11.NonCarry (G37.modelPublicOf32 payment compiled) := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨wr, ctx, s, h⟩ := hc
    obtain ⟨_, _, _, hh⟩ := G37.compile_transfer_to_walletHonest20 p wr ctx s compiled h hw
    exact hh.1.2
  | Withdrawal p =>
    obtain ⟨wr, ctx, s, h⟩ := hc
    obtain ⟨_, _, _, hh⟩ := G37.compile_withdrawal_to_walletHonest20 p wr ctx s compiled h hw
    exact hh.1.2

private theorem frontier_row_mem (f : FrontierArray) (i : Fin 20) :
    (arrayAt f i).val ∈ Compile.frontierWords f := by
  fin_cases i <;> simp [Compile.frontierWords, arrayAt, Array.getElem!_Nat_eq, getElem!_pos]

theorem compile_append_frontier (payment : I3.Payment32) (compiled : I1.Compilation)
    (hc : I3.CompileReturn32 payment compiled) (hw : G37.WalletBuilt payment) :
    let v := Compile.semanticView (I3.publicOf32 payment compiled)
    appendFrontierWords (typedAppendInputs v) (typedAppendWords v).2 =
      v.transition.candidate_afterstate.next_frontier := by
  let v := Compile.semanticView (I3.publicOf32 payment compiled)
  let p := G37.modelPublicOf32 payment compiled
  let f := v.transition.candidate_afterstate.next_frontier
  have hp : appendInputs p = typedAppendInputs v := by cases payment <;> rfl
  have hfr (i : Fin 20) : p.nextFrontier i = absDigest (arrayAt f i) := by
    cases payment <;> rfl
  have canon := Compile.compile_canonical_rest platformWord_holds payment compiled hc
  have hcfront (i : Fin 20) : CanonicalWords11 (arrayAt f i) := by
    intro x hx
    exact (Compile.canon_word_iff x).mpr (canon.frontier _ (frontier_row_mem _ i) x hx)
  have hnc := compile_nonCarry payment compiled hc hw
  change appendFrontierWords (typedAppendInputs v) (typedAppendWords v).2 = f
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi20 : i < 20 := by simpa using hj
  let level : Fin 20 := ⟨i, hi20⟩
  change arrayAt (appendFrontierWords (typedAppendInputs v) (typedAppendWords v).2) level =
    arrayAt f level
  rw [appendFrontierWords, TerminalW7.arrayAt_arrOf, ← hp]
  by_cases hl : level.val = digestCarry p.nextPairIndex
  · have hcar : digestCarry p.nextPairIndex < 20 := hl ▸ level.isLt
    have he : (⟨digestCarry p.nextPairIndex, hcar⟩ : Fin 20) = level := Fin.ext hl.symm
    have hget : (typedAppendWords v).2 = some (arrayAt f level) := by
      unfold typedAppendWords
      rw [← hp]
      simp only [appendInputs, dite_eq_left hcar, he]
      rfl
    rw [hget]
    simp only [appendInputs, ite_eq_left hl, Option.getD_some]
  · have h := hnc level hl
    change p.nextFrontier level = (if level.val < digestCarry p.nextPairIndex ∨
      digestBitZero p level then AppendNode.frozenEmpty level.castSucc else p.snapshotFrontier level) at h
    rw [hfr] at h
    rw [← wordsOf_absDigest _ (hcfront level), h]
    simp only [appendInputs, ite_eq_right hl, digestBitZero]
    split <;> simp_all only [ite_eq_left]

theorem buildTypedDelivery20_append_frontier (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template payment : I3.Payment32)
    (compiled : I1.Compilation)
    (hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC
      pool domain idx pk nf a template).2 = some payment)
    (hc : I3.CompileReturn32 payment compiled) :
    ∃ f, run poseidonPermutation (buildFields20 pk nf a) = some f ∧
      let v := Compile.semanticView (I3.publicOf32 payment compiled)
      let result := appendWords (run poseidonPermutation
        (buildAppend (typedAppendInputs v) f.change f.recipient))
      (result.1, appendFrontierWords (typedAppendInputs v) result.2) =
        (v.transition.candidate_afterstate.next_root, v.transition.candidate_afterstate.next_frontier) := by
  obtain ⟨f, hf, he⟩ := buildTypedDelivery20_append_words H okR okC finishR finishC
    pool domain idx pk nf a template payment compiled hp hc
  refine ⟨f, hf, ?_⟩
  dsimp only at he ⊢
  rw [he, compile_append_frontier payment compiled hc
    (buildTypedDelivery20_walletBuilt _ H okR okC finishR finishC pool domain idx pk nf a template payment hp)]
  rfl

#print axioms compile_append_frontier
#print axioms buildTypedDelivery20_append_frontier

end AspisE2E.F2Night
