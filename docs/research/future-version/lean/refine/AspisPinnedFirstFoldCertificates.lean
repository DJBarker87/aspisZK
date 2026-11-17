import AspisPinnedSecondFoldReconstruction
import AspisPinnedClaimedValueCertificates
import AspisPinnedTerminalReaderJoin

/-! Symbolic first-fold and selected-word interfaces. Concrete consumers
supply bounded field cells and strict leaf codec certificates. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV5FriConcreteEncoderCommutation AspisV5ComponentCConcreteFoldLinearity
open scoped BigOperators

theorem first_channels (W : Fin 1048576 → WideExact) (i : Fin 262144)
    (c : Fin 4 → WideExact)
    (hv : FirstFold.fibre W i = FirstFold.fibreEvaluate i c) :
    (fun s => FirstFold.channels W s i) = c := by
  change FirstFold.fibreTransform i (FirstFold.fibre W i) = c
  rw [hv]
  exact (FirstFold.fibre_inverse i).1 c

theorem coefficient_horner {K : Type} [Field K] (alpha : K) (c : Fin 4 → K) :
    coefficientFoldValue alpha c = horner alpha (List.ofFn c) := by
  rw [horner_ofFn]
  simp only [coefficientFoldValue,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ]
  ring

theorem first_curve_horner (W : Fin 1048576 → WideExact) (i : Fin 262144)
    (c : Fin 4 → WideExact) (alpha : WideExact)
    (hc : (fun s => FirstFold.channels W s i) = c) :
    FirstFold.foldWord alpha W i = horner alpha (List.ofFn c) := by
  change coefficientFoldValue alpha (fun s => FirstFold.channels W s i) = _
  rw [hc]
  exact coefficient_horner _ _

theorem first_batched_horner (W : Fin 29 → Fin 1048576 → WideExact)
    (gamma : WideExact) (i : Fin 1048576) :
    TwoFoldExtraction.batchedWord W gamma i = horner gamma (List.ofFn (fun l => W l i)) := by
  change (∑ l : Fin 29, W l i * gamma^l.val) = _
  exact (horner_ofFn 29 _ gamma).symm

theorem packed_first_selected (p : Parsed) (q : Fin 22 → Fin 262144)
    (kind i pos : Nat) (hk : kind < 2) (hp : selectedPosition q kind i = some pos) :
    packed p q kind i = some (slice p.wire (10055+pos*832+if kind=0 then 0 else 480)
      (if kind=0 then 480 else 128)) := by
  rw [packed,hp]
  by_cases h : kind = 0
  · subst kind
    change some ((slice p.wire (10055+pos*832) 832).take 480) = _
    change some (slice (slice p.wire (10055+pos*832) 832) 0 480) = _
    rw [AspisRefine.PinnedCertificates.slice_slice p.wire (10055+pos*832) 832 0 480 (by omega)]
    rfl
  · have h1 : kind = 1 := by omega
    subst kind
    change some (slice (slice p.wire (10055+pos*832) 832) 480 128) = _
    rw [AspisRefine.PinnedCertificates.slice_slice p.wire (10055+pos*832) 832 480 128 (by omega)]
    rfl

theorem first_typed_fibre (p : Parsed) (q : Fin 22 → Fin 262144)
    (i : Fin 262144) (b0 b1 : Bytes) (c0 : MixedLeafEncoding.C1) (c1 : MixedLeafEncoding.C2)
    (hp0 : packed p q 0 i.val = some b0) (hp1 : packed p q 1 i.val = some b1)
    (hd0 : MixedLeafDecoder.decodeC1 b0 = some c0) (hd1 : MixedLeafDecoder.decodeC2 b1 = some c1) :
    ∀ t : Fin 4,
      (fun l => LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
        (words p q).c1 (words p q).c2 l (AspisR1.childIndex i t)) =
      (fun l => if h : l.val < 26 then ExactBaseProjection.embed ((c0 t).1 ⟨l.val,h⟩)
        else LiteralOpeningView.eK (if l.val=26 then c1 t 0 else if l.val=27 then c1 t 1 else (c0 t).2)) := by
  intro t
  have hleaf : TypedRecoveredWords.queryLeaf (AspisR1.childIndex i t) = i := by
    apply Fin.ext
    simp only [TypedRecoveredWords.queryLeaf,AspisR1.childIndex]
    omega
  have hslot : TypedRecoveredWords.querySlot (AspisR1.childIndex i t) = t := by
    apply Fin.ext
    simp only [TypedRecoveredWords.querySlot,AspisR1.childIndex]
    omega
  funext l
  change TypedRecoveredWords.word _ _ _ _ l _ = _
  simp only [TypedRecoveredWords.word,TypedRecoveredWords.c1Value,TypedRecoveredWords.c2Value,
    TypedRecoveredWords.decodeC1At,TypedRecoveredWords.decodeC2At,hleaf,hslot,hp0,hp1,
    Option.bind_some,hd0,hd1,Option.getD_some]
  rfl

theorem opening_read_word (rs : LiteralAcceptanceTerminal.TranscriptRounds)
    (v : LiteralOpeningView.View) (w : CanonicalCutEnrichedTranscript.Words)
    (hv : LiteralOpeningView.read rs = some v)
    (h1 : LiteralTranscript.c1At rs = some w.c1)
    (h2 : LiteralTranscript.c2At rs = some w.c2) :
    v.word = LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK w.c1 w.c2 := by
  unfold LiteralOpeningView.read at hv
  split at hv
  · simp only [h1,h2,Option.bind_some] at hv
    split at hv
    · contradiction
    · cases h25 : LiteralChallengeRead.ordinaryAt rs 25 with
      | none => simp only [h25,Option.bind_none] at hv; contradiction
      | some z25 =>
        cases h26 : LiteralChallengeRead.ordinaryAt rs 26 with
        | none => simp only [h25,h26,Option.bind_some,Option.bind_none] at hv; contradiction
        | some z26 =>
          simp only [h25,h26,Option.bind_some,Option.pure_def,Option.some.injEq] at hv
          dsimp only [Bind.bind,Option.bind,Pure.pure] at hv
          have he := Option.some.inj hv
          cases he
          rfl
          done
  · contradiction

#print axioms coefficient_horner
#print axioms first_channels
#print axioms first_curve_horner
#print axioms first_batched_horner
#print axioms packed_first_selected
#print axioms first_typed_fibre
#print axioms opening_read_word
end AspisRefine.PinnedArithmetic
