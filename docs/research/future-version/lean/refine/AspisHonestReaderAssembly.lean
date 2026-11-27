import AspisHonestRestoredOpening

/-! Symbolic reader assembly. Local codec observations are parameters here;
the concrete consumer independently proves each one from constructed bytes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestReaderAssembly
open AspisR1
open AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

def view (w : CanonicalCutEnrichedTranscript.Words)
    (semantic : List (R0P.Mask.SemMsgZ AspisWideTower.WideExact × AspisWideTower.WideExact))
    (hlen : semantic.length = 25) : LiteralOpeningView.View where
  c1 := w.c1
  c2 := w.c2
  word := LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
    w.c1
    w.c2
  semantic := semantic
  semantic_length := hlen
  challenge25 := 0
  challenge26 := 0
  circlePoints := fun i => if i.val = 0 then
    R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf 0)
    else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf 0)
  functionals := SelectedOpeningFunctionals.functionals (E := AspisWideTower.WideExact)
    ((semantic).map Prod.snd)
    (fun i => if i.val = 0 then R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf 0)
      else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf 0))
  baseFunctional := SelectedOpeningFunctionals.rawBase (E := AspisWideTower.WideExact)
    ((semantic).map Prod.snd)
    (fun i => if i.val = 0 then R0P.SemSource.circleSampleParameter0 (SelectedChallengeMap.rhoOf 0)
      else R0P.SemSource.circleSampleParameter1 (SelectedChallengeMap.rhoOf 0))


theorem opening (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (w : CanonicalCutEnrichedTranscript.Words)
    (sem : List (R0P.Mask.SemMsgZ AspisWideTower.WideExact × AspisWideTower.WideExact))
    (hlen : sem.length = 25) (hprefix : (rs.take 25).length = 25)
    (hc1 : LiteralTranscript.c1At rs = some w.c1)
    (hc2 : LiteralTranscript.c2At rs = some w.c2)
    (hsem : LiteralSemanticPrefix.read LiteralOpeningView.eK 0 (rs.take 25) = some sem)
    (h25 : LiteralChallengeRead.ordinaryAt rs 25 = some 0)
    (h26 : LiteralChallengeRead.ordinaryAt rs 26 = some 0) :
    LiteralOpeningView.read rs = some (view w sem hlen) := by
  rw [LiteralOpeningView.read, dite_eq_left hprefix, hc1, hc2]
  dsimp only
  split
  · rename_i hn
    rw [hn] at hsem
    contradiction
  · rename_i actual ha
    have same : actual = sem := Option.some.inj (ha.symm.trans hsem)
    subst actual
    rw [h25,h26]
    rfl

theorem matching (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (v : LiteralOpeningView.View) (o : SelectedOpeningData.Payloads)
    (V : LiteralTranscript.VWord) (gamma kappa alpha0 alpha1 : AspisWideTower.WideExact)
    (hopen : LiteralOpeningView.read rs = some v)
    (hstaged : LiteralOpeningStages.readSecond rs =
      some ⟨⟨⟨⟨o.row25,o.row26,o.row27⟩,o.row28⟩,o.row29⟩,o.row30⟩)
    (h31 : LiteralOpeningStages.readAt rs 31 (OpeningRecordCodec.decode .final) = some o.row31)
    (hv : LiteralTranscript.vAt rs = some V)
    (hg : LiteralChallengeRead.ordinaryAt rs 27 = some gamma)
    (hk : LiteralChallengeRead.ordinaryAt rs 28 = some kappa)
    (h0 : LiteralChallengeRead.ordinaryAt rs 29 = some alpha0)
    (h1 : LiteralChallengeRead.ordinaryAt rs 30 = some alpha1) :
    LiteralMatchingData.read rs = some
      (SelectedOpeningData.data o v.word V v.functionals v.baseFunctional gamma kappa alpha0 alpha1) := by
  simp only [LiteralMatchingData.read, hopen, hstaged, h31, hv, hg, hk, h0, h1, Option.bind_some]
  rfl

#print axioms opening
#print axioms matching
end AspisRefine.HonestReaderAssembly
