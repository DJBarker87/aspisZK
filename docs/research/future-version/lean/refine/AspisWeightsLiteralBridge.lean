import AspisWeightsEmbeddedMle
import R1LiteralMatchingSemanticData

/-! The selected-row bridge on the data actually returned by the literal reader.
These are deterministic model theorems, not emitted-code refinements. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace AspisWeightsModel
open AspisR1 AspisR1.SelectedOpeningFunctionals AspisFuture.StageD


-- Keep concrete tower arithmetic and selected coefficient construction opaque.
attribute [local irreducible] SelectedOpeningFunctionals.functionals
  SelectedOpeningFunctionals.rawBase SelectedOpeningFunctionals.rows
  RawOpening.withRows AspisAcceptance.relW relWMle


/-- The reader's selected rows, with concrete field instances resolved once. -/
def literalRows (v : LiteralOpeningView.View) : Fin 7 → Fin 1024 → AspisWideTower.WideExact :=
  rows (E := AspisWideTower.WideExact) (v.semantic.map Prod.snd) v.circlePoints

/-- The same relWMle, specialised to the reader's own semantic context. -/
def literalMle (v : LiteralOpeningView.View)
    (kappa a0 a1 r0 r1 r2 r3 r4 r5 : AspisWideTower.WideExact) : AspisWideTower.WideExact :=
  relWMle (E := AspisWideTower.WideExact) (v.semantic.map Prod.snd) v.circlePoints
    kappa a0 a1 r0 r1 r2 r3 r4 r5

attribute [local irreducible] literalRows literalMle

/-- Successful reads already contain the selected rows; replacement is identity. -/
theorem literal_read_withRows_eq_self
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : MatchingSupport.Data AspisWideTower.WideExact)
    (hread : LiteralMatchingData.read rs = some d) :
    ∃ v : LiteralOpeningView.View,
      LiteralOpeningView.read rs = some v ∧
      RawOpening.withRows (K := AspisWideTower.WideExact) (E := AspisWideTower.WideExact) (RingHom.id AspisWideTower.WideExact)
        (literalRows v) d = d := by
  obtain ⟨v, hv, _, hF, hF0⟩ :=
    LiteralMatchingSemanticData.read_matches_view rs d hread
  obtain ⟨hf, hb⟩ := LiteralOpeningFunctionalFacts.read_functionals rs v hv
  refine ⟨v, hv, ?_⟩
  unfold literalRows
  exact LiteralOpeningDataRows.withRows_eq_self d _ _ (hF.trans hf) (hF0.trans hb)

/-- The acceptance algebra's unchanged relW d has the selected six-round MLE. -/
theorem literal_read_relW_eq_relWMle
    {K : Type} [Field K] (iota : K →+* AspisWideTower.WideExact)
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : MatchingSupport.Data AspisWideTower.WideExact)
    (hread : LiteralMatchingData.read rs = some d)
    (r0 r1 r2 r3 r4 r5 : K) :
    ∃ v : LiteralOpeningView.View,
      LiteralOpeningView.read rs = some v ∧
      foldAll iota [r0, r1, r2, r3, r4, r5]
        (AspisAcceptance.natVec (AspisAcceptance.relW d)) 0 =
        literalMle v d.kappa d.alpha0 d.alpha1
          (iota r0) (iota r1) (iota r2) (iota r3) (iota r4) (iota r5) := by
  obtain ⟨v, hv, hd⟩ := literal_read_withRows_eq_self rs d hread
  refine ⟨v, hv, ?_⟩
  unfold literalMle
  have h := relW_selected_embed_eq_relWMle (E := AspisWideTower.WideExact) iota d
    (v.semantic.map Prod.snd) v.circlePoints r0 r1 r2 r3 r4 r5
  unfold literalRows at hd
  rw [hd] at h
  exact h

#print axioms literal_read_withRows_eq_self
#print axioms literal_read_relW_eq_relWMle
end AspisWeightsModel
