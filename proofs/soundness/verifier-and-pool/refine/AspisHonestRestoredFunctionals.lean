import AspisHonestRestoredMatching
import AspisHonestOpeningRows

/-! Actual reached semantic challenge lists determine the same functional
rows as the zero low-wide construction, independent of word metadata. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestRestoredFunctionals
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

abbrev zeroCS : List SemanticCoefficientCodec.LowWide :=
  List.ofFn (fun _ : Fin 25 => (⟨0,rfl⟩ : SemanticCoefficientCodec.LowWide))

theorem zeroCS_values : zeroCS.map Subtype.val = List.ofFn (fun _ : Fin 25 => (0 : WideExact)) := by
  simp only [zeroCS, List.map_ofFn, Function.comp_def]

theorem semantic_values (p : SemanticPrefixCodec.Full)
    (recover : State → AspisPool.AlgorithmicCircleDecoderV7.InitialWord WideExact ×
      AspisPool.AlgorithmicCircleDecoderV7.InitialWord WideExact) :
    (SemanticPayloadView.pairs recover p (fun _ => 0)).map Prod.snd =
      List.ofFn (fun _ : Fin 25 => (0 : WideExact)) := by
  simp only [SemanticPayloadView.pairs, List.map_ofFn, Function.comp_def]

theorem view_functionals (w : CanonicalCutEnrichedTranscript.Words)
    (p : SemanticPrefixCodec.Full) :
    let sem := SemanticPayloadView.pairs
      (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2) p (fun _ => 0)
    let view := HonestReaderAssembly.view w sem (by simp only [sem,SemanticPayloadView.pairs,List.length_ofFn])
    view.functionals = HonestOpeningClaims.F (HonestOpeningRows.rows zeroCS 0 0) ∧
    view.baseFunctional = HonestOpeningClaims.F0 (HonestOpeningRows.rows zeroCS 0 0) := by
  have h := HonestOpeningRows.functionals_read zeroCS 0 0
  dsimp only
  simp only [HonestReaderAssembly.view, semantic_values]
  rw [h.1,h.2,zeroCS_values]
  exact ⟨rfl,rfl⟩

#print axioms zeroCS_values
#print axioms semantic_values
#print axioms view_functionals
end AspisRefine.HonestRestoredFunctionals
