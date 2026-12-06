import AspisWeightsInactiveGroups
import AspisWeightsLibraFactor
import AspisWeightsLiteralBridge

/-! Compose the proved optimisations into the existing selected relWMle.
This is still model algebra; no emitted helper equality is assumed. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
open scoped BigOperators
namespace AspisWeightsModel
open AspisR1 AspisR1.SelectedOpeningFunctionals AspisFuture.StageD
open AspisWeightsInactive AspisWeightsLibra
variable {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra (ZMod AspisCircleGroupOrder.P) E]

def optimizedParts (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E)
    (a0 a1 r0 r1 r2 r3 r4 r5 : E) : Fin 7 → E :=
  let r := [r0,r1,r2,r3,r4,r5]
  Function.update
    (Function.update (mleParts cs z a0 a1 r0 r1 r2 r3 r4 r5) 0
      (groupedInactiveTensor a0 a1 (fun j => eqw (RingHom.id E) r j.val))) 4
    (factoredAt r (alpha cs) a0 a1)

theorem mleParts_eq_optimizedParts (cs : List E)
    (z : Fin 2 → AspisR0.ChordGeometry.Point E) (a0 a1 r0 r1 r2 r3 r4 r5 : E) :
    mleParts cs z a0 a1 r0 r1 r2 r3 r4 r5 =
      optimizedParts cs z a0 a1 r0 r1 r2 r3 r4 r5 := by
  funext h
  by_cases h0 : h = 0
  · subst h
    simpa [optimizedParts, mleParts] using
      selected_inactive_tensor_eq_groups cs z [r0,r1,r2,r3,r4,r5] a0 a1
  · by_cases h4 : h = 4
    · subst h
      simpa [optimizedParts, mleParts] using
        libraAt_eq_factoredAt [r0,r1,r2,r3,r4,r5] (alpha cs) a0 a1
    · simp [optimizedParts, h0, h4]

def optimizedRelWMle (cs : List E) (z : Fin 2 → AspisR0.ChordGeometry.Point E)
    (kappa a0 a1 r0 r1 r2 r3 r4 r5 : E) : E :=
  ∑ h : Fin 7, kappa ^ h.val * optimizedParts cs z a0 a1 r0 r1 r2 r3 r4 r5 h

theorem relWMle_eq_optimized (cs : List E)
    (z : Fin 2 → AspisR0.ChordGeometry.Point E) (kappa a0 a1 r0 r1 r2 r3 r4 r5 : E) :
    relWMle cs z kappa a0 a1 r0 r1 r2 r3 r4 r5 =
      optimizedRelWMle cs z kappa a0 a1 r0 r1 r2 r3 r4 r5 := by
  unfold relWMle optimizedRelWMle
  rw [mleParts_eq_optimizedParts]

/-- The optimised expression computes the unchanged weight term in FinalPart. -/
theorem literal_read_relW_eq_optimized
    {K : Type} [Field K] (iota : K →+* AspisWideTower.WideExact)
    (rs : List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (d : MatchingSupport.Data AspisWideTower.WideExact)
    (hread : LiteralMatchingData.read rs = some d) (r0 r1 r2 r3 r4 r5 : K) :
    ∃ v : LiteralOpeningView.View,
      LiteralOpeningView.read rs = some v ∧
      foldAll iota [r0,r1,r2,r3,r4,r5]
        (AspisAcceptance.natVec (AspisAcceptance.relW d)) 0 =
        optimizedRelWMle (E := AspisWideTower.WideExact)
          (v.semantic.map Prod.snd) v.circlePoints d.kappa d.alpha0 d.alpha1
          (iota r0) (iota r1) (iota r2) (iota r3) (iota r4) (iota r5) := by
  obtain ⟨v,hv,h⟩ := literal_read_relW_eq_relWMle iota rs d hread r0 r1 r2 r3 r4 r5
  refine ⟨v,hv,?_⟩
  rw [literalMle, relWMle_eq_optimized] at h
  exact h

#print axioms mleParts_eq_optimizedParts
#print axioms relWMle_eq_optimized
#print axioms literal_read_relW_eq_optimized
end AspisWeightsModel
