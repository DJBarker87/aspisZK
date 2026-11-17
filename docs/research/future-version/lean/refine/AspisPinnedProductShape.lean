import AspisPinnedProductCells
/-! Structural identities only: evaluate no concrete tower arithmetic. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open AspisFuture.StageD AspisWeightsModel AspisWeightsFactors
open scoped BigOperators

def ProductRoundList : List WideExact :=
  [LiteralOpeningView.eK Final00Point,LiteralOpeningView.eK Final01Point,
   LiteralOpeningView.eK Final02Point,LiteralOpeningView.eK Final03Point,
   LiteralOpeningView.eK Final04Point,LiteralOpeningView.eK Final05Point]

theorem product_round_list : (FinalRounds.map Prod.fst).map LiteralOpeningView.eK =
    ProductRoundList := by rfl

-- The seven model parts use exactly ten semantic coordinates.
theorem product_parts_context (cs ds : List WideExact)
    (z : Fin 2 → AspisR0.ChordGeometry.Point WideExact)
    (h : ∀ j : Fin 10, cs.getD (15+j.val) 0 = ds.getD (15+j.val) 0)
    (k a0 a1 r0 r1 r2 r3 r4 r5 : WideExact) :
    optimizedRelWMle cs z k a0 a1 r0 r1 r2 r3 r4 r5 =
      optimizedRelWMle ds z k a0 a1 r0 r1 r2 r3 r4 r5 := by
  have ha : SelectedOpeningFunctionals.alpha cs = SelectedOpeningFunctionals.alpha ds := by
    funext j; exact h j
  unfold optimizedRelWMle optimizedParts mleParts
  simp only [ha]

#print axioms product_round_list
#print axioms product_parts_context
end AspisRefine.PinnedArithmetic
