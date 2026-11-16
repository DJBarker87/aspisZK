import AspisWeightsRelWMle

/-! Ring-embedding interface for the selected model relWMle bridge. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace AspisWeightsModel
open AspisFuture.StageD AspisR1.SelectedOpeningFunctionals AspisCircleGroupOrder
variable {K E : Type} [Field K] [Field E]

theorem foldAll_embed (iota : K →+* E) (r : List K) (v : Nat → E) (j : Nat) :
    foldAll iota r v j = foldAll (RingHom.id E) (r.map iota) v j := by
  induction r generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [foldAll, List.map_cons, RingHom.id_apply]
    exact ih _

variable [Fintype E] [DecidableEq E] [Algebra (ZMod P) E]

/-- The same selected relW identity for challenges in the embedded small field. -/
theorem relW_selected_embed_eq_relWMle (iota : K →+* E)
    (d : AspisR1.MatchingSupport.Data E) (cs : List E)
    (z : Fin 2 → AspisR0.ChordGeometry.Point E) (r0 r1 r2 r3 r4 r5 : K) :
    foldAll iota [r0, r1, r2, r3, r4, r5]
      (AspisAcceptance.natVec (AspisAcceptance.relW
        (AspisR1.RawOpening.withRows (RingHom.id E) (rows cs z) d))) 0 =
      relWMle cs z d.kappa d.alpha0 d.alpha1
        (iota r0) (iota r1) (iota r2) (iota r3) (iota r4) (iota r5) := by
  rw [foldAll_embed]
  exact relW_selected_eq_relWMle d cs z _ _ _ _ _ _

#print axioms foldAll_embed
#print axioms relW_selected_embed_eq_relWMle
end AspisWeightsModel
