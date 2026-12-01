import ObserverHitTransport
noncomputable section
open Classical
namespace PTOP.PrivacyGame.Chain.Carrier
variable {A U B Z V R : Type} [Fintype A] [Fintype U] [Fintype B] [Nonempty B]
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

theorem programmed_extend (e : A → U) (he : Function.Injective e) (f : Z → V)
    (detA : Z → A → Option B) (detU : V → U → Option B)
    (inside : ∀ o a, detU (f o) (e a) = detA o a) (h : U → B) (o : Z) :
    extend e (programmed detU (f o) h) (programmed detA o (h ∘ e)) =
      programmed detU (f o) h := by
  funext x
  by_cases hx : ∃ a, e a = x
  · obtain ⟨a,rfl⟩ := hx
    rw [extend_in e he]
    simp only [programmed,inside,Function.comp_apply]
  · exact extend_out e _ _ x hx

theorem g4_lift (e : A → U) (he : Function.Injective e) (f : Z → V) (anchor : A)
    (detA : Z → A → Option B) (detU : V → U → Option B)
    (inside : ∀ o a, detU (f o) (e a) = detA o a) {Q1 Q2 : Nat}
    (d : TwoPhase U B V R Q1 Q2) (h : U → B) (o : Z) :
    G4 detA (fixedObserver e f anchor h (fun o => programmed detU (f o) h) d) (h ∘ e,o) =
      G4 detU d (h,f o) := by
  simp only [G4,fixedObserver,real_constantTree,real_restrict,programmed_extend e he f detA detU inside]

theorem sameLaw_map {X Y W T : Type} [Fintype X] [Fintype Y] [Fintype W]
    {w : X → ℚ} {v : Y → ℚ} {f : X → W} {g : Y → W}
    (law : SameLaw w f v g) (k : W → T) :
    SameLaw w (fun x => k (f x)) v (fun y => k (g y)) := by
  intro t
  exact law_event law (fun z => k z = t)

#print axioms programmed_extend
#print axioms g4_lift
#print axioms sameLaw_map
end PTOP.PrivacyGame.Chain.Carrier
