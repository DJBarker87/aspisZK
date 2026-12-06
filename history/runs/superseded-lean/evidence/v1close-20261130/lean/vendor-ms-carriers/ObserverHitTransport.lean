import ObserverRestriction
noncomputable section
open Classical
namespace PTOP.PrivacyGame.Chain.Carrier
variable {A U B Z V R C : Type} [Fintype A] [Fintype U] [Fintype B] [Nonempty B]
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

theorem complete_push (e : A → U) (he : Function.Injective e) (c : Cache A B) (h : U → B) :
    complete (pushCache e c) h = extend e h (complete c (h ∘ e)) := by
  funext x
  by_cases hx : ∃ a, e a = x
  · obtain ⟨a,rfl⟩ := hx
    rw [extend_in e he]
    simp only [complete,push_apply e he,Function.comp_apply]
  · rw [extend_out e h _ x hx]
    simp only [complete,push_outside e c x hx,Option.getD_none]

def fixedObserver (e : A → U) (f : Z → V) (anchor : A) (h : U → B)
    (fallback : Z → U → B) {Q1 Q2 : Nat} (d : TwoPhase U B V R Q1 Q2) :
    TwoPhase A B Z R Q1 Q2 :=
  ⟨constantTree (real d.before h) Q1,
    fun o r => restrictObserver e anchor (fallback o) (d.after (f o) r)⟩

theorem hit_lift (e : A → U) (he : Function.Injective e) (f : Z → V)
    (S : Finset A) (anchor : A) (ha : anchor ∈ S)
    {n Q1 Q2 : Nat} (p : C → Tree A B Z n)
    (detA : Z → A → Option B) (detU : V → U → Option B)
    (inside : ∀ o a, detU (f o) (e a) = detA o a)
    (d : TwoPhase U B V R Q1 Q2) (h : U → B) (c : C) (u : Fin n → B) :
    Hit (S.image e) (fun c => lift e f (p c)) detU d (h,c,u) ↔
      Hit S p detA (fixedObserver e f anchor h (fun _ => h) d) (h ∘ e,c,u) := by
  simp only [Hit,freshRun,fresh_lift_table e he, pushResult]
  change touchedTree (Hidden (S.image e) detU _ (pushCache e _))
    (d.after _ (real d.before h)) (complete (pushCache e _) h) ↔ _
  rw [complete_push e he]
  symm
  simp only [fixedObserver,real_constantTree]
  apply touched_restrict e anchor h _ _
  · intro bad
    exact bad.1 ha
  · intro a
    simp only [Hidden,image_mem e he,push_apply e he,inside]
  · intro x hx bad
    exact bad.2.1 (push_outside e _ x hx)

#print axioms complete_push
#print axioms hit_lift
end PTOP.PrivacyGame.Chain.Carrier
