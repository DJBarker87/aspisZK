import AspisPrivacyCertificate62t1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- Every deterministic real execution has a fresh-tape witness. The ADDED
named premise `cache_added` states consistency of the starting cache. -/
theorem fresh_real_witness62 {A O : Type} [Fintype A] (S : Finset A) :
    ∀ {n : Nat} (t : Tree A State O n) (h : A → State) (c : Cache A State),
      (∀ a b, c a = some b → b = h a) →
      ∃ u : Fin n → State, (fresh S t c u (fun a => h a.val)).output = real t h := by
  intro n t
  induction t with
  | done o => intro h c cache_added; exact ⟨Fin.elim0,rfl⟩
  | skip t ih =>
    intro h c cache_added
    obtain ⟨u,hu⟩ := ih h c cache_added
    exact ⟨Fin.cons zero u,hu⟩
  | ask m a k ih =>
    intro h c cache_added
    have updated : ∀ x b, Function.update c a (some (h a)) x = some b → b = h x := by
      intro x b hb
      by_cases eq : x = a
      · subst x; simpa only [Function.update_self,Option.some.injEq] using hb.symm
      · rw [Function.update_of_ne eq] at hb
        exact cache_added x b hb
    obtain ⟨u,hu⟩ := ih (h a) h (Function.update c a (some (h a))) updated
    refine ⟨Fin.cons (h a) u,?_⟩
    have answer : (if ha : a ∈ S then h a else if m = .renew then h a else (c a).getD (h a)) = h a := by
      by_cases hs : a ∈ S
      · simp only [hs,dite_true]
      · simp only [hs,dite_false]
        by_cases hm : m = .renew
        · simp only [hm,ite_true]
        · simp only [hm,ite_false]
          cases hc : c a with
          | none => rfl
          | some b => exact cache_added a b hc
    simpa only [fresh,Fin.cons_zero,Fin.tail_cons,answer,real] using hu

/-- The finite encoding retains every real call output, with no collision
exclusion and no finiteness premise on raw replay lists. -/
theorem real_supported62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (c : PC50) (h : ↥(AD57 s0 store) → State) :
    real (gameTree62 s0 store publish0 c) h ∈ observationSupport62 s0 store publish0 := by
  obtain ⟨u,hu⟩ := fresh_real_witness62 (S57 s0 store) (gameTree62 s0 store publish0 c) h
    (fun _ => none) (by intro a b hb; cases hb)
  rw [← hu]
  exact fresh_supported62 s0 store publish0 c (fun _ => none) u (fun a => h a.val)

theorem real_finite_val62 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (c : PC50) (h : ↥(AD57 s0 store) → State) :
    (real (gameFinite62 s0 store publish0 c) h).val = real (gameTree62 s0 store publish0 c) h := by
  rw [gameFinite62,real_map62]
  exact encodeObs_val62 s0 store publish0 _ (real_supported62 s0 store publish0 c h)

#print axioms fresh_real_witness62
#print axioms real_supported62
#print axioms real_finite_val62
end PTOP.AspisPrivacyCertificate62
