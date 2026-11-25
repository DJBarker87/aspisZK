import ExternalAdd
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open Aeneas.Data.Coinductive Lean.Order
unseal Result

/-- A property of a returned value; failure and divergence add no premises. -/
def Returns {α : Type} (P : α → Prop) (r : Result α) : Prop := ∀ x, r = ok x → P x

/-- Failure has no returning continuation, so return-only reasoning allows it. -/
def returnEffectWP : EffectWP RustEffect where
  State := Unit
  wp _ _ _ := True
instance : returnEffectWP.Monotonic where
  wp_monotonic _ _ _ := trivial
instance : returnEffectWP.Conjunctive where
  wp_conj _ _ _ := trivial

def ReturnSpec {α : Type} (r : Result α) (P : α → Prop) : Prop :=
  DWLP returnEffectWP r (fun x _ => P x) ()

theorem returns_iff_returnSpec {α : Type} (r : Result α) (P : α → Prop) :
    Returns P r ↔ ReturnSpec r P := by
  cases r with
  | ret a =>
    have hw : ReturnSpec (ok a) P ↔ P a := DWLP.ret_iff
    rw [hw]
    simp only [Returns, Result.ok.injEq]
    exact ⟨fun h => h a rfl, fun h x he => he ▸ h⟩
  | vis eff k =>
    constructor
    · intro _
      apply DWLP.vis
      trivial
    · intro _ x h
      simp at h
  | div =>
    constructor
    · intro _; exact DWLP.div
    · intro _ x h; simp at h

theorem returns_admissible {α : Type} (P : α → Prop) :
    admissible (fun r : Result α => Returns P r) := by
  have ha := DWLP.admissible returnEffectWP (fun x _ => P x) ()
  change admissible (fun r : Result α => ReturnSpec r P) at ha
  simpa only [← returns_iff_returnSpec] using ha

#check @loop.fixpoint_induct
#print axioms returns_admissible
end I1
