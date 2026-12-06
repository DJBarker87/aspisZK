import AspisPrivacyCertificate63_65s

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open AspisRR.Round150.StableSelection
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

section Extension
variable {J A : Type} [Fintype J] [DecidableEq J]

/-- The cylinders of a partial inventory must assign the same coordinate set
when their complementary-coordinate constraints overlap. This is a local
construction condition, not an adopted row or an assertion about native code. -/
def PartialCompatible65 (D : (J → A) → Prop) (sel : (J → A) → Finset J) : Prop :=
  ∀ u, D u → ∀ v, D v →
    (∀ j, j ∉ sel u → j ∉ sel v → u j = v j) → sel u = sel v

def RestWitness65 (D : (J → A) → Prop) (sel : (J → A) → Finset J) (z : J → A) : Prop :=
  ∃ u, D u ∧ ∀ j, j ∉ sel u → z j = u j

/-- Complete the partial inventory by its cylinders. Uncovered points get
the empty set; no probability law on D is postulated. -/
def stableExtension65 (D : (J → A) → Prop) (sel : (J → A) → Finset J) (z : J → A) : Finset J :=
  if h : RestWitness65 D sel z then sel h.choose else ∅

/-- ADDED compatible_added is precisely the displayed cylinder condition;
domain_added and rest_added specify one witness cylinder. -/
theorem stableExtension_eq65 (D : (J → A) → Prop) (sel : (J → A) → Finset J)
    (compatible_added : PartialCompatible65 D sel) (u z : J → A)
    (domain_added : D u) (rest_added : ∀ j, j ∉ sel u → z j = u j) :
    stableExtension65 D sel z = sel u := by
  have witness_added : RestWitness65 D sel z := ⟨u,domain_added,rest_added⟩
  unfold stableExtension65
  rw [dif_pos witness_added]
  exact compatible_added _ witness_added.choose_spec.1 u domain_added (by
    intro j hj hu
    exact (witness_added.choose_spec.2 j hj).symm.trans (rest_added j hu))

/-- The extension is globally stable, including every point outside D.
ADDED compatible_added is a construction antecedent, not an adopted row. -/
theorem stableExtension_stable65 (D : (J → A) → Prop) (sel : (J → A) → Finset J)
    (compatible_added : PartialCompatible65 D sel) : Stable (stableExtension65 D sel) := by
  intro z j selected_added a
  by_cases witness_added : RestWitness65 D sel z
  · obtain ⟨u,domain_added,rest_added⟩ := witness_added
    have eq_added := stableExtension_eq65 D sel compatible_added u z domain_added rest_added
    have member_added : j ∈ sel u := by rw [← eq_added]; exact selected_added
    have rest_updated : ∀ k, k ∉ sel u → Function.update z j a k = u k := by
      intro k hk
      have different_added : k ≠ j := by intro same_added; subst k; exact hk member_added
      rw [Function.update_of_ne different_added]
      exact rest_added k hk
    exact (stableExtension_eq65 D sel compatible_added u _ domain_added rest_updated).trans eq_added.symm
  · simp [stableExtension65,witness_added] at selected_added

/-- Global stability forces the cylinder-overlap condition on any partial
attachment. All ADDED inputs are exactly stability and attachment. -/
theorem partialCompatible_of_stable65 (D : (J → A) → Prop) (sel ext : (J → A) → Finset J)
    (stable_added : Stable ext) (agree_added : ∀ u, D u → ext u = sel u) :
    PartialCompatible65 D sel := by
  intro u hu v hv overlap_added
  let z := patch u (sel u) v
  have urest : ∀ j, j ∉ ext u → z j = u j := by
    intro j hj
    have small : j ∉ sel u := by simpa only [agree_added u hu] using hj
    simp only [z,patch,if_neg small]
  have vrest : ∀ j, j ∉ ext v → z j = v j := by
    intro j hj
    have small : j ∉ sel v := by simpa only [agree_added v hv] using hj
    by_cases member_added : j ∈ sel u
    · simp only [z,patch,if_pos member_added]
    · simp only [z,patch,if_neg member_added]
      exact overlap_added j member_added small
  have from_u := cylinder_stable ext stable_added u z urest
  have from_v := cylinder_stable ext stable_added v z vrest
  rw [agree_added u hu] at from_u
  rw [agree_added v hv] at from_v
  exact from_u.symm.trans from_v

/-- Exact necessary and sufficient criterion for a full-product stable
extension. The criterion is not asserted for the native inventory here. -/
theorem stableExtension_iff65 (D : (J → A) → Prop) (sel : (J → A) → Finset J) :
    (∃ ext, Stable ext ∧ ∀ u, D u → ext u = sel u) ↔ PartialCompatible65 D sel := by
  constructor
  · rintro ⟨ext,stable_added,agree_added⟩
    exact partialCompatible_of_stable65 D sel ext stable_added agree_added
  · intro compatible_added
    exact ⟨stableExtension65 D sel,stableExtension_stable65 D sel compatible_added,
      fun u domain_added => stableExtension_eq65 D sel compatible_added u u domain_added (fun _ _ => rfl)⟩

end Extension
#print axioms stableExtension_eq65
#print axioms stableExtension_stable65
#print axioms partialCompatible_of_stable65
#print axioms stableExtension_iff65
end PTOP.AspisPrivacyCertificate62
