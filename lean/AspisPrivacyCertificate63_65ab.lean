import AspisPrivacyCertificate63_65y
import AspisPrivacyCertificate63_65aa

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisRR.Round150.StableSelection
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Exact native partial-cylinder condition. It compares two Good endpoints
in the same guard class, retaining their common complementary coordinates.
It is an open construction proposition, not a new protocol premise. -/
def GoodCompatible65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57) : Prop :=
  ∀ x u v, Good65 s0 store publish0 Dc x u → Good65 s0 store publish0 Dc x v →
    classMap62 s0 store x u = classMap62 s0 store x v →
    (∀ j, j ∉ actual x u → j ∉ actual x v → u j = v j) → actual x u = actual x v

def goodStableExtension65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (x : ↥(AD57 s0 store) → State) (l : GuardedClass21 s0) : (J57 → State) → Finset J57 :=
  stableExtension65 (fun u => Good65 s0 store publish0 Dc x u ∧ classMap62 s0 store x u = l) (actual x)

/-- ADDED compatible_added is the displayed open construction condition.
This lemma does not assert that the condition holds for a native inventory. -/
theorem good_partial_compatible65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (compatible_added : GoodCompatible65 s0 store publish0 Dc actual)
    (x : ↥(AD57 s0 store) → State) (l : GuardedClass21 s0) :
    PartialCompatible65 (fun u => Good65 s0 store publish0 Dc x u ∧ classMap62 s0 store x u = l) (actual x) := by
  intro u hu v hv overlap_added
  exact compatible_added x u v hu.1 hv.1 (hu.2.trans hv.2.symm) overlap_added

/-- Exact native sufficiency: the named compatibility condition constructs
a globally stable full-product extension attached on G. -/
theorem stableGood_of_compatible65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (compatible_added : GoodCompatible65 s0 store publish0 Dc actual) :
    StableGood65 s0 store publish0 Dc actual (goodStableExtension65 s0 store publish0 Dc actual) := by
  constructor
  · intro x l
    exact stableExtension_stable65 _ _ (good_partial_compatible65 s0 store publish0 Dc actual compatible_added x l)
  · intro x u good_added
    exact stableExtension_eq65 _ _
      (good_partial_compatible65 s0 store publish0 Dc actual compatible_added x (classMap62 s0 store x u))
      u u ⟨good_added,rfl⟩ (fun _ _ => rfl)

/-- Exact native necessity, including overlaps through points outside G.
ADDED stable_added is a construction antecedent, not an adopted row. -/
theorem compatible_of_stableGood65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (stable_added : StableGood65 s0 store publish0 Dc actual ext) :
    GoodCompatible65 s0 store publish0 Dc actual := by
  intro x u v gu_added gv_added class_added overlap_added
  let l := classMap62 s0 store x u
  have partial_added : PartialCompatible65
      (fun z => Good65 s0 store publish0 Dc x z ∧ classMap62 s0 store x z = l) (actual x) := by
    apply partialCompatible_of_stable65 _ _ (ext x l) (stable_added.1 x l)
    intro z hz
    rw [← hz.2]
    exact stable_added.2 x z hz.1
  exact partial_added u ⟨gu_added,rfl⟩ v ⟨gv_added,class_added.symm⟩ overlap_added

/-- The unresolved stable-extension obligation is exactly the displayed
Good compatibility proposition, with no new probabilistic assumption. -/
theorem stableGood_iff_compatible65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57) :
    (∃ ext, StableGood65 s0 store publish0 Dc actual ext) ↔ GoodCompatible65 s0 store publish0 Dc actual := by
  constructor
  · rintro ⟨ext,stable_added⟩
    exact compatible_of_stableGood65 s0 store publish0 Dc actual ext stable_added
  · intro compatible_added
    exact ⟨goodStableExtension65 s0 store publish0 Dc actual,
      stableGood_of_compatible65 s0 store publish0 Dc actual compatible_added⟩

#print axioms good_partial_compatible65
#print axioms stableGood_of_compatible65
#print axioms compatible_of_stableGood65
#print axioms stableGood_iff_compatible65
end PTOP.AspisPrivacyCertificate62
