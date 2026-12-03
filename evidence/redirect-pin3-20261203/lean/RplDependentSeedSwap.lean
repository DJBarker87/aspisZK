import PublicSeedCore
import RplTableAverageCore
import RplDependentMeanCore

/-! Generic dependent-record update. The table map is a variable throughout,
so seed projections and law reordering do not normalize a concrete carrier. -/
noncomputable section
namespace ManySpend.RplDependent
open ManySpend.PublicSampler PTOP.PrivacyGame
open Classical
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
variable {Q A T J : Type} {C F : T → Type}

/-- Rebuild the seed while retaining its transcript, joint and field data. -/
def swapSeed (move : ∀ t, J → F t → (Q ⊕ C t → A) → (Q ⊕ C t → A))
    (H : Q → A) (s : DependentSeed T J (fun t => C t → A) F) :
    (Q → A) × DependentSeed T J (fun t => C t → A) F :=
  let m := move s.tc s.joint s.fields (Sum.elim H s.tr)
  ((fun q => m (.inl q)), ⟨s.tc, (fun c => m (.inr c)), s.joint, s.fields⟩)

theorem swapSeed_tc (move : ∀ t, J → F t → (Q ⊕ C t → A) → (Q ⊕ C t → A))
    (H : Q → A) (s : DependentSeed T J (fun t => C t → A) F) :
    (swapSeed move H s).2.tc = s.tc := rfl

theorem swapSeed_joint (move : ∀ t, J → F t → (Q ⊕ C t → A) → (Q ⊕ C t → A))
    (H : Q → A) (s : DependentSeed T J (fun t => C t → A) F) :
    (swapSeed move H s).2.joint = s.joint := rfl

theorem swapSeed_fields (move : ∀ t, J → F t → (Q ⊕ C t → A) → (Q ⊕ C t → A))
    (H : Q → A) (s : DependentSeed T J (fun t => C t → A) F) :
    (swapSeed move H s).2.fields = s.fields := rfl

/-- Heterogeneous equality avoids normalizing the concrete field-support type. -/
theorem swapSeed_fields_heq (move : ∀ t, J → F t → (Q ⊕ C t → A) → (Q ⊕ C t → A))
    (H : Q → A) (s : DependentSeed T J (fun t => C t → A) F) :
    HEq (swapSeed move H s).2.fields s.fields := HEq.rfl

/-- The law is conditional-product, not uniform on the complete seed type. -/
theorem swapSeed_mass [Fintype Q] [Fintype A] [Fintype T] [Fintype J]
    [∀ t, Fintype (C t)] [∀ t, Fintype (F t)]
    (move : ∀ t, J → F t → (Q ⊕ C t → A) → (Q ⊕ C t → A))
    (mass : ∀ t j f test, RplTable.mean (fun u => test (move t j f u)) = RplTable.mean test)
    (test : ((Q → A) × DependentSeed T J (fun t => C t → A) F) → ℚ) :
    average (fun H : Q → A => dependentExpect (fun s => test (swapSeed move H s))) =
      average (fun H : Q → A => dependentExpect (fun s => test (H,s))) := by
  unfold dependentExpect
  refine conditional_pair average average (fun _ => average) average (fun _ => average)
    (fun u => average_comm u) ?_ _ _ ?_
  · intro t u
    simpa only [average, RplTable.mean] using RplTable.front_pair u
  · intro t j f
    simpa only [swapSeed, average, RplTable.mean] using
      RplTable.product_move (move t j f) (mass t j f)
        (fun H tr => test (H,⟨t,tr,j,f⟩))

end ManySpend.RplDependent
end
#print axioms ManySpend.RplDependent.swapSeed_tc
#print axioms ManySpend.RplDependent.swapSeed_joint
#print axioms ManySpend.RplDependent.swapSeed_fields
#print axioms ManySpend.RplDependent.swapSeed_mass

#print axioms ManySpend.RplDependent.swapSeed_fields_heq
