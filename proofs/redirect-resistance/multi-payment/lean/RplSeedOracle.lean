import RplDependentSeedSwap

/-! A generic projection boundary prevents kernel conversion from normalizing
a concrete finite carrier just to identify the oracle returned with a seed. -/
noncomputable section
namespace ManySpend.RplDependent
open ManySpend.PublicSampler
set_option autoImplicit false
variable {Q A T J : Type} {C F : T → Type}

theorem swapSeed_oracle_of (move : ∀ t, J → F t → (Q ⊕ C t → A) → (Q ⊕ C t → A))
    (H : Q → A) (s : DependentSeed T J (fun t => C t → A) F) (q : Q)
    (keep : move s.tc s.joint s.fields (Sum.elim H s.tr) (.inl q) = H q) :
    (swapSeed move H s).1 q = H q := keep
end ManySpend.RplDependent
end
#print axioms ManySpend.RplDependent.swapSeed_oracle_of
