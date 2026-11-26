import AspisPrivacyCertificate62t00

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Pure finite-union membership, with the finite carrier kept abstract. -/
theorem mem_finite_union62 {I O : Type} [Fintype I] (f : I → Finset O) (i : I) (o : O)
    (member_added : o ∈ f i) : o ∈ Finset.univ.biUnion f :=
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,member_added⟩

#print axioms mem_finite_union62
end PTOP.AspisPrivacyCertificate62
