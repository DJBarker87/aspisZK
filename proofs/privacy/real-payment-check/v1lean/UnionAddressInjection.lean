import UnionInclusionCore
noncomputable section
namespace PTOP.AspisPrivacyCertificate62.AdaptiveAspis
set_option autoImplicit false
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E)
theorem address_val (i : I) (x : ↥(PTOP.AspisPrivacyCertificate57cP.AD57 (a i).s (a i).store)) :
    (addressIn a i x).val = x.val :=
  subtype_mk_val x (address_mem a i x.val x.property)

theorem address_injective (i : I) : Function.Injective (addressIn a i) :=
  subtype_val_map_injective (addressIn a i) (address_val a i)

#print axioms address_val
#print axioms address_injective
end PTOP.AspisPrivacyCertificate62.AdaptiveAspis
