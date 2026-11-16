import AspisSemanticMaskSum
import R1ConcretePackBasis
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open scoped BigOperators

noncomputable abbrev maskEmbed := algebraMap QM31Exact AspisWideTower.WideExact

theorem exact_mask_basis_model (j : Fin 4) :
    maskEmbed (exactMaskBasis j) = R0P.Mask.towerBasis AspisR1.ConcretePackBasis.basis j := by
  fin_cases j <;> ext <;>
    simp [maskEmbed,exactMaskBasis,maskI,R0P.Mask.towerBasis,
      AspisR1.ConcretePackBasis.basis,AspisR1.GenericPackBasis.ofEmbedding,
      AspisR1.ConcretePackBasis.iE,AspisR1.ConcretePackBasis.uE,
      AspisWideTower.cm31I,AspisWideTower.wideU]

theorem mask_linear_embed (family : Nat) (alpha : Fin 10 → QM31Exact) :
    maskEmbed (R0P.Mask.maskLinear family alpha) =
      R0P.Mask.maskLinear family (fun j => maskEmbed (alpha j)) := by
  simp [R0P.Mask.maskLinear,map_sum,map_mul,map_ofNat]

/-- Full pinned selected-mask evaluator against the existing maskValue, using
its existing concrete independent packing basis in the exact wide carrier. -/
theorem state_only_selected_mask_value_refines
    (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize) (g : aspis_core.field.QM31)
    (point : Array aspis_core.field.QM31 10#usize)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) (hm : ∀ j, CanonQM31 (arrayAt m j))
    (hg : CanonQM31 g) (hp : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ out, aspis_core.state_only_hiding.state_only_selected_mask_value a m g point = .ok out ∧
      CanonQM31 out ∧ maskEmbed (absQM31 out) =
        R0P.Mask.maskValue AspisR1.ConcretePackBasis.basis
          (fun c => maskEmbed (absQM31 (arrayAt a ⟨c.val,by have := c.isLt; scalar_tac⟩)))
          (fun c => maskEmbed (absQM31 (arrayAt m ⟨c.val,by have := c.isLt; scalar_tac⟩)))
          (maskEmbed (absQM31 g)) (fun j => maskEmbed (absQM31 (arrayAt point j))) := by
  obtain ⟨out,hout,cout,eout⟩ := selected_mask_scatter_horner_refines a m g point ha hm hg hp
  refine ⟨out,hout,cout,?_⟩
  rw [eout,mask_scatter_horner_sum]
  simp only [map_add,map_mul,map_pow,map_sum,map_one,exact_mask_basis_model,mask_linear_embed,
    R0P.Mask.maskValue,R0P.Mask.maskFactors,R0P.Mask.mulTowerBasis]
  have hmul (a b c : AspisWideTower.WideExact) : a*(b*c) = (b*a)*c := by ring
  simp_rw [hmul]
  ring

#print axioms exact_mask_basis_model
#print axioms mask_linear_embed
#print axioms state_only_selected_mask_value_refines
end AspisRefine.Semantic
