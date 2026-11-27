import AspisSemanticMaskLinears
import AspisSemanticMaskScatterLoops
import AspisSemanticMaskPower
import AspisSemanticHornerLoops
import AspisSemanticFieldBlockCodec
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_core.state_only_hiding

noncomputable def maskHorner (f : Fin 27 → QM31Exact) (x : QM31Exact) : QM31Exact :=
  ((List.ofFn f).take 26).foldr (fun c acc => x*acc+c) (f 26)

theorem coefficientView_list (b : MaskCoefficients) :
    b.val.map absQM31 = List.ofFn (coefficientView b) := by
  rw [← arrayAt_ofFn b, List.map_ofFn]
  rfl

/-- Complete emitted mask evaluation, expressed by its exact scatter polynomial.
The subsequent sum-of-mask-factors identity is a separate mathematical join. -/
theorem selected_mask_scatter_horner_refines
    (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize) (g : aspis_core.field.QM31)
    (point : Array aspis_core.field.QM31 10#usize)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) (hm : ∀ j, CanonQM31 (arrayAt m j))
    (hg : CanonQM31 g) (hp : ∀ j, CanonQM31 (arrayAt point j)) :
    ∃ out, state_only_selected_mask_value a m g point = .ok out ∧ CanonQM31 out ∧
      absQM31 out = maskHorner
        (scatterApply (onlyScatterTerms m) (scatterApply (c1ScatterTerms a) (fun _ => 0)))
        (R0P.Mask.maskLinear 0 (fun j => absQM31 (arrayAt point j))) +
        (1 + R0P.Mask.maskLinear 16 (fun j => absQM31 (arrayAt point j)) ^ 26) * absQM31 g := by
  obtain ⟨linear,explicit,hlin,clin,cexp,elin,eexp⟩ := selected_mask_linears_refines point hp
  let initial := Array.repeat 27#usize aspis_core.field.QM31.ZERO
  have initial_at (j : Fin (27#usize).val) : arrayAt initial j = aspis_core.field.QM31.ZERO := by
    change (List.replicate 27 aspis_core.field.QM31.ZERO)[j.val] = _
    rw [List.getElem_replicate]
  have cinit : ∀ j, CanonQM31 (arrayAt initial j) := by
    intro j
    rw [initial_at]
    exact qm31_zero_canon
  have einit : coefficientView initial = fun _ => 0 := by
    funext j
    unfold coefficientView
    rw [initial_at,absQM31_zero]
  obtain ⟨b1,hb1,cb1,eb1⟩ := mask_scatter_c1_loop a initial 0#usize 16#usize (by decide) ha cinit
  obtain ⟨b2,hb2,cb2,eb2⟩ := mask_scatter_only_loop m b1 0#usize 10#usize (by decide) hm cb1
  have take1 : (c1ScatterTerms a).take 16 = c1ScatterTerms a := by
    apply List.take_of_length_le
    simp only [c1ScatterTerms,List.length_ofFn]
    omega
  have take2 : (onlyScatterTerms m).take 10 = onlyScatterTerms m := by
    apply List.take_of_length_le
    simp only [onlyScatterTerms,List.length_ofFn]
    omega
  have v1 : coefficientView b1 = scatterApply (c1ScatterTerms a) (fun _ => 0) := by
    simpa only [show (0#usize).val=0 from by scalar_tac,
      show (16#usize).val=16 from by scalar_tac, Nat.sub_zero,List.drop_zero,
      take1,einit] using eb1
  have v2 : coefficientView b2 =
      scatterApply (onlyScatterTerms m) (scatterApply (c1ScatterTerms a) (fun _ => 0)) := by
    simpa only [show (0#usize).val=0 from by scalar_tac,
      show (10#usize).val=10 from by scalar_tac,Nat.sub_zero,List.drop_zero,
      take2,v1] using eb2
  obtain ⟨prepared,hprepared,hrun⟩ := prepared_horner_refines linear clin
  let high := arrayAt b2 ⟨26,by scalar_tac⟩
  have hhigh : Array.index_usize b2 26#usize = .ok high := by
    simpa [high] using array_index_at b2 26#usize (by decide)
  have ccoeff : ∀ x ∈ b2.val, CanonQM31 x := by
    intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    subst x
    exact cb2 ⟨i,by have := b2.property; omega⟩
  obtain ⟨shared,hshared,cshared,eshared⟩ := hrun 27#usize b2 high 26#usize ccoeff (cb2 _) (by decide)
  rw [show (26#usize).val=26 from by scalar_tac] at eshared
  dsimp only [initial] at hb1
  obtain ⟨power,hpower,cpower,epower⟩ := mask_power_26_refines explicit cexp
  obtain ⟨factor,hfactor,cfactor,efactor⟩ := qm31_add_refines aspis_core.field.QM31.ONE power qm31_one_canon cpower
  obtain ⟨term,hterm,cterm,eterm⟩ := qm31_mul_refines factor g cfactor hg
  obtain ⟨out,hout,cout,eout⟩ := qm31_add_refines shared term cshared cterm
  refine ⟨out,?_,cout,?_⟩
  · simp only [state_only_selected_mask_value,hlin,bind_ok,Aeneas.Std.uncurry,
      show STATE_ONLY_HIDING_C1_COLUMNS=16#usize from by unfold STATE_ONLY_HIDING_C1_COLUMNS; rfl,
      show STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS=10#usize from by unfold STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS; rfl,
      show STATE_ONLY_HIDING_FACTOR_DEGREE=26#usize from by unfold STATE_ONLY_HIDING_FACTOR_DEGREE; rfl,
      hb1,hb2,hprepared,hhigh,mask_horner_loop_eq,hshared,hpower,hfactor,hterm,hout]
  · rw [eout,eterm,efactor,epower,absQM31_one,eshared]
    rw [elin,eexp]
    congr 1
    rw [← List.foldr_map (f := absQM31) (g := fun c acc => (R0P.Mask.maskLinear 0 (fun j => absQM31 (arrayAt point j)))*acc+c),List.map_take,coefficientView_list]
    change ((List.ofFn (coefficientView b2)).take 26).foldr _
      (coefficientView b2 26) = _
    rw [v2]
    rfl

#print axioms coefficientView_list
#print axioms selected_mask_scatter_horner_refines
end AspisRefine.Semantic
