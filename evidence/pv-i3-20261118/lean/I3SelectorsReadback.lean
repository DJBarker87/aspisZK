import I3SelectorExpand
import I3SelectorSlices
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem selectors_readback (platform : I1.PlatformWord64)
    (point : Array aspis_core.field.QM31 10#usize)
    (out : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (hp : ∀ q ∈ point.val, CanonQM31 q)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point point=ok out) :
    (∀ q ∈ out.high.val, CanonQM31 q) ∧ (∀ q ∈ out.low.val, CanonQM31 q) ∧
    (∀ j : Fin 64, absQM31 out.high[j.val]! =selectorTree (fun k => absQM31 point.val[k]!) 6 j.val) ∧
    (∀ j : Fin 16, absQM31 out.low[j.val]! =selectorTree (fun k => absQM31 point.val[6+k]!) 4 j.val) := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point at success
  obtain ⟨s,hs,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨high,hh,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨t,ht,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨low,hl,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have es := selector_slice_high point s hs
  have et := selector_slice_low point t ht
  have pointlen : point.val.length=10 := point.property
  have slen : s.val.length=6 := by rw [es,List.length_take,pointlen]; rfl
  have tlen : t.val.length=4 := by rw [et,List.length_drop,pointlen]
  have cs : ∀ q ∈ s.val, CanonQM31 q := by intro q hq; rw [es] at hq; exact hp q (List.mem_of_mem_take hq)
  have ct : ∀ q ∈ t.val, CanonQM31 q := by intro q hq; rw [et] at hq; exact hp q (List.mem_of_mem_drop hq)
  obtain ⟨ch,eh⟩ := selector_expand_readback platform 64#usize s high (by decide) (by rw [slen]; decide) cs hh
  obtain ⟨cl,el⟩ := selector_expand_readback platform 16#usize t low (by decide) (by rw [tlen]; decide) ct hl
  dsimp only
  refine ⟨ch,cl,?_,?_⟩
  · intro j
    rw [eh j.val (by rw [slen]; exact j.isLt),slen]
    apply selectorTree_congr
    intro i hi
    rw [es]
    congr 1
    rw [getElem!_pos _ _ (by rw [List.length_take,pointlen]; omega),List.getElem_take,
      getElem!_pos point.val i (by omega)]
  · intro j
    rw [el j.val (by rw [tlen]; exact j.isLt),tlen]
    apply selectorTree_congr
    intro i hi
    rw [et]
    congr 1
    rw [getElem!_pos _ _ (by rw [List.length_drop,pointlen]; omega),List.getElem_drop,
      getElem!_pos point.val (6+i) (by omega)]

#print axioms selectors_readback
end I3
