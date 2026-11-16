import AspisSemanticPoseidonGroups
import AspisPackRefine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

private theorem slice_result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- The complete four-lane endpoint address is exact on both supported word widths. -/
theorem state_group_slice_end (g : Usize) (hg : g.val<4) :
    (Usize.wrapping_add (Usize.wrapping_mul 4#usize g) 4#usize).val = 4*g.val+4 := by
  have hm := (state_group_offsets g hg).1
  have hw : 16 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 16<2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [Usize.wrapping_add_val_eq,hm]
  simp only [show (4#usize).val=4 from by scalar_tac]
  exact Nat.mod_eq_of_lt (by omega)

/-- The actual projected-oracle group slice has exactly the four addressed words. -/
theorem state_group_slice (a : Array aspis_core.field.QM31 16#usize) (g : Usize) (hg : g.val<4) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.QM31)) a
        {start:=Usize.wrapping_mul 4#usize g,
         «end»:=Usize.wrapping_add (Usize.wrapping_mul 4#usize g) 4#usize} = .ok s ∧
      s.val = List.ofFn (fun k : Fin 4 => arrayAt a ⟨4*g.val+k.val,by have := k.isLt; scalar_tac⟩) := by
  letI : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩
  let start := Usize.wrapping_mul 4#usize g
  let stop := Usize.wrapping_add start 4#usize
  have vs : start.val=4*g.val := (state_group_offsets g hg).1
  have ve : stop.val=4*g.val+4 := state_group_slice_end g hg
  have hs := Aeneas.Std.Array.index_SliceIndexRangeUsizeSlice.step a {start:=start,«end»:=stop}
    (by scalar_tac) (by scalar_tac)
  obtain ⟨s,hs,es,ls⟩ := slice_result_of_spec _ _ hs
  refine ⟨s,hs,?_⟩
  have el : s.val.length=4 := by
    change s.val.length=stop.val-start.val at ls
    rw [vs,ve] at ls
    omega
  have la : a.val.length=16 := a.property
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using el
  · intro k hk hk'
    have es' : s.val = a.val.slice (4*g.val) (4*g.val+4) := by
      simpa only [vs,ve] using es
    have hb : k < (a.val.slice (4*g.val) (4*g.val+4)).length := by rw [← es']; exact hk
    have ee := congrArg (fun l : List aspis_core.field.QM31 => l[k]?) es'
    simp only [List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hb] at ee
    have hread : s.val[k] = a.val[4*g.val+k]'(by omega) :=
      (Option.some.inj ee).trans (List.getElem_slice _ _ _ _ (by omega))
    simpa only [List.getElem_ofFn,arrayAt] using hread

/-- The actual group slice and pack, with all slice and packing domains discharged. -/
theorem state_group_pack_refines (a : Array aspis_core.field.QM31 16#usize) (g : Usize) (hg : g.val<4)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) :
    ∃ s out, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.QM31)) a
        {start:=Usize.wrapping_mul 4#usize g,
         «end»:=Usize.wrapping_add (Usize.wrapping_mul 4#usize g) 4#usize} = .ok s ∧
      aspis_core.field.qm31_pack_base4 s = .ok out ∧ CanonQM31 out ∧
      absQM31 out = R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k : Fin 4 => absQM31 (arrayAt a ⟨4*g.val+k.val,by have := k.isLt; scalar_tac⟩)) := by
  obtain ⟨s,hs,es⟩ := state_group_slice a g hg
  have cs : ∀ x ∈ s.val, CanonQM31 x := by
    rw [es]
    intro x hx
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
    exact hc _
  obtain ⟨out,ho,co,eo⟩ := qm31_pack_base4_refines s (by rw [es,List.length_ofFn]) cs
  refine ⟨s,out,hs,ho,co,?_⟩
  rw [eo,es]
  simp [qm31PackModel,List.ofFn_succ,R0P.poseidonPackingFormula]

#print axioms state_group_slice_end
#print axioms state_group_slice
#print axioms state_group_pack_refines
end AspisRefine.Semantic
