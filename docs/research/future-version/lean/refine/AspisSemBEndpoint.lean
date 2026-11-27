import AspisSemBEndpointAddress
import AspisSemBScratchAdd
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBNativeLink semBNativeEndpoint semBEndpointHigh semBEndpointGroup semBEndpointPattern semBGroupKey semBPatternKey

/-- The actual emitted endpoint updates precisely the two sparse coordinates.
The unused tag argument has no effect at this stage of the optimized tensor. -/
theorem SemBFact_accumulate_endpoint (s : Slice aspis_core.field.QM31)
    (i : Fin 136) (side : Bool) (tag : U32) (weight : aspis_core.field.M31)
    (selectors : Selectors) (hs : 103≤s.val.length)
    (cs : ∀ j : Fin s.val.length, CanonQM31 s.val[j.val])
    (ch : ∀ j, CanonQM31 (arrayAt selectors.high j)) (bw : weight.val≤1) :
    ∃ out, accumulate_endpoint_selector_tensor_basis s (semBSide side)
      (semBNativeEndpoint i side) tag weight selectors=.ok out ∧
      ∃ hl : out.val.length=s.val.length,
      (∀ j : Fin out.val.length, CanonQM31 out.val[j.val]) ∧
      ∀ j : Fin s.val.length,
        absQM31 (out.val[j.val]'(by rw [hl]; exact j.isLt))=
          absQM31 s.val[j.val]+
            (if j.val=30+(semBEndpointGroup i side).val then
              absQM31 (arrayAt selectors.high (semBEndpointHigh i side))*(weight.val : QM31Exact) else 0)+
            (if j.val=60+(semBEndpointPattern i side).val then
              absQM31 (arrayAt selectors.high (semBEndpointHigh i side)) else 0) := by
  let e := semBNativeEndpoint i side
  let g := (semBGroupKey (semBEndpointGroup i side)).1
  let l := (semBGroupKey (semBEndpointGroup i side)).2
  let p := (semBPatternKey (semBEndpointPattern i side)).2.1
  let group := Usize.wrapping_add (semBSide side) (core.convert.num.FromUsizeU8.from e.slot)
  let localIndex := core.convert.num.FromUsizeU16.from e.row &&& 15#usize
  let highIndex := Usize.wrapping_shr (core.convert.num.FromUsizeU16.from e.row) 4#u32
  let pat := core.convert.num.FromUsizeU8.from e.pattern
  have ea := semB_endpoint_address i side
  have eg : group.val=g.val := ea.1
  have el : localIndex.val=l.val := ea.2.1
  have eh : highIndex.val=(semBEndpointHigh i side).val := ea.2.2.1
  have ep : pat.val=p.val := ea.2.2.2.1
  obtain ⟨groups,patterns,hg,hp,ecg,ecp⟩ := SemBFact_copy_coordinate_tables
  have rg : Array.index_usize groups group=.ok (arrayAt groups g) := by
    convert array_index_at groups group (by rw [eg]; have := g.isLt; scalar_tac) using 1
    congr 2
    exact Fin.ext eg.symm
  have rl : Array.index_usize (arrayAt groups g) localIndex=.ok (semBIndexByte (semBEndpointGroup i side).val) := by
    convert array_index_at (arrayAt groups g) localIndex (by rw [el]; have := l.isLt; scalar_tac) using 1
    rw [show (⟨localIndex.val,by rw [el]; have := l.isLt; scalar_tac⟩ : Fin (16#usize).val)=l from Fin.ext el]
    exact congrArg Result.ok (ecg i side).symm
  have rpg : Array.index_usize patterns group=.ok (arrayAt patterns (semBPatternKey (semBEndpointPattern i side)).1) := by
    convert array_index_at patterns group (by rw [eg]; have := g.isLt; scalar_tac) using 1
    congr 2
    exact Fin.ext (eg.trans (congrArg Fin.val ea.2.2.2.2.1)).symm
  have rpp : Array.index_usize (arrayAt patterns (semBPatternKey (semBEndpointPattern i side)).1) pat=
      .ok (arrayAt (arrayAt patterns (semBPatternKey (semBEndpointPattern i side)).1) p) := by
    convert array_index_at (arrayAt patterns (semBPatternKey (semBEndpointPattern i side)).1) pat (by rw [ep]; have := p.isLt; scalar_tac) using 1
    congr 2
    exact Fin.ext ep.symm
  have rpl : Array.index_usize (arrayAt (arrayAt patterns (semBPatternKey (semBEndpointPattern i side)).1) p) localIndex=
      .ok (semBIndexByte (semBEndpointPattern i side).val) := by
    convert array_index_at (arrayAt (arrayAt patterns (semBPatternKey (semBEndpointPattern i side)).1) p) localIndex
      (by rw [el]; have := l.isLt; scalar_tac) using 1
    rw [show (⟨localIndex.val,by rw [el]; have := l.isLt; scalar_tac⟩ : Fin (16#usize).val)=
      (semBPatternKey (semBEndpointPattern i side)).2.2 from Fin.ext (el.trans (congrArg Fin.val ea.2.2.2.2.2))]
    exact congrArg Result.ok (ecp i side).symm
  have rh : Array.index_usize selectors.high highIndex=.ok (arrayAt selectors.high (semBEndpointHigh i side)) := by
    convert array_index_at selectors.high highIndex (by rw [eh]; have := (semBEndpointHigh i side).isLt; scalar_tac) using 1
    congr 2
    exact Fin.ext eh.symm
  let wi := Usize.wrapping_add 30#usize (Usize.ofNat (semBEndpointGroup i side).val (by have := (semBEndpointGroup i side).isLt; scalar_tac))
  let pi := Usize.wrapping_add 60#usize (Usize.ofNat (semBEndpointPattern i side).val (by have := (semBEndpointPattern i side).isLt; scalar_tac))
  have gc : core.convert.num.FromUsizeU8.from (semBIndexByte (semBEndpointGroup i side).val)=Usize.ofNat (semBEndpointGroup i side).val (by have := (semBEndpointGroup i side).isLt; scalar_tac) := by
    apply UScalar.val_eq_imp
    rw [core.convert.num.FromUsizeU8.from_val_eq]
    change (semBEndpointGroup i side).val%256=(semBEndpointGroup i side).val
    exact Nat.mod_eq_of_lt (by have := (semBEndpointGroup i side).isLt; omega)
  have pc : core.convert.num.FromUsizeU8.from (semBIndexByte (semBEndpointPattern i side).val)=Usize.ofNat (semBEndpointPattern i side).val (by have := (semBEndpointPattern i side).isLt; scalar_tac) := by
    apply UScalar.val_eq_imp
    rw [core.convert.num.FromUsizeU8.from_val_eq]
    change (semBEndpointPattern i side).val%256=(semBEndpointPattern i side).val
    exact Nat.mod_eq_of_lt (by have := (semBEndpointPattern i side).isLt; omega)
  have ewi : wi.val=30+(semBEndpointGroup i side).val := semB_add_table _ _ (by have := (semBEndpointGroup i side).isLt; scalar_tac)
  have epi : pi.val=60+(semBEndpointPattern i side).val := semB_add_table _ _ (by have := (semBEndpointPattern i side).isLt; scalar_tac)
  obtain ⟨w,hw,cw,ew,ewb⟩ := SemBFact_selected_binary_weight (arrayAt selectors.high (semBEndpointHigh i side)) weight (ch _)
  obtain ⟨out,hout,hl,cout,eout⟩ := semB_scratch_add_two s wi pi w (arrayAt selectors.high (semBEndpointHigh i side))
    (by rw [ewi]; have := (semBEndpointGroup i side).isLt; omega)
    (by rw [epi]; have := (semBEndpointPattern i side).isLt; omega)
    (by rw [ewi,epi]; have := (semBEndpointGroup i side).isLt; omega) cs cw (ch _)
  refine ⟨out,?_,hl,cout,?_⟩
  · unfold accumulate_endpoint_selector_tensor_basis
    simp only [lift,bind_ok]
    change (do
      let high ← Array.index_usize selectors.high highIndex
      let a ← COPY_GROUP_LOCAL_COORDINATES
      let a1 ← Array.index_usize a group
      let gc ← Array.index_usize a1 localIndex
      let old ← Slice.index_usize s (Usize.wrapping_add COPY_SELECTOR_TENSOR_WEIGHT_OFFSET (core.convert.num.FromUsizeU8.from gc))
      let w ← selected_binary_weight high weight
      let v ← aspis_core.field.QM31.add old w
      let s1 ← Slice.update s (Usize.wrapping_add COPY_SELECTOR_TENSOR_WEIGHT_OFFSET (core.convert.num.FromUsizeU8.from gc)) v
      let a2 ← COPY_PATTERN_LOCAL_COORDINATES
      massert (group<4#usize)
      let a3 ← Array.index_usize a2 group
      let a4 ← Array.index_usize a3 pat
      let pc ← Array.index_usize a4 localIndex
      let old1 ← Slice.index_usize s1 (Usize.wrapping_add COPY_SELECTOR_TENSOR_PATTERN_OFFSET (core.convert.num.FromUsizeU8.from pc))
      let v1 ← aspis_core.field.QM31.add old1 high
      Slice.update s1 (Usize.wrapping_add COPY_SELECTOR_TENSOR_PATTERN_OFFSET (core.convert.num.FromUsizeU8.from pc)) v1)=.ok out
    simp only [rh,hg,rg,rl,gc,pc,COPY_SELECTOR_TENSOR_WEIGHT_OFFSET,
      hp,rpg,rpp,rpl,COPY_SELECTOR_TENSOR_PATTERN_OFFSET,
      show group<4#usize from by change group.val<_ ; rw [eg]; exact g.isLt,
      massert,lift,bind_tc_eq,bind_ok,ite_true,hw]
    exact hout
  · intro j
    simpa only [ewi,epi,ewb bw] using eout j

#check SemBFact_accumulate_endpoint
#print axioms SemBFact_accumulate_endpoint
end AspisRefine.Semantic
