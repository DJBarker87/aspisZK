import AspisSemBEndpoint
import AspisSemBCopyWeight
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBNativeLink semBNativeEndpoint semBEndpointHigh semBEndpointGroup semBEndpointPattern semBModelLink

def semBTensorEndpointTerm (selectors : Selectors) (index : Nat) (variant : R0P.Variant)
    (i : Fin 136) (side : Bool) (j : Nat) : QM31Exact :=
  (if j=30+(semBEndpointGroup i side).val then
    absQM31 (arrayAt selectors.high (semBEndpointHigh i side))*R0P.copyLinkWeight (semBModelLink i) index variant else 0)+
  (if j=60+(semBEndpointPattern i side).val then
    absQM31 (arrayAt selectors.high (semBEndpointHigh i side)) else 0)

def semBTensorTerm (selectors : Selectors) (index : Nat) (variant : R0P.Variant)
    (j k : Nat) : QM31Exact :=
  if h : k<136 then semBTensorEndpointTerm selectors index variant ⟨k,h⟩ false j+
    semBTensorEndpointTerm selectors index variant ⟨k,h⟩ true j else 0

def semBTensorSuffix (selectors : Selectors) (index : Nat) (variant : R0P.Variant)
    (start j : Nat) : QM31Exact :=
  ((List.range' start (136-start)).map (semBTensorTerm selectors index variant j)).sum

/-- The actual 136-link loop, retaining arbitrary initial scratch contents.
No tensor output or source-success premise is assumed. -/
theorem SemBFact_copy_tensor_loop (selectors : Selectors) (index : U64)
    (variant : PoolV1PairForestCompiledVariantV1) (v : alloc.vec.Vec aspis_core.field.QM31)
    (linkIndex : Usize) (hs : 103≤v.val.length)
    (cv : ∀ j : Fin v.val.length, CanonQM31 v.val[j.val])
    (ch : ∀ j, CanonQM31 (arrayAt selectors.high j)) :
    ∃ out, evaluate_with_selectors_loop selectors index variant v linkIndex=.ok out ∧
      ∃ hl : out.val.length=v.val.length,
      (∀ j : Fin out.val.length, CanonQM31 out.val[j.val]) ∧
      ∀ j : Fin v.val.length,
        absQM31 (out.val[j.val]'(by rw [hl]; exact j.isLt))=
          absQM31 v.val[j.val]+semBTensorSuffix selectors index.val (semBCopyVariant variant) linkIndex.val j.val := by
  by_cases hi : linkIndex.val<136
  · let i : Fin 136 := ⟨linkIndex.val,hi⟩
    obtain ⟨weight,hw,bw,ew⟩ := SemBFact_link_weight i index variant
    obtain ⟨s1,hs1,hl1,cs1,es1⟩ := SemBFact_accumulate_endpoint v.slice i false (semBNativeLink i).tag weight selectors hs cv ch bw
    obtain ⟨s2,hs2,hl2,cs2,es2⟩ := SemBFact_accumulate_endpoint s1 i true (semBNativeLink i).tag weight selectors (by rw [hl1]; exact hs) cs1 ch bw
    let v2 : alloc.vec.Vec aspis_core.field.QM31 := ⟨s2⟩
    let next := Usize.wrapping_add linkIndex 1#usize
    have en : next.val=linkIndex.val+1 := semB_add_table _ _ (by scalar_tac)
    have hv2 : v2.val.length=v.val.length := hl2.trans hl1
    obtain ⟨out,ho,hlo,co,eo⟩ := SemBFact_copy_tensor_loop selectors index variant v2 next (by rw [hv2]; exact hs) cs2 ch
    have elink : arrayAt constants.COPY_LINKS ⟨linkIndex.val,by scalar_tac⟩=semBNativeLink i := by
      unfold semBNativeLink
      rfl
    have step : evaluate_with_selectors_loop.body selectors index variant v linkIndex=.ok (.cont (v2,next)) := by
      simp only [evaluate_with_selectors_loop.body,POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1,
        show linkIndex<136#usize from hi,ite_true,
        array_index_at constants.COPY_LINKS linkIndex (by scalar_tac)]
      simp only [alloc.vec.Vec.deref_mut,lift,bind_tc_eq,bind_ok,elink]
      change (do
        let weight ← link_weight (semBNativeLink i) index variant
        let s1 ← accumulate_endpoint_selector_tensor_basis v.slice 0#usize (semBNativeLink i).producer (semBNativeLink i).tag weight selectors
        let s2 ← accumulate_endpoint_selector_tensor_basis s1 2#usize (semBNativeLink i).consumer (semBNativeLink i).tag weight selectors
        .ok (ControlFlow.cont ((⟨s2⟩ : alloc.vec.Vec aspis_core.field.QM31),next) : ControlFlow (alloc.vec.Vec aspis_core.field.QM31 × Usize) (alloc.vec.Vec aspis_core.field.QM31)))=.ok (ControlFlow.cont (v2,next))
      simp only [semBSide,semBNativeEndpoint,Bool.false_eq_true,ite_false,ite_true] at hs1 hs2
      simp only [hw,hs1,hs2,bind_tc_eq,bind_ok]
      rfl
    refine ⟨out,?_,hlo.trans hv2,co,?_⟩
    · unfold evaluate_with_selectors_loop
      rw [loop.eq_1]
      simp only [step,bind_ok]
      exact ho
    · intro j
      rw [eo ⟨j.val,by rw [hv2]; exact j.isLt⟩]
      change absQM31 (s2.val[j.val]'(by rw [hl2,hl1]; exact j.isLt))+_= _
      rw [es2 ⟨j.val,by rw [hl1]; exact j.isLt⟩,es1 j,ew,en]
      have hn : 136-linkIndex.val=(136-(linkIndex.val+1))+1 := by omega
      simp only [semBTensorSuffix,hn,List.range'_succ,List.map_cons,List.sum_cons,
        semBTensorTerm,dif_pos hi,semBTensorEndpointTerm]
      simp only [add_assoc]
      rfl
  · refine ⟨v,?_,rfl,cv,?_⟩
    · unfold evaluate_with_selectors_loop
      rw [loop.eq_1]
      simp only [evaluate_with_selectors_loop.body,POOL_V1_PAIR_FOREST_COPY_TERMINAL_LINKS_V1,
        show ¬linkIndex<136#usize from hi,ite_false,bind_ok]
    · intro j
      simp only [semBTensorSuffix,show 136-linkIndex.val=0 from by omega,List.range'_zero,List.map_nil,List.sum_nil,add_zero]
termination_by 136-linkIndex.val
decreasing_by rw [en]; omega

#check SemBFact_copy_tensor_loop
#print axioms SemBFact_copy_tensor_loop
end AspisRefine.Semantic
