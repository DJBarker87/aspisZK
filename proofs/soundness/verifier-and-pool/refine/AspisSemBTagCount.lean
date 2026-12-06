import AspisSemBTagCoordinates
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBNativeLink semBEndpointGroup

def semBTagCountTerm (c k : Nat) : Nat :=
  if h : k<136 then (if c=(semBEndpointGroup ⟨k,h⟩ false).val then 1 else 0)+
    (if c=(semBEndpointGroup ⟨k,h⟩ true).val then 1 else 0) else 0

def semBTagCount (n c : Nat) : Nat := ((List.range n).map (semBTagCountTerm c)).sum

theorem semB_tag_count_step (n c : Nat) :
    semBTagCount (n+1) c=semBTagCount n c+semBTagCountTerm c n := by
  simp only [semBTagCount,List.range_succ,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem semB_tag_count_bound (n c : Nat) : semBTagCount n c≤2*n := by
  induction n with
  | zero => simp [semBTagCount]
  | succ n ih =>
    rw [semB_tag_count_step]
    have ht : semBTagCountTerm c n≤2 := by unfold semBTagCountTerm; split_ifs <;> omega
    omega

/-- Exact U16 increment, with a bound far below 65536. -/
theorem semB_tag_count_increment (counts : Array U16 30#usize) (index : Usize)
    (hi : index.val<30) (hc : (arrayAt counts ⟨index.val,by scalar_tac⟩).val≤272) :
    let value := U16.wrapping_add (arrayAt counts ⟨index.val,by scalar_tac⟩) 1#u16
    ∃ out, Array.update counts index value=.ok out ∧
      ∀ j, (arrayAt out j).val=(arrayAt counts j).val+if j.val=index.val then 1 else 0 := by
  dsimp only
  let value := U16.wrapping_add (arrayAt counts ⟨index.val,by scalar_tac⟩) 1#u16
  have ev : value.val=(arrayAt counts ⟨index.val,by scalar_tac⟩).val+1 := by
    rw [U16.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; change (arrayAt counts ⟨index.val,by scalar_tac⟩).val+1<65536; omega)
  obtain ⟨out,ho,eo⟩ := state_array_update counts index value (by scalar_tac)
  refine ⟨out,ho,?_⟩
  intro j
  rw [eo]
  by_cases h : j.val=index.val
  · rw [if_pos h,if_pos h,ev,show (⟨index.val,by scalar_tac⟩ : Fin (30#usize).val)=j from Fin.ext h.symm]
  · rw [if_neg h,if_neg h,Nat.add_zero]

/-- Symbolic histogram invariant for the actual offset-counting loop. -/
theorem semB_tag_count_loop (counts : Array U16 30#usize) (index : Usize)
    (hc : ∀ j, (arrayAt counts j).val=semBTagCount index.val j.val) :
    ∃ out, build_copy_tag_coordinate_offsets_loop0 counts index=.ok out ∧
      ∀ j, (arrayAt out j).val=semBTagCount (max 136 index.val) j.val := by
  have hlen : (Slice.len (Array.to_slice constants.COPY_LINKS)).val=136 := by simp [Slice.len]
  by_cases hi : index.val<136
  · let i : Fin 136 := ⟨index.val,hi⟩
    let pi := semBTagCoord i false
    let ci := semBTagCoord i true
    have bp : pi.val<30 := (semBEndpointGroup i false).isLt
    have bc : ci.val<30 := (semBEndpointGroup i true).isLt
    have cp : (arrayAt counts ⟨pi.val,by scalar_tac⟩).val≤272 := by
      rw [hc]; simp only [Fin.val_mk]; have hb := semB_tag_count_bound index.val pi.val; omega
    obtain ⟨a1,ha1,ea1⟩ := semB_tag_count_increment counts pi bp cp
    have cc : (arrayAt a1 ⟨ci.val,by scalar_tac⟩).val≤272 := by
      rw [ea1,hc]; simp only [Fin.val_mk]; have hb := semB_tag_count_bound index.val ci.val; split_ifs <;> omega
    obtain ⟨a2,ha2,ea2⟩ := semB_tag_count_increment a1 ci bc cc
    let next := Usize.wrapping_add index 1#usize
    have en : next.val=index.val+1 := semB_add_table _ _ (by scalar_tac)
    have ca2 : ∀ j, (arrayAt a2 j).val=semBTagCount next.val j.val := by
      intro j
      rw [ea2,ea1,hc,en,semB_tag_count_step]
      simp only [semBTagCountTerm,dif_pos hi]
      change (semBTagCount index.val j.val+(if j.val=(semBEndpointGroup i false).val then 1 else 0))+
        (if j.val=(semBEndpointGroup i true).val then 1 else 0)=_
      dsimp only [i]
      omega
    obtain ⟨out,ho,eo⟩ := semB_tag_count_loop a2 next ca2
    obtain ⟨groups,hg,eg⟩ := semB_tag_coordinate_reads
    have rgp := (eg i false).1
    have rlp := (eg i false).2.1
    have rgc := (eg i true).1
    have rlc := (eg i true).2.1
    have ecp := (eg i false).2.2
    have ecc := (eg i true).2.2
    have elink : arrayAt constants.COPY_LINKS ⟨index.val,by scalar_tac⟩=semBNativeLink i := by unfold semBNativeLink; rfl
    dsimp only [pi] at ha1
    dsimp only [ci] at ha2
    have body : build_copy_tag_coordinate_offsets_loop0.body counts index=.ok (.cont (a2,next)) := by
      simp only [build_copy_tag_coordinate_offsets_loop0.body,lift,bind_ok,
        show index<Slice.len (Array.to_slice constants.COPY_LINKS) from by change index.val<_ ; rw [hlen]; exact hi,ite_true,
        array_index_at constants.COPY_LINKS index (by scalar_tac),elink,hg]
      simp only [semBTagGroup,semBTagLocal,semBNativeEndpoint,Bool.false_eq_true,ite_false,ite_true] at rgp rlp rgc rlc
      simp only [rgp,rlp,rgc,rlc,ecp,ecc,bind_tc_eq,bind_ok,
        array_index_at counts (semBTagCoord i false) (by exact bp),ha1,array_index_at a1 (semBTagCoord i true) (by exact bc),ha2]
      rfl
    refine ⟨out,?_,?_⟩
    · unfold build_copy_tag_coordinate_offsets_loop0
      rw [loop.eq_1]
      simp only [body,bind_ok]
      exact ho
    · intro j
      have hn : max 136 next.val=136 := by rw [en]; omega
      rw [eo,hn,show max 136 index.val=136 from by omega]
  · refine ⟨counts,?_,?_⟩
    · unfold build_copy_tag_coordinate_offsets_loop0
      rw [loop.eq_1]
      simp only [build_copy_tag_coordinate_offsets_loop0.body,lift,bind_ok,
        show ¬index<Slice.len (Array.to_slice constants.COPY_LINKS) from by change ¬index.val<_ ; rw [hlen]; exact hi,ite_false]
    · intro j
      rw [hc,show max 136 index.val=index.val from by omega]
termination_by 136-index.val
decreasing_by rw [en]; omega

#check semB_tag_count_step
#print axioms semB_tag_count_step
#check semB_tag_count_bound
#print axioms semB_tag_count_bound
#check semB_tag_count_increment
#print axioms semB_tag_count_increment
#check semB_tag_count_loop
#print axioms semB_tag_count_loop
end AspisRefine.Semantic
