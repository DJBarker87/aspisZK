import AspisSemBGroupTable
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBGroupKey

/-- Symbolic sparse-scatter loop: only one registry key changes per step. -/
theorem semB_group_build_loop (a : SemBGroupTable) (coordinate : Usize)
    (hc : coordinate.val≤30) (ha : SemBGroupPrefix a coordinate.val) :
    ∃ out, build_group_local_coordinates_loop a coordinate=.ok out ∧ SemBGroupPrefix out 30 := by
  have hlen : (Slice.len (Array.to_slice COPY_GROUP_LOCAL_COORDINATE_GROUPS)).val=30 := by simp [Slice.len]
  by_cases h : coordinate.val<30
  · let k : Fin 30 := ⟨coordinate.val,h⟩
    let g := (semBGroupKey k).1
    let l := (semBGroupKey k).2
    let gi := Usize.ofNat g.val (by have := g.isLt; scalar_tac)
    let li := Usize.ofNat l.val (by have := l.isLt; scalar_tac)
    have egi : gi.val=g.val := by scalar_tac
    have eli : li.val=l.val := by scalar_tac
    have es := semB_group_key_source k
    have eg : UScalar.cast .Usize (arrayAt COPY_GROUP_LOCAL_COORDINATE_GROUPS ⟨coordinate.val,by scalar_tac⟩)=gi := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_eq,es.1]
      rw [egi]
      exact Nat.mod_eq_of_lt (by have := g.isLt; scalar_tac)
    have el : UScalar.cast .Usize (arrayAt COPY_GROUP_LOCAL_COORDINATE_LOCALS ⟨coordinate.val,by scalar_tac⟩)=li := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_eq,es.2]
      rw [eli]
      exact Nat.mod_eq_of_lt (by have := l.isLt; scalar_tac)
    obtain ⟨a1,ha1,ea1⟩ := semB_group_scatter a g l (semBIndexByte coordinate.val)
    have ca1 : SemBGroupPrefix a1 (coordinate.val+1) := by
      intro g' l'
      rw [ea1,semB_key_prefix_step semBGroupKey (fun _ _ h => semB_group_keys_unique _ _ h) coordinate.val h,ha]
    let next := Usize.wrapping_add coordinate 1#usize
    have en : next.val=coordinate.val+1 := semB_add_table coordinate 1#usize (by scalar_tac)
    obtain ⟨out,ho,eout⟩ := semB_group_build_loop a1 next (by omega) (by rw [en]; exact ca1)
    have step : build_group_local_coordinates_loop.body a coordinate=.ok (.cont (a1,next)) := by
      simp only [build_group_local_coordinates_loop.body,lift,bind_ok,
        show coordinate<Slice.len (Array.to_slice COPY_GROUP_LOCAL_COORDINATE_GROUPS) from by change coordinate.val<_ ; rw [hlen]; exact h,ite_true,
        array_index_at COPY_GROUP_LOCAL_COORDINATE_GROUPS coordinate (by scalar_tac),
        array_index_at COPY_GROUP_LOCAL_COORDINATE_LOCALS coordinate (by scalar_tac),eg,el,semB_index_byte_cast]
      have hr := congrArg (fun r : Result SemBGroupTable => r >>= fun b =>
        .ok (ControlFlow.cont (b,next) : ControlFlow (SemBGroupTable × Usize) SemBGroupTable)) ha1
      simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok] at hr
      convert hr using 1 <;> rfl
    refine ⟨out,?_,eout⟩
    unfold build_group_local_coordinates_loop
    rw [loop.eq_1]
    simp only [step,bind_ok]
    exact ho
  · have e : coordinate.val=30 := by omega
    refine ⟨a,?_,by simpa only [e] using ha⟩
    unfold build_group_local_coordinates_loop
    rw [loop.eq_1]
    simp only [build_group_local_coordinates_loop.body,lift,bind_ok,
      show ¬coordinate<Slice.len (Array.to_slice COPY_GROUP_LOCAL_COORDINATE_GROUPS) from by change ¬coordinate.val<_ ; rw [hlen]; exact h,ite_false]
termination_by 30-coordinate.val
decreasing_by rw [en]; omega

/-- Complete emitted sparse group-coordinate table, including sentinel cells. -/
theorem SemBFact_copy_group_coordinates :
    ∃ out, COPY_GROUP_LOCAL_COORDINATES=.ok out ∧ SemBGroupPrefix out 30 := by
  let initial := Array.repeat 4#usize (Array.repeat 16#usize core.num.U8.MAX)
  have hi : SemBGroupPrefix initial 0 := by
    intro g l
    simp only [semBGroupCell,initial,semB_repeat_at,semB_key_prefix_zero]
  obtain ⟨out,ho,eout⟩ := semB_group_build_loop initial 0#usize (by scalar_tac) hi
  refine ⟨out,?_,eout⟩
  simpa only [COPY_GROUP_LOCAL_COORDINATES,build_group_local_coordinates,initial] using ho

#check SemBFact_copy_group_coordinates
#print axioms SemBFact_copy_group_coordinates

#check semB_group_build_loop
#print axioms semB_group_build_loop
end AspisRefine.Semantic
