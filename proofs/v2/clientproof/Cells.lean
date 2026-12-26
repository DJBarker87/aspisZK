import Bridge
import Digest
namespace V2.ClientProof
open Aeneas Aeneas.Std Aeneas.Data.Coinductive AspisV2Client
open aspis_statement.pool_v1.f5w24_trace
open V2.Funds5P.InitState (array_index_usize_eq)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

theorem readColumn (t : CTrace) (i : Usize) :
    (trace t).base_column_array i = t.base_column_array i := by
  with_unfolding_all rfl

abbrev Col := alloc.vec.Vec U32
private theorem fromSpec {α : Type} {x : Result α} {P : α → Prop} (h : WP.spec x P) :
    ∃ v, x = .ok v ∧ P v := by
  cases x with
  | div => simp at h
  | vis => simp at h
  | ret v => exact ⟨v,rfl,(WP.spec_ok _).mp h⟩

theorem zero :
    ∃ t : CTrace, Trace24.zero = .ok t ∧
      ∀ v ∈ t.state.val ++ t.aux.val, v.val = List.replicate 1024 0#u32 := by
  obtain ⟨v,hv,content,_⟩ := fromSpec (alloc.vec.from_elem_spec
    aspis_core.field.M31.Insts.CoreCloneClone aspis_core.field.M31.ZERO TRACE_ROWS_24 (by rfl))
  unfold Trace24.zero
  rw [hv,bind_ok]
  refine ⟨_,rfl,?_⟩
  unfold TRACE_ROWS_24 aspis_core.field.M31.ZERO at content
  intro w hw
  have same : w = v := by simpa [Array.make] using hw
  exact same.symm ▸ content

theorem occupancyRow : INPUT_OCCUPANCY_ROW_24 = .ok 1017#usize := by
  obtain ⟨x,hx,n⟩ := fromSpec (UScalar.mul_spec (x := 63#usize) (y := 16#usize) (by scalar_tac))
  obtain ⟨y,hy,m⟩ := fromSpec (UScalar.add_spec (x := x) (y := 9#usize) (by scalar_tac))
  unfold INPUT_OCCUPANCY_ROW_24
  rw [hx,bind_ok,hy]
  exact congrArg Result.ok (UScalar.val_eq_imp y _ (by rw [m,n]; rfl))

private theorem mutable (v : Col) (len : v.val.length = 1024) :
    ∃ old, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v 1017#usize =
      .ok (old,alloc.vec.Vec.set v 1017#usize) := by
  have lt : 1017 < v.val.length := by omega
  refine ⟨v.val[1017],?_⟩
  simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,List.getElem?_eq_getElem lt]

theorem occupancy (t : CTrace) (occupied : U32) (slot : Bool)
    (u v : Col) (hu : t.state.val[0]? = some u) (hv : t.state.val[1]? = some v)
    (lu : u.val.length = 1024) (lv : v.val.length = 1024) :
    ∃ t' : CTrace, write_input_occupancy_24 t occupied slot = .ok t' ∧ t'.aux = t.aux ∧
      ∃ u' v' : Col, t'.state.val = (t.state.val.set 0 u').set 1 v' ∧
        u'.val = u.val.set 1017 occupied ∧
        v'.val = v.val.set 1017 (if slot then 1#u32 else 0#u32) := by
  obtain ⟨_,a⟩ := mutable u lu
  obtain ⟨_,b⟩ := mutable v lv
  have second (x : Col) : Array.index_usize (t.state.set 0#usize x) 1#usize = .ok v := by
    apply array_index_usize_eq
    simp only [Array.set_val_eq,List.getElem?_set,UScalar.ofNatCore_val_eq]
    simpa using hv
  unfold write_input_occupancy_24
  simp only [Array.index_mut_usize,array_index_usize_eq t.state 0#usize u hu,bind_tc_ok,
    bind_ok,uncurry,occupancyRow,a,lift,second,b]
  refine ⟨_,rfl,rfl,u.set 1017#usize occupied,v.set 1017#usize (core.convert.num.FromU32Bool.from slot),?_,?_,?_⟩
  · simp only [Array.set_val_eq]; rfl
  · rw [alloc.vec.Vec.set_val_eq]; rfl
  · rw [alloc.vec.Vec.set_val_eq]
    cases slot <;> with_unfolding_all rfl

#print axioms readColumn
#print axioms zero
#print axioms occupancy
end V2.ClientProof
