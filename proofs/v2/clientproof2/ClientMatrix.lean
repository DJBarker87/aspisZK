import ClientCells
import Calculations
import ClientHooks
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open V2.Funds.BoundedCollision
open Funds5P.InitState (array_index_usize_eq)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

abbrev Table (n : Usize) := Array Col n
def Fits {n : Usize} (a : Table n) :=
  ∀ v ∈ a.val, v.val.length = 1024 ∧ Clean v.val
def Good (t : CTrace) := Fits t.state ∧ Fits t.aux

theorem columns (t : CTrace) (h : Good t) : Runtime.Columns t := by
  intro c
  unfold clientColumn
  split
  · exact h.1 _ (List.getElem_mem _)
  exact h.2 _ (List.getElem_mem _)

theorem init : ∃ t, Trace24.zero = .ok t ∧ Good t := by
  obtain ⟨t,ht,h⟩ := V2.ClientProof.zero
  have initial : ∀ v ∈ t.state.val ++ t.aux.val, v.val.length = 1024 ∧ Clean v.val := by
    intro v hv
    rw [h v hv]
    refine ⟨List.length_replicate,?_⟩
    intro x hx
    have e : x = 0#u32 := (List.mem_replicate.mp hx).2
    rw [e]; decide
  exact ⟨t,ht,fun v hv => initial v (List.mem_append_left _ hv),
    fun v hv => initial v (List.mem_append_right _ hv)⟩

theorem pick {α : Type} {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    ∃ v, Array.index_usize a i = .ok v ∧ v ∈ a.val := by
  have lt : i.val < a.val.length := by rw [a.property]; exact h
  exact ⟨_,array_index_usize_eq _ _ _ (List.getElem?_eq_getElem lt),List.getElem_mem lt⟩

theorem put {n : Usize} (a : Table n) (i j : Usize) (x : U32)
    (ha : Fits a) (hi : i.val < n.val) (hj : j.val < 1024) (hx : x.val < P24) :
    ∃ v old, Array.index_mut_usize a i = .ok (v,a.set i) ∧
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v j =
        .ok (old,v.set j) ∧ Fits (a.set i (v.set j x)) ∧
      (a.set i (v.set j x)).val.map (fun w => w.val) =
        (a.val.map (fun w => w.val)).set i.val (v.val.set j.val x) := by
  obtain ⟨v,hv,mem⟩ := pick a i hi
  obtain ⟨len,clean⟩ := ha v mem
  have lt : j.val < v.val.length := by omega
  refine ⟨v,v.val[j.val],?_,?_,?_,?_⟩
  · simp only [Array.index_mut_usize,hv,bind_tc_ok]
  · simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,List.getElem?_eq_getElem lt]
  · intro w hw
    rw [Array.set_val_eq] at hw
    rcases List.mem_or_eq_of_mem_set hw with h|e
    · exact ha _ h
    subst w
    rw [alloc.vec.Vec.set_val_eq]
    refine ⟨by rw [List.length_set,len],?_⟩
    intro u hu
    rcases List.mem_or_eq_of_mem_set hu with h|e
    · exact clean _ h
    rwa [e]
  rw [Array.set_val_eq,List.map_set,alloc.vec.Vec.set_val_eq]

theorem occupied (t : CTrace) (b : U32) (slot : Bool) (ht : Good t) (hb : b.val < P24) :
    ∃ t', write_input_occupancy_24 t b slot = .ok t' ∧ Good t' := by
  obtain ⟨v,_,hv,mv,fit,_⟩ := put t.state 0#usize 1017#usize b ht.1 (by decide) (by decide) hb
  have ok : (core.convert.num.FromU32Bool.from slot).val < P24 := by
    cases slot <;> with_unfolding_all decide
  obtain ⟨w,_,hw,mw,fit',_⟩ := put _ 1#usize 1017#usize _ fit (by decide) (by decide) ok
  simp only [write_input_occupancy_24,hv,mv,bind_ok,uncurry,occupancyRow,lift,hw,mw]
  exact ⟨_,rfl,fit',ht.2⟩

#print axioms columns
#print axioms init
#print axioms put
#print axioms occupied
end V2.ClientProof.Matrix
