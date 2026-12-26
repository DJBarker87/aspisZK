import compose5.Cpi
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2 AspisV2.r1_pool_adapter_w24
open AspisV2.aspis_statement.pool_v1.f5w24_types
open V2.Funds10.Sample alloc.vec

theorem blank (n : Usize) : ∃ v : Vec U8,
    alloc.vec.from_elem core.clone.CloneU8 0#u8 n = .ok v ∧ v.val.length = n.val := by
  have copy (l : List U8) : List.clone core.clone.CloneU8.clone l = Result.ok ⟨l,rfl⟩ := by
    unfold List.clone
    rw [show core.clone.CloneU8.clone = fun x => Result.ok x from rfl]
    induction l with
    | nil => rfl
    | cons b xs ih => simp [List.mapM_with_length,ih,pure]
  unfold alloc.vec.from_elem
  simp only [copy,bind_tc_ok]
  exact ⟨_,rfl,by simp⟩

theorem write (v : Vec U8) (i j : Usize) (x : Slice U8)
    (n : i.val + x.val.length = j.val) (fits : j.val ≤ v.val.length) :
    ∃ dst back,
      Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v
        {start := i, «end» := j} = .ok (dst,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 dst x = .ok x ∧
      (back x).val.length = v.val.length ∧
      (back x).val = v.val.take i.val ++ x.val ++ v.val.drop j.val := by
  have ok : i ≤ j ∧ j.val ≤ v.slice.length := ⟨show i.val ≤ j.val by omega, fits⟩
  unfold Vec.index_mut
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.index_mut,ok.1, ok.2, and_self, ↓reduceIte, bind_tc_ok,
    Aeneas.Std.uncurry,pure]
  refine ⟨_,_,rfl,?_,?_,?_⟩
  · unfold core.slice.Slice.copy_from_slice
    apply ite_eq_left
    apply UScalar.val_eq_imp
    simp only [Slice.len_val,Slice.length,Slice.from_val,List.slice,List.length_take,
      List.length_drop]
    change j.val ≤ v.slice.val.length at fits
    omega
  · simp [Vec.val]
  · simp only [Vec.val,Slice.from_val,List.setSlice!]
    change j.val ≤ v.slice.val.length at fits
    rw [min_eq_left (by omega),List.take_length,n]
#print axioms write
end V2.Compose.Step3.Capture
