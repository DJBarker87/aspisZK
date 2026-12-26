import ExactChunks
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_verify
open alloc.vec

def enumChunks (xs : List (Slice U8)) (rem : Slice U8) (i : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8) :=
  { iter := ⟨xs,rem⟩, count := i }

theorem decode_body (b : Slice U8) (xs : List (Slice U8)) (rem : Slice U8)
    (i j : Usize) (out : Vec Quintic) (bad : U32) (h : b.val.length = 20)
    (hi : i.val < out.val.length) (hj : j.val = i.val+1) :
    decode_f_slice_loop.body (enumChunks (b::xs) rem i) out bad =
      Result.ok (ControlFlow.cont (enumChunks xs rem j,out.set i (unpack b),bad ||| flagF (unpack b))) := by
  have nxt : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorChunksExact U8) (enumChunks (b::xs) rem i) =
      Result.ok (some (i,b),enumChunks xs rem j) := by
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,enumChunks,
      core.iter.traits.iterator.IteratorChunksExact,core.slice.iter.IteratorChunksExact.next,
      bind_ok,usize_add_result i 1#usize j hj.symm]
    rfl
  have upd : Vec.index_mut_usize out i = Result.ok (out.val[i.val],out.set i) := by
    simp [Vec.index_mut_usize,Vec.index_usize,List.getElem?_eq_getElem hi]
  simp only [decode_f_slice_loop.body,nxt,Aeneas.Std.uncurry,bind_ok,bind_lift,Vec.index_mut_slice_index,upd,
    slice_at b 0#usize (by rw [h]; simp),
    slice_at b 1#usize (by rw [h]; simp),
    slice_at b 2#usize (by rw [h]; simp),
    slice_at b 3#usize (by rw [h]; simp),
    slice_at b 4#usize (by rw [h]; simp),
    slice_at b 5#usize (by rw [h]; simp),
    slice_at b 6#usize (by rw [h]; simp),
    slice_at b 7#usize (by rw [h]; simp),
    slice_at b 8#usize (by rw [h]; simp),
    slice_at b 9#usize (by rw [h]; simp),
    slice_at b 10#usize (by rw [h]; simp),
    slice_at b 11#usize (by rw [h]; simp),
    slice_at b 12#usize (by rw [h]; simp),
    slice_at b 13#usize (by rw [h]; simp),
    slice_at b 14#usize (by rw [h]; simp),
    slice_at b 15#usize (by rw [h]; simp),
    slice_at b 16#usize (by rw [h]; simp),
    slice_at b 17#usize (by rw [h]; simp),
    slice_at b 18#usize (by rw [h]; simp),
    slice_at b 19#usize (by rw [h]; simp),
    UScalar.ofNatCore_val_eq]
  rfl

#print axioms decode_body
end
end V2.Refine
