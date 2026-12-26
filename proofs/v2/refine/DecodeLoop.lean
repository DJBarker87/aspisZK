import DecodeBody
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_verify
open alloc.vec

theorem vec_step (out : Vec Quintic) (i : Usize) (hi : i.val < out.val.length) (v : Quintic) :
    (out.set i v).val.take (i.val+1) = out.val.take i.val ++ [v] := by
  rw [Vec.set_val_eq,List.take_succ_eq_append_getElem (by simpa using hi)]
  simp [List.take_set]
  exact List.set_eq_of_length_le (by simp)

theorem decode_loop (xs : List (Slice U8)) (rem : Slice U8)
    (i : Usize) (out : Vec Quintic) (bad : U32)
    (cnt : out.val.length = i.val + xs.length) (size : ∀ b ∈ xs, b.val.length = 20) :
    ∃ v m, decode_f_slice_loop (enumChunks xs rem i) out bad = Result.ok (v,m) ∧
      v.val = out.val.take i.val ++ xs.map unpack ∧
      (clear31 m ↔ clear31 bad ∧ ∀ b ∈ xs, CanonF (unpack b)) := by
  induction xs generalizing i out bad with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at cnt
    refine ⟨out,bad,?_,by simp [← cnt],by simp⟩
    unfold decode_f_slice_loop
    rw [loop]
    have stop : decode_f_slice_loop.body (enumChunks [] rem i) out bad =
        Result.ok (ControlFlow.done (out,bad)) := by
      simp only [decode_f_slice_loop.body,enumChunks,core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorChunksExact.next,Aeneas.Std.uncurry,bind_ok]
    simp only [stop,bind_ok]
  | cons b xs ih =>
    rw [List.length_cons] at cnt
    have hi : i.val < out.val.length := by omega
    let j := Usize.wrapping_add i 1#usize
    have bound : out.val.length < UScalar.size .Usize := UScalar.hSize (Slice.len out.slice)
    have hj : j.val = i.val+1 := by
      rw [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
    have body := decode_body b xs rem i j out bad (size b (by simp)) hi hj
    obtain ⟨v,m,run,eq,ok⟩ := ih j (out.set i (unpack b)) (bad ||| flagF (unpack b))
      (by rw [Vec.set_val_eq,List.length_set]; omega) (fun c h => size c (by simp [h]))
    refine ⟨v,m,?_,?_,?_⟩
    · unfold decode_f_slice_loop at run ⊢
      rw [loop]
      simp only [body,bind_ok]
      exact run
    · rw [eq,hj,vec_step out i hi,List.append_assoc]; rfl
    · simp [ok,clear_or,clear_five,and_assoc]

#print axioms vec_step
#print axioms decode_loop
end
end V2.Refine
