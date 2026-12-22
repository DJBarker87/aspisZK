import AspisV2Client.Funs
noncomputable section
namespace V2.ClientProof.Decoding
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

abbrev Out := alloc.vec.Vec U8
-- Specialise Prover4Base.vec_extend_u8 to the four bytes of one lane.
theorem lane (buf : Out) (x : U32) (room : buf.val.length + 4 ≤ 131072) :
    ∃ b, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 buf (core.num.U32.to_le_bytes x).to_slice =
      .ok b ∧ b.val.length = buf.val.length + 4 := by
  let s := (core.num.U32.to_le_bytes x).to_slice
  have len : s.val.length = 4 := by
    simp only [s,Array.to_slice,Slice.from_val,Array.property,UScalar.ofNatCore_val_eq]
  have hle : buf.length + s.length ≤ Usize.max := by
    change buf.val.length + s.val.length ≤ Usize.max
    have big : 131072 ≤ Usize.max := by scalar_tac
    omega
  have hcl : List.clone core.clone.CloneU8.clone s.val = Result.ok ⟨s.val, rfl⟩ := by
    unfold List.clone
    clear hle len
    induction s.val with
    | nil => rfl
    | cons y ys ih =>
      unfold List.mapM_with_length
      rw [ih,bind_tc_ok]
      dsimp only
      rw [show liftFun1 core.clone.impls.CloneU8.clone y = Result.ok y from rfl, bind_tc_ok]
      rfl
  refine ⟨alloc.vec.Vec.from (buf.val ++ s.val) (by rw [List.length_append]; exact hle), ?_, ?_⟩
  · unfold alloc.vec.Vec.extend_from_slice
    rw [dite_eq_left hle,hcl,bind_tc_ok]
  · simp only [alloc.vec.Vec.from_val,List.length_append,len]

theorem writeList (xs : List U32) (buf : Out)
    (room : buf.val.length + xs.length * 4 ≤ 131072) :
    ∃ b, write_m31x4_le_loop xs buf = .ok b ∧
      b.val.length = buf.val.length + xs.length*4 := by
  induction xs generalizing buf with
  | nil =>
    unfold write_m31x4_le_loop
    rw [loop.eq_1]
    simp only [write_m31x4_le_loop.body,core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      uncurry,bind_ok]
    exact ⟨buf,rfl,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨v,hv,e⟩ := lane buf x (by omega)
    obtain ⟨b,hb,f⟩ := ih v (by omega)
    unfold write_m31x4_le_loop at hb ⊢
    rw [loop.eq_1]
    simp only [write_m31x4_le_loop.body,core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      uncurry,bind_ok,lift,hv,List.length_cons]
    simp only [write_m31x4_le_loop.body,core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
      lift,bind_ok] at hb
    exact ⟨b,hb,by omega⟩

theorem write (x : M31x4) (buf : Out) (room : buf.val.length + 16 ≤ 131072) :
    ∃ b, write_m31x4_le x buf = .ok b ∧ b.val.length = buf.val.length + 16 := by
  have n : x.val.length = 4 := x.property
  obtain ⟨b,hb,e⟩ := writeList x.val buf (by rw [n]; exact room)
  rw [n] at e
  refine ⟨b,?_,e⟩
  unfold write_m31x4_le M31x4.to_array Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  simp only [core.array.iter.IntoIter,bind_ok]
  exact hb

#print axioms write
end V2.ClientProof.Decoding
