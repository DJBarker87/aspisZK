import AspisPaymentFrontierStep

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open aspis_statement.pool_v1.pair_terminal

def frontierAt (a : Array (Array U32 8#usize) 20#usize) (i : Fin 20) : Array U32 8#usize :=
  a.val[i.val]'(by have := a.property; scalar_tac)

def frontierImage (a : Array (Array U32 8#usize) 20#usize) (bytes : Array U8 688#usize) :
    Array U8 688#usize :=
  let bytes := frontierPut bytes 0 (frontierAt a 0)
  let bytes := frontierPut bytes 1 (frontierAt a 1)
  let bytes := frontierPut bytes 2 (frontierAt a 2)
  let bytes := frontierPut bytes 3 (frontierAt a 3)
  let bytes := frontierPut bytes 4 (frontierAt a 4)
  let bytes := frontierPut bytes 5 (frontierAt a 5)
  let bytes := frontierPut bytes 6 (frontierAt a 6)
  let bytes := frontierPut bytes 7 (frontierAt a 7)
  let bytes := frontierPut bytes 8 (frontierAt a 8)
  let bytes := frontierPut bytes 9 (frontierAt a 9)
  let bytes := frontierPut bytes 10 (frontierAt a 10)
  let bytes := frontierPut bytes 11 (frontierAt a 11)
  let bytes := frontierPut bytes 12 (frontierAt a 12)
  let bytes := frontierPut bytes 13 (frontierAt a 13)
  let bytes := frontierPut bytes 14 (frontierAt a 14)
  let bytes := frontierPut bytes 15 (frontierAt a 15)
  let bytes := frontierPut bytes 16 (frontierAt a 16)
  let bytes := frontierPut bytes 17 (frontierAt a 17)
  let bytes := frontierPut bytes 18 (frontierAt a 18)
  let bytes := frontierPut bytes 19 (frontierAt a 19)
  bytes

/-- Twenty bounded steps, each using the symbolic single-step theorem. -/
theorem frontier_encode_image (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) :
    encode_pool_v1_pair_verified_afterstate_v1_loop (frontierIter a 0#usize) bytes =
      .ok (frontierImage a bytes) := by
  unfold encode_pool_v1_pair_verified_afterstate_v1_loop
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 0#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 0#usize 1#usize 1#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 1#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 1#usize 1#usize 2#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 2#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 2#usize 1#usize 3#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 3#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 3#usize 1#usize 4#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 4#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 4#usize 1#usize 5#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 5#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 5#usize 1#usize 6#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 6#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 6#usize 1#usize 7#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 7#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 7#usize 1#usize 8#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 8#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 8#usize 1#usize 9#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 9#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 9#usize 1#usize 10#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 10#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 10#usize 1#usize 11#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 11#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 11#usize 1#usize 12#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 12#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 12#usize 1#usize 13#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 13#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 13#usize 1#usize 14#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 14#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 14#usize 1#usize 15#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 15#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 15#usize 1#usize 16#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 16#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 16#usize 1#usize 17#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 17#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 17#usize 1#usize 18#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 18#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 18#usize 1#usize 19#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  rw [frontier_encode_step _ _ 19#usize (by scalar_tac)]
  simp only [Aeneas.Std.bind_ok]
  rw [usize_add_eq 19#usize 1#usize 20#usize (by scalar_tac)]
  rw [loop.eq_1]
  dsimp only
  have hl : a.val.length = 20 := by have := a.property; scalar_tac
  simp [encode_pool_v1_pair_verified_afterstate_v1_loop.body,frontierIter,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next,Array.to_slice,Slice.len,Slice.length,hl,
    frontierImage,frontierAt]

#print axioms frontier_encode_image
end AspisRefine.Payment.Codecs
