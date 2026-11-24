import AspisCheckpointPushList68

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix68
open Aeneas Aeneas.Std AspisX2

theorem checkpoint_push_eight68 {T : Type} (v : alloc.vec.Vec T)
    (a b c d e f g h : T) (bound : v.val.length + 8 ≤ Usize.max) :
    (do
      let v ← alloc.vec.Vec.push v a
      let v ← alloc.vec.Vec.push v b
      let v ← alloc.vec.Vec.push v c
      let v ← alloc.vec.Vec.push v d
      let v ← alloc.vec.Vec.push v e
      let v ← alloc.vec.Vec.push v f
      let v ← alloc.vec.Vec.push v g
      let v ← alloc.vec.Vec.push v h
      .ok v) ⦃ fun out => out.val = v.val ++ [a,b,c,d,e,f,g,h] ⦄ := by
  simpa only [pushList68, List.length_cons, List.length_nil, Nat.add_zero] using
    (checkpoint_push_list68 [a,b,c,d,e,f,g,h] v (by simpa using bound))

#print axioms checkpoint_push_eight68
end AspisRefine.BorrowFix68
end
