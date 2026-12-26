import Output

noncomputable section
namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover aspis_core.field
open V2.ClientProof.Interval (inc number more ended returned)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 350000

theorem pushed (v w : alloc.vec.Vec CM31) (x : CM31)
    (h : v.push x = .ok w) : w.val.length = v.val.length + 1 := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp [alloc.vec.Vec.from_val]
  simp at h

theorem points (n : Nat) (g : CM31) (i top : Usize) (v w : alloc.vec.Vec CM31)
    (left : i.val + n = top.val)
    (h : SharedLoPoints.new_loop ⟨i,top⟩ g v = .ok w) :
    w.val.length = v.val.length + n := by
  induction n generalizing i v with
  | zero =>
    have eq := UScalar.val_eq_imp i top (by omega)
    subst i
    unfold SharedLoPoints.new_loop at h
    rw [loop.eq_1] at h
    simp only [SharedLoPoints.new_loop.body,ended,uncurry,bind_ok,Result.ok.injEq] at h
    subst w
    rfl
  | succ n ih =>
    have lt : i.val < top.val := by omega
    unfold SharedLoPoints.new_loop at h
    rw [loop.eq_1] at h
    simp only [SharedLoPoints.new_loop.body,more i top lt,uncurry,bind_ok,lift,Std.bind_assoc] at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨u,add,h⟩ := returned h
    have len := pushed _ _ _ add
    have step := number i top lt
    simp only [SharedLoPoints.new_loop,SharedLoPoints.new_loop.body,lift,bind_ok] at ih
    rw [ih (inc i) u (by omega) h,len]
    omega

theorem sharedSize (n : Usize) (t : SharedLoPoints)
    (h : SharedLoPoints.new n = .ok (.Ok t)) :
    t.len = n ∧ t.lo_pts.val.length = n.val := by
  unfold SharedLoPoints.new at h
  obtain ⟨g,_,h⟩ := returned h
  obtain ⟨v,run,h⟩ := returned h
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  have length := points n.val g 0#usize n _ v (Nat.zero_add _) run
  exact ⟨rfl, length.trans (Nat.zero_add _)⟩

#print axioms sharedSize
end V2.ClientProof.Workspace
