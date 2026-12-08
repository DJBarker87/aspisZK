import R2LMaterialLayoutError

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

/-- Finite checked traversal. The callback retains every outer failure/effect;
no successful access, allocation, or state contents are assumed. -/
def walk {S : Type} (step : S → Usize → Result S) : Nat → S → Usize → Result S
  | 0, state, _ => ok state
  | n+1, state, index => do
    let next ← step state index
    walk step n next (Usize.wrapping_add index 1#usize)

def walkBody {S : Type} (step : S → Usize → Result S) (count : Usize)
    (state : S) (index : Usize) : Result (ControlFlow (S × Usize) S) :=
  if index < count then do
    let next ← step state index
    ok (.cont (next, Usize.wrapping_add index 1#usize))
  else ok (.done state)

def walkLoop {S : Type} (step : S → Usize → Result S) (count : Usize)
    (state : S) (index : Usize) :=
  loop (fun (s, i) => walkBody step count s i) (state, index)

/-- Cursor plus remaining length rules out wrapping for arbitrary usize width. -/
theorem walk_loop {S : Type} (step : S → Usize → Result S) (n : Nat) :
    ∀ (count index : Usize) (state : S), index.val + n = count.val →
      walkLoop step count state index = walk step n state index := by
  induction n with
  | zero =>
    intro count index state hn
    have hnot : ¬index < count := by change ¬index.val < count.val; omega
    unfold walkLoop
    rw [loop]
    simp only [uncurry_apply_pair, walkBody, if_neg hnot, bind_tc_eq, bind_ok, walk]
  | succ n ih =>
    intro count index state hn
    have hlt : index < count := by change index.val < count.val; omega
    have hnxt := advance_before_end index count hlt
    unfold walkLoop
    rw [loop]
    simp only [uncurry_apply_pair, walkBody, if_pos hlt, walk, bind_tc_eq, Aeneas.Std.bind_assoc]
    apply congrArg (fun k => Aeneas.Std.bind (step state index) k)
    funext next
    simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
    exact ih count (Usize.wrapping_add index 1#usize) next (by rw [hnxt]; omega)

#print axioms walk_loop
end PTOP.R2L.Material
end
