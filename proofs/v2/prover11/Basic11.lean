import MerkleTreeRefine

namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open core.iter.range core.ops.range alloc.vec aspis_statement.pool_v1.pair_tree_profile
noncomputable section
set_option maxRecDepth 4096

/-- Evaluate a bounded prefix, keeping the original continuation on exhaustion. -/
def steps {α β : Type} (body : α → Result (ControlFlow α β)) : ℕ → α → Result β
  | 0, x => loop body x
  | n+1, x => do
    let v ← body x
    match v with
    | .cont y => steps body n y
    | .done z => Result.ok z

theorem loop_eq {α β : Type} (n : ℕ) (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = steps body n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [steps,loop]
    congr 1
    funext v
    cases v with
    | cont y => exact ih y
    | done => rfl

def small (n : ℕ) (h : n ≤ 2^31) : Usize := UScalar.ofNatCore n (usize_lt_pow_w n h)

def plus (x y : Usize) : Usize :=
  if h : x.val + y.val ≤ 2^31 then small _ h else x.wrapping_add y

def times (x y : Usize) : Usize :=
  if h : x.val * y.val ≤ 2^31 then small _ h else x.wrapping_mul y

def minus (x y : Usize) : Usize :=
  if _h : y.val ≤ x.val then
    UScalar.ofNatCore (x.val - y.val) (lt_of_le_of_lt (Nat.sub_le _ _) x.hBounds)
  else x.wrapping_sub y

def widen (x : U16) : Usize := small x.val (by have : x.val < 65536 := x.hBounds; omega)

theorem add_eq (x y : Usize) : x.wrapping_add y = plus x y := by
  unfold plus
  split
  · apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_w _ ‹_›)
  · rfl

theorem mul_eq (x y : Usize) : x.wrapping_mul y = times x y := by
  unfold times
  split
  · apply UScalar.val_eq_imp
    rw [Usize.wrapping_mul_val_eq,UScalar.size_def]
    exact Nat.mod_eq_of_lt (usize_lt_pow_w _ ‹_›)
  · rfl

theorem sub_eq (x y : Usize) : x.wrapping_sub y = minus x y := by
  unfold minus
  split
  · apply UScalar.val_eq_imp
    rw [Usize.wrapping_sub_val_eq,UScalar.size_def]
    have hx := x.hBounds
    rw [show x.val + (2^UScalarTy.Usize.numBits - y.val) =
      x.val - y.val + 2^UScalarTy.Usize.numBits by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · rfl

theorem widen_eq (x : U16) : core.convert.num.FromUsizeU16.from x = widen x := by
  apply UScalar.val_eq_imp
  exact core.convert.num.FromUsizeU16.from_val_eq x

def next (r : Range Usize) : Result (Option Usize × Range Usize) :=
  if r.start.val < r.end.val then .ok (some r.start, ⟨plus r.start 1#usize,r.end⟩)
  else .ok (none,r)

theorem next_eq (r : Range Usize) : IteratorRange.next StepUsize r = next r := by
  unfold next IteratorRange.next StepUsize UScalarStep core.cmp.PartialOrdUsize core.clone.CloneUsize
  dsimp only
  simp only [liftFun2,core.cmp.impls.PartialOrdUsize.lt,bind_ok,liftFun1,
    core.clone.impls.CloneUsize.clone,decide_eq_true_eq]
  split
  · have he := r.end.hBounds
    have bound : r.start.val + 1 ≤ UScalar.max .Usize := by
      rw [UScalar.max]; omega
    unfold UScalarStep.forward_checked
    rw [dite_eq_left (show r.start.val + (1#usize).val ≤ _ from bound), bind_ok,← add_eq]
    dsimp only
    congr 3
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,UScalar.size_def,Nat.mod_eq_of_lt (by change r.start.val + 1 < _; omega)]
    rfl
  · rfl

#print axioms loop_eq
#print axioms next_eq
end
end V2.Prover11
