import R2LAttemptCQueryInit

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A symbolic bounded source loop. Effects belong to the exact update action;
the index observation and successor have a separately supplied progress law. -/
def indexedStep {A I : Type} (limit : Nat) (value : I → Nat) (next : I → I)
    (action : A → I → Result A) (state : A) (i : I) : Result (ControlFlow (A × I) A) :=
  if value i < limit then do
    let state1 ← action state i
    ok (.cont (state1, next i))
  else ok (.done state)

def indexedLoop {A I : Type} (limit : Nat) (value : I → Nat) (next : I → I)
    (action : A → I → Result A) (state : A) (i : I) : Result A :=
  loop (fun (s, j) => indexedStep limit value next action s j) (state, i)

def indexedModel {A I : Type} (limit : Nat) (value : I → Nat) (next : I → I)
    (action : A → I → Result A) : Nat → A → I → Result A
  | 0, state, _ => ok state
  | fuel+1, state, i =>
    if value i < limit then do
      let state1 ← action state i
      indexedModel limit value next action fuel state1 (next i)
    else ok state

theorem indexed_loop_step {A I : Type} (limit : Nat) (value : I → Nat) (next : I → I)
    (action : A → I → Result A) (state : A) (i : I) :
    indexedLoop limit value next action state i =
      if value i < limit then do
        let state1 ← action state i
        indexedLoop limit value next action state1 (next i)
      else ok state := by
  unfold indexedLoop
  rw [loop.eq_1]
  dsimp! only
  simp only [indexedStep]
  split
  · simp only [Std.bind_assoc, bind_ok]
  · simp only [bind_ok]

theorem indexed_loop_fuel {A I : Type} (limit : Nat) (value : I → Nat) (next : I → I)
    (action : A → I → Result A)
    (progress : ∀ i, value i < limit → value (next i) = value i + 1)
    (fuel : Nat) (state : A) (i : I) (budget : limit ≤ value i + fuel) :
    indexedLoop limit value next action state i =
      indexedModel limit value next action fuel state i := by
  induction fuel generalizing state i with
  | zero =>
    rw [indexed_loop_step]
    simp only [indexedModel, show ¬ value i < limit from by omega, ite_false]
  | succ fuel ih =>
    rw [indexed_loop_step, indexedModel]
    by_cases entered : value i < limit
    · simp only [entered, ite_true]
      apply congrArg (fun f => action state i >>= f)
      funext state1
      apply ih
      rw [progress i entered]
      omega
    · simp only [entered, ite_false]

theorem indexed_loop_spec {A I : Type} (limit : Nat) (value : I → Nat) (next : I → I)
    (action : A → I → Result A)
    (progress : ∀ i, value i < limit → value (next i) = value i + 1)
    (state : A) (i : I) :
    indexedLoop limit value next action state i =
      indexedModel limit value next action (limit-value i) state i := by
  exact indexed_loop_fuel limit value next action progress _ state i (by omega)

theorem indexed_usize_progress (platform : I1.PlatformWord64) (limit : Nat)
    (small : limit ≤ 65535) (i : Usize) (entered : i.val < limit) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  simpa only [show (1#usize).val = 1 from rfl] using
    I2.wrap_add_small platform i 1#usize (by change i.val + 1 < 65536; omega)

#print axioms indexed_loop_step
#print axioms indexed_loop_fuel
#print axioms indexed_loop_spec
#print axioms indexed_usize_progress
end PTOP.R2L.C
end
