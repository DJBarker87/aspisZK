import R2LAttemptCWeightWrite

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A finite ascending traversal with a source state-dependent early stop. -/
def stoppedStep {A : Type} (limit : Usize) (keep : A → Bool)
    (action : A → Usize → Result A) (state : A) (i : Usize) :
    Result (ControlFlow (A × Usize) A) :=
  if i < limit ∧ keep state = true then do
    let changed ← action state i
    ok (.cont (changed,Usize.wrapping_add i 1#usize))
  else ok (.done state)

def stoppedModel {A : Type} (limit : Usize) (keep : A → Bool)
    (action : A → Usize → Result A) : Nat → A → Usize → Result A
  | 0,state,_ => ok state
  | fuel+1,state,i =>
    if i < limit ∧ keep state = true then do
      let changed ← action state i
      stoppedModel limit keep action fuel changed (Usize.wrapping_add i 1#usize)
    else ok state

def stoppedLoop {A : Type} (limit : Usize) (keep : A → Bool)
    (action : A → Usize → Result A) (state : A) (i : Usize) : Result A :=
  loop (fun (s,k) => stoppedStep limit keep action s k) (state,i)

theorem stopped_loop_step {A : Type} (limit : Usize) (keep : A → Bool)
    (action : A → Usize → Result A) (state : A) (i : Usize) :
    stoppedLoop limit keep action state i =
      if i < limit ∧ keep state = true then do
        let changed ← action state i
        stoppedLoop limit keep action changed (Usize.wrapping_add i 1#usize)
      else ok state := by
  unfold stoppedLoop
  rw [loop.eq_1]
  dsimp! only
  simp only [stoppedStep]
  split
  · simp only [Std.bind_assoc,bind_ok]
  · simp only [bind_ok]

theorem stopped_loop_fuel {A : Type} (limit : Usize) (keep : A → Bool)
    (action : A → Usize → Result A) (fuel : Nat) (state : A) (i : Usize)
    (budget : limit.val ≤ i.val+fuel) :
    stoppedLoop limit keep action state i = stoppedModel limit keep action fuel state i := by
  induction fuel generalizing state i with
  | zero =>
    rw [stopped_loop_step]
    have stop : ¬i<limit := by change ¬i.val<limit.val;omega
    simp only [stop,false_and,ite_false,stoppedModel]
  | succ fuel ih =>
    rw [stopped_loop_step,stoppedModel]
    by_cases run : i<limit ∧ keep state=true
    · simp only [run,ite_true]
      apply congrArg (fun f => action state i >>= f)
      funext changed
      apply ih
      rw [usize_successor_below i limit run.1]
      omega
    · simp only [run,ite_false]

theorem stopped_loop_spec {A : Type} (limit : Usize) (keep : A → Bool)
    (action : A → Usize → Result A) (state : A) (i : Usize) :
    stoppedLoop limit keep action state i =
      stoppedModel limit keep action (limit.val-i.val) state i := by
  exact stopped_loop_fuel limit keep action _ state i (by omega)

#print axioms stopped_loop_step
#print axioms stopped_loop_fuel
#print axioms stopped_loop_spec
end PTOP.R2L.C
end
