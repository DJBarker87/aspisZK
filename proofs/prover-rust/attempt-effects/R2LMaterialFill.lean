import R2LMaterialSamplePadding

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-- Shared operational append step, with both result layers and the vector
prefix on sampler error. Instantiations are attached to emitted bodies below. -/
def fillStep {A E S : Type} (sample : S → Result ((core.result.Result A E) × S))
    (count : Usize) (self : S) (values : alloc.vec.Vec A) (index : Usize) :
    Result (ControlFlow (S × alloc.vec.Vec A × Usize)
      ((core.result.Result Unit E) × S × alloc.vec.Vec A)) :=
  if index < count then do
    let (r, next) ← sample self
    match r with
    | .Err error => ok (.done (.Err error, next, values))
    | .Ok value => do
      let appended ← alloc.vec.Vec.push values value
      ok (.cont (next, appended, Usize.wrapping_add index 1#usize))
  else ok (.done (.Ok (), self, values))

def fillValues {A E S : Type} (sample : S → Result ((core.result.Result A E) × S)) :
    Nat → S → alloc.vec.Vec A → Result ((core.result.Result Unit E) × S × alloc.vec.Vec A)
  | 0, self, values => ok (.Ok (), self, values)
  | n+1, self, values => do
    let (r, next) ← sample self
    match r with
    | .Err error => ok (.Err error, next, values)
    | .Ok value => do
      let appended ← alloc.vec.Vec.push values value
      fillValues sample n next appended

def fillLoop {A E S : Type} (sample : S → Result ((core.result.Result A E) × S))
    (count : Usize) (self : S) (values : alloc.vec.Vec A) (index : Usize) :=
  loop (fun (s, v, i) => fillStep sample count s v i) (self, values, index)

/-- Generic finite-loop proof, compiled before attaching either emitted field
sampler. No contents, allocation-success, platform or sampler-success law. -/
theorem fill_loop {A E S : Type} (sample : S → Result ((core.result.Result A E) × S))
    (n : Nat) : ∀ (count index : Usize) (self : S) (values : alloc.vec.Vec A),
    index.val + n = count.val →
    fillLoop sample count self values index = fillValues sample n self values := by
  induction n with
  | zero =>
    intro count index self values hn
    have hnot : ¬index < count := by change ¬index.val < count.val; omega
    unfold fillLoop
    rw [loop]
    simp only [uncurry_apply_pair, fillStep, if_neg hnot, bind_tc_eq, bind_ok, fillValues]
  | succ n ih =>
    intro count index self values hn
    have hlt : index < count := by change index.val < count.val; omega
    have hnxt := advance_before_end index count hlt
    unfold fillLoop
    rw [loop]
    simp only [uncurry_apply_pair, fillStep, if_pos hlt, fillValues, bind_tc_eq, Aeneas.Std.bind_assoc]
    apply congrArg (fun k => Aeneas.Std.bind (sample self) k)
    funext pair
    rcases pair with ⟨r, next⟩
    simp only [uncurry_apply_pair]
    cases r with
    | Err error => simp only [bind_tc_eq, bind_ok]
    | Ok value =>
      simp only [bind_tc_eq, Aeneas.Std.bind_assoc]
      apply congrArg (fun k => Aeneas.Std.bind (alloc.vec.Vec.push values value) k)
      funext appended
      simp only [bind_tc_eq, bind_ok, uncurry_apply_pair]
      exact ih count (Usize.wrapping_add index 1#usize) next appended (by rw [hnxt]; omega)

#print axioms fill_loop
end PTOP.R2L.Material
end
