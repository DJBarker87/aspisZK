import AspisPrivacyCertificate63_69i

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The public precheck branch carries no native terminal tag or publication. -/
def guardedShape69 {C D : Type} (s : CallInputs21 C D) :
    GuardedClass21 s → Terminal21 ⊕ Option Nat := by
  unfold GuardedClass21
  split
  · exact patternShape69 0
  · exact fun _ => .inr none

/-- Pure simultaneous function/argument transport through carrier equality. -/
theorem cast_apply69 {A B R : Type} (carrier_added : A = B)
    (function_added : (A → R) = (B → R)) (f : A → R) (a : A) :
    (cast function_added f) (cast carrier_added a) = f a := by
  cases carrier_added
  rfl

theorem cast_const_apply69 {A B R : Type} (carrier_added : A = B)
    (function_added : (A → R) = (B → R)) (r : R) (a : A) :
    (cast function_added (fun _ => r)) (cast carrier_added a) = r :=
  cast_apply69 carrier_added function_added (fun _ => r) a

theorem precheck_shape69 {C D : Type} (s : CallInputs21 C D) :
    callShape69 (precheckFailure21 s) = .inr none := by
  unfold precheckFailure21
  split <;> rfl

theorem guarded_shape69 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) :
    callShape69 (eval H (honestCallGuarded21 s store)).2.outcome =
      guardedShape69 s (guardedPattern21 H s store) := by
  rw [honestCallGuarded_eval21]
  cases precheck_added : publicPrecheck21 s <;>
    simp [guardedPattern21,guardedShape69,GuardedClass21,precheck_added,
      precheck_shape69,call_shape_pattern69]
  all_goals first
    | exact (cast_const_apply69 _ _ _ ()).symm
    | exact (cast_apply69 _ _ _ _).symm

theorem native_shape_class69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) :
    callShape69 (eval (nativeHash68 s0 store x u)
      (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome =
      guardedShape69 s0 (classMap62 s0 store x u) :=
  guarded_shape69 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store

theorem callShape_terminal69 (o : CallOutcome21) (tag : Terminal21) :
    callShape69 o = .inl tag ↔ o = .terminal tag := by
  cases o <;> simp only [callShape69,Sum.inl.injEq,CallOutcome21.terminal.injEq,reduceCtorEq]

#print axioms cast_const_apply69
#print axioms cast_apply69
#print axioms precheck_shape69
#print axioms guarded_shape69
#print axioms native_shape_class69
#print axioms callShape_terminal69
end PTOP.AspisPrivacyCertificate62
