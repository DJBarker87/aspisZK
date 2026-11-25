import ComposeInterface14m
import CausalActualRecovery10

/-! Examples of the single attempt-transfer lemma, plus the retry induction
that cannot be obtained by selecting one padding for an entire old call.
No arithmetic correctness, coverage or specification completeness is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open PVSim.Prelude
attribute [local instance] Classical.propDecidable

theorem actual_attempt_no_missingData14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    (eval H (attemptCode14m s padding k store)).2.outcome ≠
      .privateCheckFailed .missingData := by
  apply attempt_transfer14m H s padding k store
    (fun r => r.2.outcome ≠ .privateCheckFailed .missingData)
  intro p
  exact actual_attempt_no_missingData10 H {s with padding := p} k store

theorem attemptCode_slots14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    (eval H (attemptCode14m s padding k store)).1.length ≤ N_attempt := by
  apply attempt_transfer14m H s padding k store (fun r => r.1.length ≤ N_attempt)
  intro p
  exact attemptCode_slots ..

theorem attemptAnswers_slots14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    (attemptAnswers14m H s padding k store).1.length ≤ N_attempt := by
  rw [← attemptCode_eval14m]
  exact attemptCode_slots14m ..

theorem callAnswers_slots14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (fuel k : Nat) (store : Store) :
    (callAnswers14m H s padding fuel k store).1.length ≤ fuel*N_attempt := by
  induction fuel generalizing k store with
  | zero => simp [callAnswers14m]
  | succ n ih =>
      have ha := attemptAnswers_slots14m H s padding k store
      have ht := ih (k+1) (attemptAnswers14m H s padding k store).2.store
      simp only [callAnswers14m]
      split
      · simp only [List.length_append]
        calc
          _ ≤ N_attempt + n*N_attempt := Nat.add_le_add ha ht
          _ = (n+1)*N_attempt := by simp [Nat.add_mul,Nat.add_comm]
      · calc
          _ ≤ N_attempt := ha
          _ ≤ (n+1)*N_attempt := by simp [Nat.add_mul]

theorem honestCallGuarded_slots14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (store : Store) :
    (eval H (honestCallGuarded14m s padding store)).1.length ≤ N_call := by
  rw [honestCallGuarded_eval14m]
  split
  · exact callAnswers_slots14m H s padding 8 0 store
  · simp

theorem callAnswers_sequence14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (fuel k : Nat) (store : Store) :
    AttemptSequence7 k (callAnswers14m H s padding fuel k store).2.attempts := by
  induction fuel generalizing k store with
  | zero => exact .nil k
  | succ n ih =>
      simp only [callAnswers14m]
      split
      · rename_i why he
        exact .refusal k _ _ why he _ (ih _ _)
      · rename_i he
        exact .last k _ _ (by intro why h; exact he why h)

#print axioms actual_attempt_no_missingData14m
#print axioms attemptCode_slots14m
#print axioms attemptAnswers_slots14m
#print axioms callAnswers_slots14m
#print axioms honestCallGuarded_slots14m
#print axioms callAnswers_sequence14m
end PVSim.Causal
end
