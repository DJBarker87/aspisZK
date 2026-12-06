import ComposeCheckZeroDraws

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal
open PTOP.ComposeWidths35P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Repaired AspisRR.Fixed
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

theorem semantic_phase_address_ne (s t : State) (r : Nat) (b : Bool) :
    semanticAbsorbAddress s r 0 [] ≠ phaseInput35 t b := by
  intro he
  have h := congrArg List.length he
  cases b <;> simp only [phaseInput35,Bool.false_eq_true,ite_false,ite_true,
    semantic_length35,List.length_nil,add_zero,challengeInput,advanceInput,
    List.length_append,bytes_length,List.length_singleton] at h <;> omega

theorem first_semantic_addresses_ne (s t : State) :
    semanticAbsorbAddress s 0 0 [] ≠ semanticAbsorbAddress t 1 0 [] := by
  intro he
  have hr := semantic_row35 s t 0 1 0 0 [] [] (by omega) (by omega) he
  omega

/-- Distinct absorbed states are the only condition needed to program both
semantic triples. Row labels separate the two absorbs and phase bytes separate
the challenge/advance queries. No unproved address assumption remains. -/
theorem twoDrawAddresses_injective (x : AspisRR.Public) (s u0 s1 u1 : State)
    (hu : u0 ≠ u1) : Function.Injective (twoDrawAddresses x s u0 s1 u1) := by
  have phases (a b : Bool) : phaseInput35 u0 a ≠ phaseInput35 u1 b := by
    intro he
    exact hu (phase_key35 u0 u1 a b he).1
  have mixed (t : State) : phaseInput35 t false ≠ phaseInput35 t true := by
    intro he
    have hh := (phase_key35 t t false true he).2
    cases hh
  intro i j he
  fin_cases i <;> fin_cases j <;>
    simp only [twoDrawAddresses,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Matrix.head_cons,Matrix.tail_cons,AspisRR.Repaired.frameAddress] at he ⊢
  all_goals first
    | rfl
    | exact (first_semantic_addresses_ne _ _ he).elim
    | exact (first_semantic_addresses_ne _ _ he.symm).elim
    | exact (semantic_phase_address_ne _ _ _ false he).elim
    | exact (semantic_phase_address_ne _ _ _ true he).elim
    | exact (semantic_phase_address_ne _ _ _ false he.symm).elim
    | exact (semantic_phase_address_ne _ _ _ true he.symm).elim
    | exact (phases false false he).elim
    | exact (phases false true he).elim
    | exact (phases true false he).elim
    | exact (phases true true he).elim
    | exact (phases false false he.symm).elim
    | exact (phases false true he.symm).elim
    | exact (phases true false he.symm).elim
    | exact (phases true true he.symm).elim
    | exact (mixed _ he).elim
    | exact (mixed _ he.symm).elim

#print axioms semantic_phase_address_ne
#print axioms first_semantic_addresses_ne
#print axioms twoDrawAddresses_injective
end PTOP.ComposeCheckZero
end
