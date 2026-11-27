import AspisR33Experiment
import AspisV8R19.OracleFiniteSupport

/-! Model-level audit of the proposed transaction-derived oracle domain.
The prover's query-count bound does not bound the length of its oracle inputs.
No verifier source or model definition is changed here. -/
set_option autoImplicit false
namespace AspisRefine.OracleDomain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1.OraclePortStoredExperimentC4

/-- One unrestricted oracle query, followed by a fixed public output. -/
def longQuery (n : Nat) (input : Input) : Prover :=
  .ask (List.replicate n (0 : Fin 256)) (fun _ => .done input)

theorem longQuery_eval (n : Nat) (input : Input) (H : Bytes → State) :
    eval H (longQuery n input) =
      ([(List.replicate n (0 : Fin 256), H (List.replicate n (0 : Fin 256)))], input) := rfl

theorem longQuery_budget (n : Nat) (input : Input) :
    ∀ H : Bytes → State, (eval H (longQuery n input)).1.length ≤ 1 := by
  intro H
  rw [longQuery_eval]
  exact Nat.le_refl 1

/-- Even with an unchanged output and a one-query budget, every proposed
uniform length limit is exceeded. Transaction/proof output limits cannot
restrict this discarded query. -/
theorem query_length_exceeds (bound : Nat) (input : Input) :
    ∃ P : Prover,
      (∀ H : Bytes → State, (eval H P).1.length ≤ 1) ∧
      (∀ H : Bytes → State, (eval H P).2 = input) ∧
      (∀ H : Bytes → State, ∃ q a,
        (q,a) ∈ (eval H P).1 ∧ bound < q.length) := by
  refine ⟨longQuery (bound + 1) input, longQuery_budget _ _, ?_, ?_⟩
  · intro H
    rw [longQuery_eval]
  · intro H
    refine ⟨List.replicate (bound + 1) (0 : Fin 256),
      H (List.replicate (bound + 1) (0 : Fin 256)), ?_, ?_⟩
    · rw [longQuery_eval]
      exact List.mem_cons_self
    · simp only [List.length_replicate]
      exact Nat.lt_succ_self bound

/-- There is no oracle-input length bound uniform over the model's
one-query provers, even when all provers return the same fixed input. -/
theorem no_uniform_query_length_bound (input : Input) :
    ¬ ∃ bound : Nat, ∀ P : Prover,
      (∀ H : Bytes → State, (eval H P).1.length ≤ 1) →
      (∀ H : Bytes → State, (eval H P).2 = input) →
      ∀ (H : Bytes → State) (q : Bytes) (a : State),
        (q,a) ∈ (eval H P).1 → q.length ≤ bound := by
  rintro ⟨bound, hbound⟩
  obtain ⟨P, hbudget, hout, hlong⟩ := query_length_exceeds bound input
  let H : Bytes → State := fun _ _ => 0
  obtain ⟨q, a, hmem, hlen⟩ := hlong H
  exact (Nat.not_lt_of_ge (hbound P hbudget hout H q a hmem)) hlen

/-- A different, program-dependent bound exists because the answer type is
finite and `Program` is inductive. This does not give a transaction-derived
bound uniform over provers or a bound for the emitted verifier. -/
theorem program_query_length_bound {O : Type} (P : Program Bytes State O) :
    ∃ bound : Nat, ∀ (H : Bytes → State) (q : Bytes) (a : State),
      (q,a) ∈ (eval H P).1 → q.length ≤ bound := by
  classical
  induction P with
  | done out =>
      exact ⟨0, fun _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | ask input next ih =>
      let bounds : State → Nat := fun a => Classical.choose (ih a)
      refine ⟨max input.length (Finset.univ.sup bounds), ?_⟩
      intro H q a hmem
      change (q,a) ∈ (input,H input) :: (eval H (next (H input))).1 at hmem
      rcases List.mem_cons.mp hmem with heq | htail
      · have hq : q = input := congrArg Prod.fst heq
        rw [hq]
        exact Nat.le_max_left _ _
      · exact (Classical.choose_spec (ih (H input)) H q a htail).trans
          ((Finset.le_sup (f := bounds) (Finset.mem_univ (H input))).trans
            (Nat.le_max_right _ _))

/-- Exact model-only probability-space identity. The finite domain contains
every branch of the model experiment; the observable includes its complete
recorded run and private extractor coins. The fallback is arbitrary. This
statement supplies no domain bound for extra emitted-verifier queries. -/
theorem model_failure_oracle_law
    (D : AspisR1.LiteralByteProtocol.Decoder) (P : Prover) (fallback : State) :
    AspisV8R19.OracleResampling.mean
      (fun H : {q // q ∈ AspisV8R19.OracleFiniteSupport.support (AspisR33.exp D P)} → State =>
        AspisR1.RawRecordedOracleExtractionMassBin.failureMass
          (eval (AspisV8R19.OracleFiniteSupport.extend
            (AspisV8R19.OracleFiniteSupport.support (AspisR33.exp D P)) H fallback)
            (AspisR33.exp D P))) =
      lazyMean (AspisR33.exp D P) (fun _ => none)
        AspisR1.RawRecordedOracleExtractionMassBin.failureMass :=
  AspisV8R19.OracleFiniteSupport.finite_support_oracle_law
    (AspisR33.exp D P) _ (fun _ h => h) fallback _

#print axioms model_failure_oracle_law
#print axioms program_query_length_bound
#print axioms longQuery_eval
#print axioms longQuery_budget
#print axioms query_length_exceeds
#print axioms no_uniform_query_length_bound
end AspisRefine.OracleDomain
