import AspisRR179Interleave

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round179
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-- Resolve only the initially installed cells syntactically. The remaining
reads still use the lazy oracle, including all subsequent repeated reads.
The output reconstructs every issued read of the original program. -/
def cachedProgram {O : Type} (installed : Table Bytes State) :
    Program Bytes State O → Program Bytes State (View Bytes State O)
  | .done o => .done ([],o)
  | .ask input next =>
    match installed input with
    | some answer => bind (cachedProgram installed (next answer)) fun r =>
        .done ((input,answer)::r.1,r.2)
    | none => .ask input fun answer =>
        bind (cachedProgram installed (next answer)) fun r =>
          .done ((input,answer)::r.1,r.2)

theorem cached_program_eval {O : Type} (p : Program Bytes State O)
    (installed : Table Bytes State) (H : Bytes → State) :
    (eval H (cachedProgram installed p)).2 = eval (complete installed H) p := by
  induction p with
  | done _ => rfl
  | ask input next ih =>
    cases hit : installed input with
    | some answer =>
      simp only [cachedProgram,hit,eval_bind,eval,complete_cached installed H input answer hit,ih]
    | none =>
      simp only [cachedProgram,hit,eval_bind,eval,complete,Option.getD_none,ih]

theorem cached_program_law_at {O : Type} (p : Program Bytes State O)
    (installed current remainder : Table Bytes State)
    (extension : Round178.Extends installed current)
    (same : ∀ input, installed input = none → current input = remainder input)
    (score : View Bytes State O → ℚ) :
    lazyMean p current score =
      lazyMean (cachedProgram installed p) remainder (fun r => score r.2) := by
  induction p generalizing current remainder score with
  | done _ => rfl
  | ask input next ih =>
    cases hit : installed input with
    | some answer =>
      simp only [cachedProgram,hit,Round164.bind_done_law,lazyMean,extension input answer hit]
      exact ih answer current remainder extension same _
    | none =>
      have equal := same input hit
      cases cached : current input with
      | some answer =>
        have target : remainder input = some answer := equal.symm.trans cached
        simp only [cachedProgram,hit,lazyMean,cached,target,Round164.bind_done_law]
        exact ih answer current remainder extension same _
      | none =>
        have target : remainder input = none := equal.symm.trans cached
        simp only [cachedProgram,hit,lazyMean,cached,target,Round164.bind_done_law]
        apply mean_congr
        intro answer
        apply ih answer (put current input answer) (put remainder input answer)
        · apply Round178.extends_put installed current extension
          intro value bad
          rw [hit] at bad; cases bad
        · intro key absent
          by_cases eq : key = input
          · simp only [put,if_pos eq]
          · simpa only [put,if_neg eq] using same key absent

/-- The byte-string oracle has no finite-domain assumption here. Installed
cells are retained, and only the finite program's remainder is sampled. -/
theorem cached_program_law {O : Type} (p : Program Bytes State O)
    (installed : Table Bytes State) (score : View Bytes State O → ℚ) :
    lazyMean p installed score =
      lazyMean (cachedProgram installed p) emptyTable (fun r => score r.2) :=
  cached_program_law_at p installed installed emptyTable (fun _ _ hit => hit)
    (fun _ absent => absent) score

/-- Complete-view equality at every completion of a retained table transports
the lazy law. Both programs may contain arbitrary adaptive continuations. -/
theorem cached_eval_transport {O P : Type}
    (p : Program Bytes State O) (q : Program Bytes State P)
    (installed : Table Bytes State)
    (score : View Bytes State O → ℚ) (test : View Bytes State P → ℚ)
    (same : ∀ H, score (eval (complete installed H) p) =
      test (eval (complete installed H) q)) :
    lazyMean p installed score = lazyMean q installed test := by
  rw [cached_program_law p installed score,cached_program_law q installed test]
  apply OracleProgramLawExt.lazyMean_eq_of_eval
  intro H
  simpa only [cached_program_eval] using same H

#print axioms cached_program_eval
#print axioms cached_program_law_at
#print axioms cached_program_law
#print axioms cached_eval_transport
end AspisRR.Round179
end
