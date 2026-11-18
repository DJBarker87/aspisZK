import AspisRR103PriorKernel
import AspisRR103EarliestAttachment

/-! Deterministic query-position stopping. `stopAt` executes no answer at
its selected index. The residual program includes the ask at that index.
`IndexedPrefixDisintegration` states an exact interpreter identity, without
assuming normalized weights or a new independence contract. It is a proof
obligation, not an axiom and not a hypothesis of a coverage theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round104
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling

/-- All fields are data. The right branch contains the actual pre-answer
cache and the unexecuted residual program, including the current ask.
The left branch is a run that terminated before the selected index. -/
def stopAt {O : Type} : Nat → Program Bytes State O → Table Bytes State →
    Program Bytes State (Sum O (Table Bytes State × Program Bytes State O))
  | _, .done o, _ => .done (.inl o)
  | 0, p@(.ask _ _), t => .done (.inr (t,p))
  | i+1, .ask a next, t => .ask a (fun v => stopAt i (next v) (put t a v))

/-- Exact stopped-prefix law required before lifting a fixed-prefix scanner
bound to a random index. Both sides use the same lazy interpreter, and the
prefix's mass is retained on the right. In particular this is not a
post-selection conditional-independence assertion. -/
def IndexedPrefixDisintegration : Prop :=
  ∀ (O : Type) (i : Nat) (p : Program Bytes State O)
    (t : Table Bytes State) (score : View Bytes State O → ℚ),
    lazyMean p t score =
      lazyMean (stopAt i p t) t (fun r =>
        match r.2 with
        | .inl o => score (r.1,o)
        | .inr (u,q) => lazyMean q u (fun s => score (r.1 ++ s.1,s.2)))

/-- Deterministic-index disintegration is derived from interpreter recursion;
it requires no additional law premise beyond the existing experiment. -/
theorem indexedPrefixDisintegration : IndexedPrefixDisintegration := by
  intro O i
  induction i with
  | zero =>
      intro p t score
      cases p <;> simp only [stopAt,lazyMean,List.nil_append]
  | succ i ih =>
      intro p t score
      cases p with
      | done o => rfl
      | ask a next =>
          cases hit : t a with
          | none =>
              simp only [lazyMean,hit,stopAt]
              apply mean_congr
              intro v
              rw [ih (next v) (put t a v) (fun s => score ((a,v)::s.1,s.2))]
              apply AspisRR.Round102.lazyMean_eval_congr
              intro H
              cases (eval (complete (put t a v) H) (stopAt i (next v) (put t a v))).2 <;> rfl
          | some v =>
              simp only [lazyMean,hit,stopAt]
              rw [ih (next v) t (fun s => score ((a,v)::s.1,s.2))]
              have unchanged : put t a v = t := by
                funext b
                by_cases same : b = a
                · subst b; simp [put,hit]
                · simp [put,same]
              rw [unchanged]
              apply AspisRR.Round102.lazyMean_eval_congr
              intro H
              cases (eval (complete t H) (stopAt i (next v) t)).2 <;> rfl

#print axioms indexedPrefixDisintegration
#print axioms stopAt
#print axioms IndexedPrefixDisintegration
end AspisRR.Round104
end
