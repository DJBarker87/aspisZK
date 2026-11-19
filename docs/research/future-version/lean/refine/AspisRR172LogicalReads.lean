import AspisRR171FreshLaw

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round172
open FS FS2 AspisV8PairedCommitment AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

/-- Remove cache-hit oracle nodes, retaining the complete original view as
output. Only a first write at a logical address draws a new answer. -/
def logicalReads (t : Table I A) : Program I A O → Program I A (View I A O)
  | .done o => .done ([],o)
  | .ask input next =>
    match t input with
    | some answer => bind (logicalReads t (next answer)) fun r =>
        .done ((input,answer)::r.1,r.2)
    | none => .ask input fun answer =>
        bind (logicalReads (put t input answer) (next answer)) fun r =>
          .done ((input,answer)::r.1,r.2)

/-- Independent draws for the compressed program give exactly the original
lazy law for every complete log/output score, with no freshness restriction
and no normalization. Arbitrary repeated reads are retained in the output. -/
theorem logical_reads_law (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean p t score =
      Round171.renewalMean (logicalReads t p) (fun r => score r.2) := by
  have mapLaw {X Y : Type} (q : Program I A X) (f : X → Y)
      (s : View I A Y → ℚ) :
      Round171.renewalMean (bind q (fun x => .done (f x))) s =
        Round171.renewalMean q (fun r => s (r.1,f r.2)) := by
    induction q generalizing s with
    | done x => rfl
    | ask input next ih =>
      simp only [AspisV8R19.OracleProgramOps.bind,Round171.renewalMean]
      exact mean_congr (fun a => ih a _)
  induction p generalizing t score with
  | done o => rfl
  | ask input next ih =>
    cases hit : t input with
    | some answer =>
      simp only [logicalReads,hit,lazyMean,mapLaw]
      exact ih answer t _
    | none =>
      simp only [logicalReads,hit,lazyMean,Round171.renewalMean,mapLaw]
      exact mean_congr (fun answer => ih answer (put t input answer) _)

/-- All branches of the compressed program issue only fresh logical writes.
The reconstructed output still contains the original chronological hits. -/
theorem logical_reads_fresh (p : Program I A O) (t : Table I A) (H : I → A) :
    Round171.FreshLog t (eval H (logicalReads t p)).1 := by
  induction p generalizing t with
  | done o => trivial
  | ask input next ih =>
    cases hit : t input with
    | some answer =>
      simpa only [logicalReads,hit,eval_bind,eval,List.append_nil] using ih answer t
    | none =>
      simpa only [logicalReads,hit,eval,eval_bind,List.append_nil,Round171.FreshLog] using
        And.intro hit (ih (H input) (put t input (H input)))

/-- A hit uses the earlier answer and introduces no additional table write. -/
theorem put_hit (t : Table I A) (input : I) (answer : A)
    (hit : t input = some answer) : put t input answer = t := by
  funext key
  by_cases same : key = input
  · subst key; simp only [put,ite_true,hit]
  · simp only [put,if_neg same]

/-- Valid chronological read data, including hits, rather than an
all-reads-fresh predicate. This is a deterministic cache discipline. -/
def ReadLog : Table I A → List (I × A) → Prop
  | _, [] => True
  | t, (input,answer)::rest =>
    (t input = none ∨ t input = some answer) ∧ ReadLog (put t input answer) rest

/-- Keep just new writes in chronological order. -/
def logicalWrites : Table I A → List (I × A) → List (I × A)
  | _, [] => []
  | t, (input,answer)::rest =>
    if t input = none then (input,answer)::logicalWrites (put t input answer) rest
    else logicalWrites t rest

/-- Factoring hits leaves the final cache exactly unchanged. -/
theorem logical_writes_cache (t : Table I A) (tr : List (I × A))
    (valid : ReadLog t tr) :
    Round167.cacheWrites (logicalWrites t tr) t = Round167.cacheWrites tr t := by
  induction tr generalizing t with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨input,answer⟩
    rcases valid with ⟨fresh | hit,tail⟩
    · simp only [logicalWrites,fresh,ite_true,Round167.cacheWrites,List.foldl_cons]
      exact ih _ tail
    · have same := put_hit t input answer hit
      simp only [logicalWrites,hit,Option.some_ne_none,ite_false,
        Round167.cacheWrites,List.foldl_cons,same] at *
      exact ih t tail

/-- Every original evaluated program obeys the hit discipline on its entire
emitted domain; no premise about its submitted values or query addresses. -/
theorem eval_read_log (p : Program I A O) (t : Table I A) (H : I → A) :
    ReadLog t (eval (complete t H) p).1 := by
  induction p generalizing t with
  | done o => trivial
  | ask input next ih =>
    cases hit : t input with
    | some answer =>
      have same := put_hit t input answer hit
      simpa only [eval,ReadLog,complete_cached t H input answer hit,same] using
        And.intro (Or.inr hit) (ih answer t)
    | none =>
      have unchanged : complete (put t input (H input)) H = complete t H := by
        funext key
        by_cases eq : key = input
        · subst key; simp [complete,put,hit]
        · simp only [complete,put,if_neg eq]
      have tail := ih (H input) (put t input (H input))
      rw [unchanged] at tail
      simpa only [eval,ReadLog,complete,hit,Option.getD_none] using
        And.intro (Or.inl hit) tail

#print axioms logical_reads_law
#print axioms logical_reads_fresh
#print axioms put_hit
#print axioms logical_writes_cache
#print axioms eval_read_log
end AspisRR.Round172
end
