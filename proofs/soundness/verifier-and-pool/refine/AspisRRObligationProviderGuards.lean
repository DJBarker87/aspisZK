import AspisRRObligationS3Fixed
import AspisRRObligationS1Fixed
import AspisRRProviderConsequences

/-! Guards for the three round-17 execution/law joins. These joins still take
code as data: no claim of a concrete source provider is made here. The toy is
one shared implementation/law, with nonempty tape, for all three joins and S3.
It is a consistency witness, not a privacy simulator. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Obligations

def abortCode : Fin 1 → Public → History → Program Bytes State CallRecord :=
  fun _ _ h => .done (abortRecord h)

def abortOperation : Fin 1 → Public → History → Program Bytes State Reply :=
  fun _ _ _ => .done none

theorem abort_provider : ChronologicalProvider 1 0 abortCode := by
  refine ⟨by omega, ?_⟩
  intro t x h H
  simp [abortCode, abortRecord, eval, AspisRR.LazyContext.finalTable]

theorem abort_conditional_law : ConditionalTableLaw abortSimulator 1 abortCode := by
  intro x h f
  simp [abortSimulator, abortCode, lazyMean, mean]

theorem abort_operational : OperationalRealization 1 abortCode abortOperation := by
  intro t x h
  rfl

theorem abort_joint_execution_guards :
    S3Fixed abortSimulator ∧ ChronologicalProvider 1 0 abortCode ∧
      ConditionalTableLaw abortSimulator 1 abortCode ∧
      OperationalRealization 1 abortCode abortOperation :=
  ⟨abort_satisfies_S3Fixed, abort_provider, abort_conditional_law, abort_operational⟩

/-- This implementation makes one genuine ordinary read but drops it from
the CallRecord. Failure is specifically the chronological recording clause. -/
def missingReadCode (a : Bytes) : Fin 1 → Public → History → Program Bytes State CallRecord :=
  fun _ _ h => .ask a (fun _ => .done (abortRecord h))

theorem missing_read_fails_provider (a : Bytes) (x : Public) (h : History)
    (H : Bytes → State) : ¬ ChronologicalProvider 1 1 (missingReadCode a) := by
  intro provider
  have logged := (provider.2 0 x h H).1
  simp [missingReadCode, eval, abortRecord] at logged

/-- Both laws have unit nonnegative mass; only the conflict bit differs. -/
def wrongConflictSimulator : Simulator := fun _ h =>
  [(⟨none, h.table, [], [], true⟩, 1)]

theorem wrong_conflict_fails_law (x : Public) (h : History) :
    ¬ ConditionalTableLaw wrongConflictSimulator 1 abortCode := by
  intro law
  have conflict := law x h (fun r => if r.conflict then 1 else 0)
  norm_num [wrongConflictSimulator, abortCode, abortRecord, lazyMean, mean] at conflict

/-- Same reply as abortOperation, but an extra read: reply equality would
miss the defect which OperationalRealization detects. -/
def extraReadOperation (a : Bytes) : Fin 1 → Public → History → Program Bytes State Reply :=
  fun _ _ _ => .ask a (fun _ => .done none)

theorem extra_read_fails_operational (a : Bytes) (x : Public) (h : History) :
    ¬ OperationalRealization 1 abortCode (extraReadOperation a) := by
  intro realization
  have mismatch := realization 0 x h
  cases mismatch

/-- S5 already has no free observer; abort is permitted by its statement. -/
theorem abort_satisfies_S5 : S5 abortSimulator := by
  intro x w valid h ow hm hp out reply
  have eq := List.mem_singleton.mp hm
  subst ow
  simp [abortRecord] at reply

def wrongStatementSimulator (out : AspisR1.OraclePortStoredExperimentC4.Input) : Simulator :=
  fun _ h => [(⟨some out, h.table, [], [], false⟩, 1)]

theorem wrong_statement_fails_S5 (x : Public) (w : Witness)
    (valid : AspisR1.LiteralProtocol.relation x w)
    (out : AspisR1.OraclePortStoredExperimentC4.Input) (different : out.statement ≠ x)
    (h : History) : ¬ S5 (wrongStatementSimulator out) := by
  intro property
  exact different (property x w valid h _ (List.mem_singleton_self _) (by norm_num) out rfl)

/-- One jointly consistent instance for the SIX properties actually guarded
here. This deliberately does not assert the missing fixed scope, completion,
pole-order, publication, path coverage or public-hybrid properties. -/
theorem abort_joint_six_guards :
    S1Fixed abortSimulator abortReal (fun _ => True) (fun _ => 0) ∧
    S3Fixed abortSimulator ∧ S5 abortSimulator ∧
    ChronologicalProvider 1 0 abortCode ∧
    ConditionalTableLaw abortSimulator 1 abortCode ∧
    OperationalRealization 1 abortCode abortOperation :=
  ⟨abort_satisfies_S1Fixed, abort_satisfies_S3Fixed, abort_satisfies_S5,
    abort_provider, abort_conditional_law, abort_operational⟩

#print axioms abort_provider
#print axioms abort_conditional_law
#print axioms abort_operational
#print axioms abort_joint_execution_guards
#print axioms missing_read_fails_provider
#print axioms wrong_conflict_fails_law
#print axioms extra_read_fails_operational
#print axioms abort_satisfies_S5
#print axioms wrong_statement_fails_S5
#print axioms abort_joint_six_guards
end AspisRR.Fixed
end
