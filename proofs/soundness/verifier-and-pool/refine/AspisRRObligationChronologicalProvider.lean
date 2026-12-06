import AspisRRS2Plus
import AspisRRLazyContext

set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8PairedCommitment

/-- Privacy must supply one causal, finite-tape call implementation whose
ordinary reads include EVERY materialization and rejected/cached read. For
all incoming histories and oracle completions, the returned CallRecord must
contain exactly those reads and their reached table. Thus every recorded
state has its producing read; no hidden oracle-dependent external tape is
allowed. This is deterministic conformance, not the probability-law join.
The same code must be used in ConditionalTableLaw and OperationalRealization.
The per-call c budget includes the entire ordinary read list. -/
def ChronologicalProvider (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord) : Prop :=
  0 < n ∧ ∀ t x h H,
    let r := eval (complete h.table H) (code t x h)
    r.2.log = r.1 ∧
    r.2.table = AspisRR.LazyContext.finalTable h.table r.1 ∧
    r.1.length ≤ c
end AspisRR.Obligations
end
