import QPCModel
import GuardModelInstance

/-! MODEL BINDING is a mathematical callback identification.
The Rust-to-Lean identification of the guard functions is a later link. -/
noncomputable section
namespace PTOP.QPC
open FieldInstance54 PVSim.Causal
open PTOP.GuardModel
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable (g : Public SourceChallenges)
    (rep : _root_.Equiv Q4 QM31) (ext : _root_.Equiv E5 WideE)
    (queryPoint : Nat → QM31 × QM31) (foldPoint : Nat → WideE × WideE)

/-- MODEL BINDING: both Boolean callbacks decide the mathematical guards
on the same issued challenge used by pass_instance23. No conclusion is hidden. -/
def ModelBinding {C D : Type} (s : CallInputs21 C D) : Prop :=
  (∀ ch, s.traceGuard ch = decide (PTOP.GuardModel.traceGuard
    (sourceIssued g rep ext queryPoint foldPoint ch))) ∧
  (∀ ch, s.guard4 ch = decide (guard4Fixed
    (sourceIssued g rep ext queryPoint foldPoint ch)))

def IssuedSpec (ch : PublicChallenges7) : Prop :=
  PTOP.TypedSpecPivot.specPassT (physicalRow 0) qmBase
    (PTOP.ConcreteSources.aSource qmBase 10)
    (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) (installSourceLayout g) qmBase
      (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
      (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g)))
    (sourceIssued g rep ext queryPoint foldPoint ch)
    (PTOP.ConcreteSources2Pivot.bTyped (physicalRow 0) (installSourceLayout g) qmBase
      (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
      (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g)))

/-- Five public facts remain individually visible. They are required on all
paths past the two guards, rather than only on old published attempts. -/
theorem bound_sufficient {C D : Type} (s : CallInputs21 C D)
    (model_binding : ModelBinding g rep ext queryPoint foldPoint s)
    (installed_check : ∀ ch, s.publicCheck ch = decide (IssuedSpec g rep ext queryPoint foldPoint ch))
    (lineNode : Nat → M31)
    (NodeEmbedding : ∀ ch, CheckReached s ch → ∀ n,
      (sourceIssued g rep ext queryPoint foldPoint ch).node n = algebraMap M31 WideE (lineNode n))
    (Geometry : ∀ ch, CheckReached s ch → PTOP.SpecAttemptPivot.geo (physicalRow 0)
      (sourceIssued g rep ext queryPoint foldPoint ch))
    (GeometryBase : ∀ ch, CheckReached s ch → PTOP.TypedSpecPivot.geoBase qmBase
      (sourceIssued g rep ext queryPoint foldPoint ch))
    (Embedding : g.embedding = algebraMap QM31 WideE)
    (LastInactive : ∀ ch, CheckReached s ch → inactive (sourceIssued g rep ext queryPoint foldPoint ch) 1023) :
    ∀ ch, CheckReached s ch → s.publicCheck ch = true := by
  intro ch reached
  have ht : PTOP.GuardModel.traceGuard (sourceIssued g rep ext queryPoint foldPoint ch) := by
    have h := (model_binding.1 ch).symm.trans reached.1
    exact of_decide_eq_true h
  have hg : guard4Fixed (sourceIssued g rep ext queryPoint foldPoint ch) := by
    have h := (model_binding.2 ch).symm.trans reached.2
    exact of_decide_eq_true h
  rw [installed_check]
  exact decide_eq_true (source_issued_guards_imply_specPassT g rep ext queryPoint foldPoint ch
    lineNode (NodeEmbedding ch reached) (Geometry ch reached) (GeometryBase ch reached)
    Embedding (LastInactive ch reached) ht hg)

/-- The converse restricted to actual publicCheck invocations follows from
control flow. This does not assert the unrestricted mathematical converse. -/
theorem reached_spec_implies_guards {C D : Type} (s : CallInputs21 C D)
    (model_binding : ModelBinding g rep ext queryPoint foldPoint s)
    (ch : PublicChallenges7) (reached : CheckReached s ch)
    (_passed : IssuedSpec g rep ext queryPoint foldPoint ch) :
    PTOP.GuardModel.traceGuard (sourceIssued g rep ext queryPoint foldPoint ch) ∧
      guard4Fixed (sourceIssued g rep ext queryPoint foldPoint ch) := by
  constructor
  · exact of_decide_eq_true ((model_binding.1 ch).symm.trans reached.1)
  · exact of_decide_eq_true ((model_binding.2 ch).symm.trans reached.2)

/-- Kept as an explicit open proposition: it is neither assumed by ModelBinding
nor needed by the whole-call transport. -/
def UnrestrictedConverse : Prop := ∀ ch,
  IssuedSpec g rep ext queryPoint foldPoint ch →
    PTOP.GuardModel.traceGuard (sourceIssued g rep ext queryPoint foldPoint ch) ∧
      guard4Fixed (sourceIssued g rep ext queryPoint foldPoint ch)

#print axioms bound_sufficient
#print axioms reached_spec_implies_guards
end PTOP.QPC
