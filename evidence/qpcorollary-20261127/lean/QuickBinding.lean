import QuickModel
import GuardModelInstance

/-! MODEL BINDING: the callbacks denote the two mathematical guards at the
issued challenge. The Rust functions computing these guards are a later
Rust-to-Lean link and are not established here. -/
noncomputable section
namespace PTOP.QuickProver
open PVSim.Causal
open FieldInstance54
open PTOP.GuardModel
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

/-- Named MODEL BINDING; contains callback identities, no check-sufficiency law. -/
def ModelBinding {C D : Type} (s : CallInputs21 C D)
    (g : Public SourceChallenges) (rep : _root_.Equiv Q4 QM31)
    (ext : _root_.Equiv E5 WideE) (queryPoint : Nat → QM31 × QM31)
    (foldPoint : Nat → WideE × WideE) : Prop :=
  ∀ c, (s.traceGuard c = decide (traceGuard (sourceIssued g rep ext queryPoint foldPoint c))) ∧
    (s.guard4 c = decide (guard4Fixed (sourceIssued g rep ext queryPoint foldPoint c)))

theorem sufficient_of_instance {C D : Type} (s : CallInputs21 C D)
    (g : Public SourceChallenges) (rep : _root_.Equiv Q4 QM31)
    (ext : _root_.Equiv E5 WideE) (queryPoint : Nat → QM31 × QM31)
    (foldPoint : Nat → WideE × WideE)
    (check_binding : s.publicCheck = PTOP.ComposeArithmetic23P.pass23
      (physicalRow 0) (installSourceLayout g) qmBase rep ext queryPoint foldPoint)
    (model_binding : ModelBinding s g rep ext queryPoint foldPoint)
    (lineNode : Nat → M31)
    (NodeEmbedding : ∀ c, CheckReached s c → ∀ n,
      (sourceIssued g rep ext queryPoint foldPoint c).node n = algebraMap M31 WideE (lineNode n))
    (Geometry : ∀ c, CheckReached s c → PTOP.SpecAttemptPivot.geo (physicalRow 0)
      (sourceIssued g rep ext queryPoint foldPoint c))
    (GeometryBase : ∀ c, CheckReached s c → PTOP.TypedSpecPivot.geoBase qmBase
      (sourceIssued g rep ext queryPoint foldPoint c))
    (Embedding : g.embedding = algebraMap QM31 WideE)
    (LastInactive : ∀ c, CheckReached s c → inactive (sourceIssued g rep ext queryPoint foldPoint c) 1023) :
    GuardSufficient s := by
  intro c reached
  have ht : traceGuard (sourceIssued g rep ext queryPoint foldPoint c) := by
    exact of_decide_eq_true ((model_binding c).1.symm.trans reached.1)
  have hg : guard4Fixed (sourceIssued g rep ext queryPoint foldPoint c) := by
    exact of_decide_eq_true ((model_binding c).2.symm.trans reached.2)
  have hp := source_issued_guards_imply_specPassT g rep ext queryPoint foldPoint c lineNode
    (NodeEmbedding c reached) (Geometry c reached) (GeometryBase c reached) Embedding
    (LastInactive c reached) ht hg
  rw [check_binding]
  exact decide_eq_true hp

/-- The converse on reached checks uses the actual preceding branch decisions.
It asserts no unrestricted implication from specPassT to scheduled charts. -/
theorem specPassT_implies_guards_at_reached {C D : Type} (s : CallInputs21 C D)
    (g : Public SourceChallenges) (rep : _root_.Equiv Q4 QM31)
    (ext : _root_.Equiv E5 WideE) (queryPoint : Nat → QM31 × QM31)
    (foldPoint : Nat → WideE × WideE) (model_binding : ModelBinding s g rep ext queryPoint foldPoint)
    (c : PublicChallenges7) (reached : CheckReached s c)
    (_passed : PTOP.TypedSpecPivot.specPassT (physicalRow 0) qmBase
      (PTOP.ConcreteSources.aSource qmBase 10)
      (PTOP.ConcreteSources2Pivot.bSource2 (physicalRow 0) (installSourceLayout g) qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
        (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g)))
      (sourceIssued g rep ext queryPoint foldPoint c)
      (PTOP.ConcreteSources2Pivot.bTyped (physicalRow 0) (installSourceLayout g) qmBase
        (PTOP.TraceModelP.elig (physicalRow 0) (installSourceLayout g))
        (PTOP.TraceModelP.depR (physicalRow 0) (installSourceLayout g)))) :
    traceGuard (sourceIssued g rep ext queryPoint foldPoint c) ∧
      guard4Fixed (sourceIssued g rep ext queryPoint foldPoint c) := by
  constructor
  · exact of_decide_eq_true ((model_binding c).1.symm.trans reached.1)
  · exact of_decide_eq_true ((model_binding c).2.symm.trans reached.2)

#print axioms sufficient_of_instance
#print axioms specPassT_implies_guards_at_reached
end PTOP.QuickProver
