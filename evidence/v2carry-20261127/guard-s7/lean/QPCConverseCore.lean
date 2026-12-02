import QPCBinding
import GuardModelGammaNorm

/-! Pure cores for the still-open unrestricted converse. These declarations do
not assume it in the model binding or in the privacy corollary. -/
noncomputable section
namespace PTOP.QPC
open FieldInstance54 PVSim.Causal PTOP.GuardModel
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096
variable (g : Public SourceChallenges) (rep : _root_.Equiv Q4 QM31)
    (ext : _root_.Equiv E5 WideE) (queryPoint : Nat → QM31 × QM31)
    (foldPoint : Nat → WideE × WideE)

def TraceNecessity : Prop := ∀ ch,
  IssuedSpec g rep ext queryPoint foldPoint ch →
    PTOP.GuardModel.traceGuard (sourceIssued g rep ext queryPoint foldPoint ch)

def Guard4Necessity : Prop := ∀ ch,
  IssuedSpec g rep ext queryPoint foldPoint ch →
    guard4Fixed (sourceIssued g rep ext queryPoint foldPoint ch)

theorem converse_split : UnrestrictedConverse g rep ext queryPoint foldPoint ↔
    TraceNecessity g rep ext queryPoint foldPoint ∧ Guard4Necessity g rep ext queryPoint foldPoint := by
  constructor
  · intro h
    exact ⟨fun ch hp => (h ch hp).1, fun ch hp => (h ch hp).2⟩
  · rintro ⟨ht,hg⟩ ch hp
    exact ⟨ht ch hp,hg ch hp⟩

/-- One necessary pure scalar consequence of the requested global converse.
Its derivation from IssuedSpec alone remains open. -/
theorem converse_requires_nonreal_gamma
    (converse : UnrestrictedConverse g rep ext queryPoint foldPoint)
    (ch : PublicChallenges7) (passed : IssuedSpec g rep ext queryPoint foldPoint ch) :
    (sourceIssued g rep ext queryPoint foldPoint ch).gamma.im ≠ 0 := by
  have h4 := (converse ch passed).2
  exact (gamma_gate_iff _).mp h4.2.2.2.1

/-- A passing real-gamma issued instance would refute the unrestricted converse.
No existence of such an instance is asserted. -/
theorem real_gamma_counterexample_core
    (ch : PublicChallenges7) (passed : IssuedSpec g rep ext queryPoint foldPoint ch)
    (realGamma : (sourceIssued g rep ext queryPoint foldPoint ch).gamma.im = 0) :
    ¬ UnrestrictedConverse g rep ext queryPoint foldPoint := by
  intro converse
  exact converse_requires_nonreal_gamma g rep ext queryPoint foldPoint converse ch passed realGamma

#print axioms converse_split
#print axioms converse_requires_nonreal_gamma
#print axioms real_gamma_counterexample_core
end PTOP.QPC
