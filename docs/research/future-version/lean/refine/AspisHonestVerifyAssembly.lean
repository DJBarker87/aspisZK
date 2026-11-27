import AspisHonestDecisionAssembly
import AspisR33Decision

/-! Symbolic forward Boolean assembly. The concrete run independently proves
each local reader and arithmetic component before applying this theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestVerifyAssembly
open AspisR1
attribute [local instance] Classical.propDecidable

theorem verify (rs : AspisAcceptance.Rounds) (i : RecordedBinaryExperimentBin.SourceInputs)
    (hr : LiteralMatchingData.read (rs.take 33) = some i.data)
    (hb : AspisOneTx.Boundaries i.data)
    (hs : R3SemanticRemainingJoins.EquationEndpoint i.decoded (rs.take 33) i.data)
    (hf : ∀ q : Fin 22 → Fin 262144, LiteralQueryRead.decode i.queryBytes = some q →
      AspisAcceptance.FirstBatch LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho) i.data q ∧
      AspisR33.FinalPartR33 rs i.data q (SelectedChallengeMap.rhoOf i.rho)) :
    AspisR33.verifySR33 rs i = true := by
  rw [AspisR33.verifySR33,hr]
  simp only [decide_eq_true_eq]
  exact ⟨True.intro,hb,hs,hf⟩

#print axioms verify
end AspisRefine.HonestVerifyAssembly
