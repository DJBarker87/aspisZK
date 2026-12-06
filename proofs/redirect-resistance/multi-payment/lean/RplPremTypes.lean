import RplPremStructural
import AspisPublicationVerifier
import OraclePortStoredExperimentC4

/-! Carrier bridge data, not a verifier-refinement theorem. The soundness Pub
abbreviation is RawCutProverCompiler.Public at 2d69ef36574, RealAssembleFinal:28. -/
noncomputable section
namespace ManySpend.RplPrem
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend2.AspisPublication AspisR1

def toInput (parse : FullProofParser) (p : ManySpend2.AspisPublication.Publication) : OraclePortStoredExperimentC4.Input :=
  { statement := p.statement, proof := parse p.proofBytes, stored := p.proofBytes }

theorem public_type_identity : AspisRR.Public = RawCutProverCompiler.Public := rfl

theorem toInput_statement (parse : FullProofParser) (p : ManySpend2.AspisPublication.Publication) :
    (toInput parse p).statement = p.statement := rfl

theorem toInput_key_inert (parse : FullProofParser) (p : ManySpend2.AspisPublication.Publication) (key : State) :
    toInput parse {p with usedKey := key} = toInput parse p := rfl

/-- Exact counterexample: same statement and empty proofBytes, distinct keys.
No validity or acceptance is claimed for these publications. -/
theorem toInput_not_injective (parse : FullProofParser) (x : AspisRR.Public) :
    ¬ Function.Injective (toInput parse) := by
  intro h
  have he := h (a₁ := ⟨x,[],fun _ => 0⟩) (a₂ := ⟨x,[],fun _ => 1⟩) rfl
  have hk := congrArg (fun p : ManySpend2.AspisPublication.Publication => p.usedKey 0) he
  change (0 : Fin 256) = 1 at hk
  exact (by decide : (0 : Fin 256) ≠ 1) hk
end ManySpend.RplPrem
end
#print axioms ManySpend.RplPrem.public_type_identity
#print axioms ManySpend.RplPrem.toInput_statement
#print axioms ManySpend.RplPrem.toInput_key_inert
#print axioms ManySpend.RplPrem.toInput_not_injective
