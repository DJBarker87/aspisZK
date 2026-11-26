import AspisPrivacyCertificate59oP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59p.lean (sha256 5a743a69276a0150): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59pP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59oP PTOP.ComposeFactor38P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P CausalWitness20P T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048

/-- If two runs publish the same value but yield different extended observations, no publication-only factor exists. -/
theorem no_factor_of_two_runs59 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma1 sigma2 : ↥(sourceShared35 s store) → State) (rho1 rho2 : Occurrence33 → State)
    (G1 : Glob38 s store sigma1 rho1) (G2 : Glob38 s store sigma2 rho2)
    (k1 k2 : Nat) (p : Publication)
    (h1 : G1.g.out.outcome = .published k1 p) (h2 : G2.g.out.outcome = .published k2 p)
    (different : runObs59 s store sigma1 rho1 G1 ≠ runObs59 s store sigma2 rho2 G2) :
    ¬ ∃ publish, PublicationFactor59 s store publish := by
  rintro ⟨publish, factor⟩
  exact different ((factor sigma1 rho1 G1 k1 p h1).trans (factor sigma2 rho2 G2 k2 p h2).symm)

#print axioms no_factor_of_two_runs59
end PTOP.AspisPrivacyCertificate59pP
