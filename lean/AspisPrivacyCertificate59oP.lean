import AspisPrivacyCertificate59nP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59o.lean (sha256 8566104f4f99fbf5): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59oP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP
open PTOP.ComposeFactor38P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P CausalWitness20P T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

/-- ADDED premise `factor`: a publication-only map reproduces the run-derived observation.
This is an interface obligation, not a claim that the map exists. -/
def PublicationFactor59 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (publish : Publication → ExtObs59) : Prop :=
  ∀ (sigma : ↥(sourceShared35 s store) → State) (rho : Occurrence33 → State)
    (G : Glob38 s store sigma rho) (k : Nat) (p : Publication),
    G.g.out.outcome = .published k p → runObs59 s store sigma rho G = some (publish p)

/-- With the named factorization premise, the existing publication-only game output carries the run observation. -/
theorem output_of_factor59 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (publish : Publication → ExtObs59) (factor : PublicationFactor59 s store publish)
    (sigma : ↥(sourceShared35 s store) → State) (rho : Occurrence33 → State)
    (G : Glob38 s store sigma rho) (k : Nat) (p : Publication)
    (hp : G.g.out.outcome = .published k p) (hk : k < CallLawPivot.K) :
    runObs59 s store sigma rho G = some (publish p) ∧
    sourceOutput31 publish G.g.out = .inr (some (⟨k,hk⟩, publish p)) := by
  refine ⟨factor sigma rho G k p hp, ?_⟩
  simp [sourceOutput31, hp, hk]

#print axioms output_of_factor59
end PTOP.AspisPrivacyCertificate59oP
