import ComposeReplayXuz
import V1FiniteImage
import AspisPrivacyCertificate50P

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP
open PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv



section ModelSupport
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22)
  (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E) {C D : Type} (s : CallInputs21 C D) (store : Store)
open PTOP.AspisPrivacyCertificate50P
attribute [local irreducible] ReplayImageX withCoins50 Finset.univ
attribute [-instance] Subtype.instDecidableEq

def publicationModelSupport : Finset Publication :=
  (Finset.univ : Finset (PC50 × State)).biUnion (fun cp =>
    (Finset.univ : Finset (ReplayImageX g rep ext (withCoins50 s cp.1) store id cp.2)).image
      (fun p => p.val.1))

theorem publicationModelSupport_mem (pc : PC50) (pv : State)
    (p : ReplayImageX g rep ext (withCoins50 s pc) store id pv) :
    p.val.1 ∈ publicationModelSupport g rep ext s store := by
  unfold publicationModelSupport
  exact member_dependent_image
    (P := fun cp : PC50 × State => ReplayImageX g rep ext (withCoins50 s cp.1) store id cp.2)
    (fun _ p => p.val.1) (pc,pv) p

set_option pp.fullNames true
#print axioms publicationModelSupport_mem
end ModelSupport
end V1Close
end
