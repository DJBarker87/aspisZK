import V1PublicI52

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ComposeReplayX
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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv



open PTOP.ComposeFinal52P PTOP.AspisPrivacyCertificate57cP



theorem total_weights_fixed (f : OpeningMaterial21 → E5 → Bool) (h : ∀ m k, f m k = true) :
    f = (fun _ _ => true) := funext (fun m => funext (h m))

theorem total_evaluation_fixed (f : Vector5 256 → Bool) (h : ∀ q, f q = true) :
    f = (fun _ => true) := funext h

section Installed
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base) (ext : E5 ≃ₑ E)
  (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)


variable (pre : Columns F 10) (data : Nat → AttemptData) (publicInput : AspisRR.Public)
  (history : AspisRR.History) (allocateWeights : OpeningMaterial21 → E5 → Bool)
  (allocateEvaluation : Vector5 256 → Bool)
  (hw : ∀ m k, allocateWeights m k = true) (he : ∀ q, allocateEvaluation q = true)

set_option hygiene false in
local notation "Original" => I52 pivot g base layout words tower ext pre index variant terminal data
  publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation
set_option hygiene false in
local notation "Build" => publicI52 pivot g base layout words tower ext index variant terminal domain
  queryPoint foldPoint earlyGuard traceGuard guard4

include hw he

/-- Existing headline totality premises fix these functions extensionally;
no stronger allocation hypothesis is introduced by the public builder. -/
theorem installed_allocations_fixed : Original =
    I52 pivot g base layout words tower ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 (fun _ _ => true) (fun _ => true) := by
  rw [total_weights_fixed allocateWeights hw, total_evaluation_fixed allocateEvaluation he]

theorem publicI52_canonical_total (st : Store) :
    Build (pubView Original st) pre = canonicalCall Original := by
  rw [installed_allocations_fixed pivot g base layout words tower ext index variant terminal domain queryPoint
    foldPoint earlyGuard traceGuard guard4 pre data publicInput history allocateWeights allocateEvaluation hw he]
  exact publicI52_canonical pivot g base layout words tower ext index variant terminal domain queryPoint foldPoint
    earlyGuard traceGuard guard4 pre data publicInput history st

theorem publicI52_addresses_total (st : Store) :
    AD57 (Build (pubView Original st) pre) st = AD57 Original st := by
  rw [publicI52_canonical_total pivot g base layout words tower ext index variant terminal domain queryPoint
    foldPoint earlyGuard traceGuard guard4 pre data publicInput history allocateWeights allocateEvaluation hw he st]
  exact canonicalCall_addresses Original
    (installed_byteWitnessSafe pivot g base layout words tower ext index variant terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4 pre data publicInput history allocateWeights allocateEvaluation hw) st

end Installed
#print axioms total_weights_fixed
#print axioms total_evaluation_fixed
#print axioms installed_allocations_fixed
#print axioms publicI52_canonical_total
#print axioms publicI52_addresses_total
end V1Close
end
