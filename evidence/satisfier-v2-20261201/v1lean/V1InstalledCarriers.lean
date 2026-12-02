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



attribute [local irreducible] Finset.univ
attribute [-instance] Subtype.instDecidableEq
section Installed
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base) (ext : E5 ≃ₑ E)
  (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)


set_option hygiene false in
local notation "Build" => publicI52 pivot g base layout words tower ext index variant terminal
  domain queryPoint foldPoint earlyGuard traceGuard guard4

/-- This type depends on public view and fixed protocol data, never on the
selected witness. The union ranges over every finite column array. -/
abbrev InstalledAddress (v : PublicView) := PublicAddress Build v

/-- Also finite when publish0 is the identity on the entire Publication type;
no finite-type assumption on the raw publication is needed for the support. -/
abbrev InstalledObservation {Pi : Type} (v : PublicView) (publish0 : Publication → Pi) :=
  PublicObservation Build v publish0

theorem installed_anchors_equal (v : PublicView) (pre0 pre1 : Columns F 10) :
    addressIn Build v pre0 (anchor57 (Build v pre0) v.walletLocal.store) =
      addressIn Build v pre1 (anchor57 (Build v pre1) v.walletLocal.store) :=
  anchors_equal Build v (fun _ => rfl) pre0 pre1

variable (pre : Columns F 10) (data : Nat → AttemptData)
  (publicInput : AspisRR.Public) (history : AspisRR.History) (st : Store)
set_option hygiene false in
local notation "Original" => I52 pivot g base layout words tower ext pre index variant terminal data
  publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
  (fun _ _ => true) (fun _ => true)

/-- The original unnormalized call's addresses embed by their literal bytes
in the public-view carrier. No source addresses are thrown away. -/
def originalAddressIn (b : ↥(AD57 Original st)) : InstalledAddress pivot g base layout words tower ext
    index variant terminal domain queryPoint foldPoint earlyGuard traceGuard guard4 (pubView Original st) :=
  addressIn Build (pubView Original st) pre ⟨b.val, by
    change b.val ∈ AD57 (Build (pubView Original st) pre) st
    rw [publicI52_addresses]
    exact b.property⟩

theorem originalAddressIn_value (b : ↥(AD57 Original st)) :
    (originalAddressIn pivot g base layout words tower ext index variant terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4 pre data publicInput history st b).val = b.val := by
  unfold originalAddressIn
  exact addressIn_value _ _ _ _

attribute [local irreducible] originalAddressIn

theorem originalAddressIn_injective : Function.Injective
    (originalAddressIn pivot g base layout words tower ext index variant terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4 pre data publicInput history st) :=
  value_preserving_injective _ (originalAddressIn_value pivot g base layout words tower ext index variant terminal
    domain queryPoint foldPoint earlyGuard traceGuard guard4 pre data publicInput history st)

end Installed
#print axioms installed_anchors_equal
#print axioms originalAddressIn_value
#print axioms originalAddressIn_injective
end V1Close
end
