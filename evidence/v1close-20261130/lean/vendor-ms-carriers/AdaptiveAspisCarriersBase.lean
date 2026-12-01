import UnionAddressInjection
import UnionInclusionCore
import CarrierTransport
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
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


open PTOP.CallLaw31V

open PTOP.ComposeStopV PTOP.CausalWitness20V PTOP.ComposeStaged32V
attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

open PTOP.CallNearV
open PTOP.AspisPrivacyCertificate55gP

open PTOP.ComposeFinal53 PTOP.ComposeStop45P PTOP.ComposeStop46P PTOP.ComposeFinalV PTOP.ComposeFinal52P PTOP.ComposeStopV PTOP.ComposeModelV




open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate58cP PTOP.ComposeReplayX

open PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate56cP
open scoped BigOperators
attribute [local irreducible] baselineInput62 nativeG063 Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [-instance] Subtype.instDecidableEq
namespace AdaptiveAspis


open PrivacyGame.Chain.Carrier
open PTOP.AspisPrivacyCertificate56aP
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E) {Pi : Type} (publish0 : Publication → Pi)
attribute [local irreducible] gameFinite62 nativeEmitX62

theorem observation_val (i : I) (o : Obs62 (a i).s (a i).store publish0) :
    (observationIn a publish0 i o).val = o.val :=
  subtype_mk_val o (observation_mem a publish0 i o.val o.property)

theorem observation_injective (i : I) : Function.Injective (observationIn a publish0 i) :=
  subtype_val_map_injective _ (observation_val a publish0 i)

theorem address_overlap (i j : I) (x : ↥(AD57 (a i).s (a i).store))
    (y : ↥(AD57 (a j).s (a j).store)) : addressIn a i x = addressIn a j y ↔ x.val = y.val :=
  subtype_map_overlap _ _ (address_val a i) (address_val a j) x y

theorem observation_overlap (i j : I) (x : Obs62 (a i).s (a i).store publish0)
    (y : Obs62 (a j).s (a j).store publish0) :
    observationIn a publish0 i x = observationIn a publish0 j y ↔ x.val = y.val :=
  subtype_map_overlap _ _ (observation_val a publish0 i) (observation_val a publish0 j) x y

theorem restrict_apply (i : I) (h : AU a → State) (x : ↥(AD57 (a i).s (a i).store)) :
    restrictTable a i h x = h (addressIn a i x) := rfl

theorem restrict_anchor (i : I) (h : AU a → State) :
    restrictTable a i h (anchor57 (a i).s (a i).store) =
      h (addressIn a i (anchor57 (a i).s (a i).store)) := rfl

theorem shared_image (i : I) : shared a i = (S57 (a i).s (a i).store).image (addressIn a i) := by
  simp only [shared,S57,Finset.image_singleton]

theorem shared_mem_bytes (i : I) (x : AU a) : x ∈ shared a i ↔ x.val = (a i).s.publicInput.pubBytes := by
  simp only [shared,Finset.mem_singleton,Subtype.ext_iff,address_val,anchor57]

theorem shared_local (i : I) (x : ↥(AD57 (a i).s (a i).store)) :
    addressIn a i x ∈ shared a i ↔ x ∈ S57 (a i).s (a i).store := by
  rw [shared_image]
  exact Carrier.image_mem (addressIn a i) (address_injective a i) _ x

theorem det_local (i : I) (o : Obs62 (a i).s (a i).store publish0)
    (x : ↥(AD57 (a i).s (a i).store)) :
    det a publish0 i (observationIn a publish0 i o) (addressIn a i x) =
      detFinite62 (a i).s (a i).store publish0 o x := by
  unfold det
  rw [observation_val,address_val]
  rfl

#print axioms address_injective
#print axioms observation_injective
#print axioms address_overlap
#print axioms observation_overlap
#print axioms restrict_apply
#print axioms restrict_anchor
#print axioms shared_image
#print axioms shared_mem_bytes
#print axioms shared_local
#print axioms det_local
end AdaptiveAspis
end PTOP.AspisPrivacyCertificate62
end
