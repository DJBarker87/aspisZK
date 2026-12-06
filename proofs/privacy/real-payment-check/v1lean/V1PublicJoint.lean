import V1PublicView
import V1FiniteLaw
import ComposeInstance44P
import ComposeFinalWn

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




open PTOP.AspisPrivacyCertificate50P PTOP.ComposePathW PTOP.ComposeStopV

def publicPrecheck (v : PublicView) : Bool :=
  decide (v.variant = 2) && sourcePublicCheck v.publicInput

def publicEntry (v : PublicView) (pc : PC50) : Prop :=
  environment31 (publicCoins pc 0) (v.walletLocal.available 0) v.walletLocal.store = none

theorem precheck_public {C D : Type} (s : CallInputs21 C D) (st : Store) (pc : PC50) :
    publicPrecheck21 (withCoins50 s pc) = publicPrecheck (pubView s st) := rfl

theorem entry_public {C D : Type} (s : CallInputs21 C D) (st : Store) (pc : PC50) :
    EntersMaterial44 (withCoins50 s pc) st ↔ publicEntry (pubView s st) pc := by
  unfold EntersMaterial44 publicEntry
  rw [withCoins_publicCoins s pc 0 (by omega), withCoins_available]
  rfl

/-- Both early challenge positions are covered whenever the publicly determined
prelude enters. This theorem has no private-column or witness-validity premise. -/
theorem early_coverage_public {C D : Type} (s : CallInputs21 C D) (st : Store) (pc : PC50)
    (hpre : publicPrecheck (pubView s st) = true) (hentry : publicEntry (pubView s st) pc) :
    CovPrefix37 (withCoins50 s pc) st :=
  enter_coverW _ _ ((precheck_public s st pc).trans hpre) ((entry_public s st pc).mpr hentry)

attribute [local irreducible] jointOf23

section Joint
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base)

/-- This sampler has fixed received-tape domains and no call-record argument. -/
def publicJoint : ReceivedTape18 42690 8192 →
    Option (ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :=
  jointOf23 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g) layout words tower 0 0 42690 8192

/-- Full law, including the none atom; equality of successful fibres alone
would not suffice. The existing all-branch coverage gives an exact bijection. -/
theorem joint42_public_law {C D : Type} (s : CallInputs21 C D) (st : Store) (pc : PC50)
    (hpre : publicPrecheck (pubView s st) = true) (hentry : publicEntry (pubView s st) pc) :
    push uniform (joint42 pivot g base words layout tower (withCoins50 s pc) st) =
      push uniform (publicJoint pivot g base words layout tower) := by
  have bij := jTape_bijective43 (withCoins50 s pc) st
    (cover_lower44 _ _ ((precheck_public s st pc).trans hpre) ((entry_public s st pc).mpr hentry))
    (cover_upper44 _ _)
  have hj : joint42 pivot g base words layout tower (withCoins50 s pc) st =
      (publicJoint pivot g base words layout tower ∘ jTape42 (withCoins50 s pc) st) := rfl
  rw [hj]
  exact push_uniform_bijective (jTape42 (withCoins50 s pc) st) bij
    (publicJoint pivot g base words layout tower)

theorem joint42_failure_public {C D : Type} (s : CallInputs21 C D) (st : Store) (pc : PC50)
    (hpre : publicPrecheck (pubView s st) = true) (hentry : publicEntry (pubView s st) pc) :
    push uniform (joint42 pivot g base words layout tower (withCoins50 s pc) st) none =
      push uniform (publicJoint pivot g base words layout tower) none :=
  congrFun (joint42_public_law pivot g base words layout tower s st pc hpre hentry) none

end Joint
#print axioms precheck_public
#print axioms entry_public
#print axioms early_coverage_public
#print axioms joint42_public_law
#print axioms joint42_failure_public
end V1Close
end
