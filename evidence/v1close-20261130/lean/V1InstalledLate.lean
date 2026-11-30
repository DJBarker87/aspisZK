import V1InstalledArithmetic
import V1LateCoverage
import V1TranscriptRanges

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeChallenge40P PTOP.ComposeSeparation36sP
open PTOP PTOP.ComposeCheckZero PTOP.ComposeInstance44P PTOP.ComposeFactor33P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic18P
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LinkModel
open PTOP.ComposeFinal52P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

section Installed
variable {F E : Type} [Field F] [Field E] [Fintype F]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (early : List Q4 → Bool) (trace guard : PublicChallenges7 → Bool)
    (weights : OpeningMaterial21 → E5 → Bool) (evaluation : Vector5 256 → Bool)

set_option hygiene false in
local notation "S" => I52 pivot g base layout words tower ext pre index variant terminal data
  publicInput history domain queryPoint foldPoint early trace guard weights evaluation

theorem installed_late_coverage (pc : PC50) (store : Store)
    (hguard : sourcePublicCheck publicInput = true)
    (entry : EntersMaterial44 (withCoins50 S pc) store)
    (hpivot : pivot ∉ g.inactive)
    (facts : witnessValidClear_added pivot g base layout words tower pre index variant terminal)
    (hw : ∀ m k, weights m k = true) (he : ∀ v, evaluation v = true)
    (alpha : List Q4) (length : alpha.length = 10) (pass : early alpha = true) :
    (∀ i, i < 36 → (.arithmetic,i) ∈ indexCover33 (guarded33 (withCoins50 S pc) store)) ∧
    (∀ i, i < B40+32 → (.opening,i) ∈ indexCover33 (guarded33 (withCoins50 S pc) store)) := by
  have reached : ArithmeticReached (withCoins50 S pc) store :=
    installed_arithmetic_success pivot g base layout words tower ext pre index variant terminal data
      publicInput history domain queryPoint foldPoint early trace guard weights evaluation
      pc store hguard entry hpivot facts alpha length pass
  have hpre : publicPrecheck21 (withCoins50 S pc) = true :=
    precheck52 pivot g base layout words tower (canonicalRep22 base words tower) ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint early trace guard weights evaluation hguard
  refine ⟨complete_arithmetic_coverage _ _ hpre reached,?_⟩
  apply complete_opening_coverage _ _ hpre entry reached
  · intro m k
    change ∃ w, (if weights (restrictOpening21 m) k then some _ else none) = some w
    rw [hw]
    exact ⟨_,rfl⟩
  · intro v
    change ∃ word, (if evaluation v then some _ else none) = some word
    rw [he]
    exact ⟨_,rfl⟩

theorem installed_replayTC_coverage (pc : PC50) (store : Store)
    (hguard : sourcePublicCheck publicInput = true)
    (entry : EntersMaterial44 (withCoins50 S pc) store)
    (hpivot : pivot ∉ g.inactive)
    (facts : witnessValidClear_added pivot g base layout words tower pre index variant terminal)
    (hw : ∀ m k, weights m k = true) (he : ∀ v, evaluation v = true)
    (alpha : List Q4) (length : alpha.length = 10) (pass : early alpha = true) :
    CoversReplayTC (guarded33 (withCoins50 S pc) store) := by
  obtain ⟨arithmetic,opening⟩ := installed_late_coverage pivot g base layout words tower ext pre index variant
    terminal data publicInput history domain queryPoint foldPoint early trace guard weights evaluation
    pc store hguard entry hpivot facts hw he alpha length pass
  apply replayTC_coverage_from_blocks _ _ arithmetic opening
  have hpre : publicPrecheck21 (withCoins50 S pc) = true :=
    precheck52 pivot g base layout words tower (canonicalRep22 base words tower) ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint early trace guard weights evaluation hguard
  intro i hi
  apply installed_prefix_coverage pivot g base layout words tower ext pre index variant terminal data
    publicInput history domain queryPoint foldPoint early trace guard weights evaluation pc store
    hpre entry hpivot facts.helper_balance_added i
  have ha := A40_eq
  have hb := B40_eq
  have tree := height18_count36s
  change i < A40+(6+PModel.offset 18 19+3*13)
  omega
end Installed

#print axioms installed_late_coverage
#print axioms installed_replayTC_coverage
end V1Close
