import V1ArithmeticRoles
import V1ArithmeticLength
import SatEpsInstance

noncomputable section
open Classical
namespace V1Close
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

/-- Intermediate boundary property, derived below from the original witness
degree and clear-material cube facts. It is not a new headline assumption. -/
def ClearBoundaries {C D : Type} (s : CallInputs21 C D) : Prop :=
  ∀ (mat : Material4) (alpha : List Q4),
    (∃ raw, s.helper mat.semantic.lambda mat.semantic.chi = .ok raw) → alpha.length < 10 →
    let a := liftArith421 s.arith4
    let z := a.columns (restrictMaterial4 mat)
    a.boundaryOk (a.interpolate (a.roundValues z alpha alpha.length))
      (expectedRunning a z mat.semantic alpha) = true

theorem arithmetic_coverage_of_boundaries {C D : Type} (s : CallInputs21 C D)
    (store : Store) (guard : sourcePublicCheck s.publicInput = true)
    (hpre : publicPrecheck21 s = true) (entry : EntersMaterial44 s store)
    (helper : HelperReachable s) (boundaries : ClearBoundaries s) :
    ∀ i, i < 30 → (.arithmetic,i) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨H,ready,sem,ha,hs,hm,_,hok⟩ := entered_material s store guard entry helper
  apply arithmetic_roles_of_length s store H hpre 30
  dsimp only
  rw [afterPrefix4,hm]
  exact suffix_trace_at_least_thirty s.arith4 _ _ _ H _
    (fun alpha hl => boundaries _ alpha hok hl)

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

theorem installed_clear_boundaries (pc : PC50)
    (facts : witnessValidClear_added pivot g base layout words tower pre index variant terminal) :
    ClearBoundaries (withCoins50 S pc) := by
  intro mat alpha hok hl
  have he := eps_boundaries pivot g base layout words tower ext pre index variant terminal data
    publicInput history domain queryPoint foldPoint early trace guard weights evaluation facts mat alpha hok hl
  change decide (_ = _) = true
  exact decide_eq_true he

/-- All thirty arithmetic transcript coordinates, derived from the original
helper balance, node shape, degree, and clear cube premises. This holds also
when the public round-9 guard never passes. -/
theorem installed_arithmetic_coverage (pc : PC50) (store : Store)
    (hguard : sourcePublicCheck publicInput = true)
    (hpre : publicPrecheck21 (withCoins50 S pc) = true)
    (entry : EntersMaterial44 (withCoins50 S pc) store)
    (hpivot : pivot ∉ g.inactive)
    (facts : witnessValidClear_added pivot g base layout words tower pre index variant terminal) :
    ∀ i, i < 30 → (.arithmetic,i) ∈ indexCover33 (guarded33 (withCoins50 S pc) store) :=
  arithmetic_coverage_of_boundaries _ _ hguard hpre entry
    (installed_helperReachable pivot g base layout words tower ext pre index variant terminal data
      publicInput history domain queryPoint foldPoint early trace guard weights evaluation pc hpivot
      facts.helper_balance_added)
    (installed_clear_boundaries pivot g base layout words tower ext pre index variant terminal data
      publicInput history domain queryPoint foldPoint early trace guard weights evaluation pc facts)
end Installed

#print axioms arithmetic_coverage_of_boundaries
#print axioms installed_clear_boundaries
#print axioms installed_arithmetic_coverage
end V1Close
