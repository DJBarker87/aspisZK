import V1ArithmeticCoverage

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

/-- The terminal equality under the same helper-success condition used by
ClearBoundaries. The installed theorem discharges this from original facts. -/
def ClearTerminal {C D : Type} (s : CallInputs21 C D) : Prop :=
  ∀ (mat : Material4) (alpha : List Q4),
    (∃ raw, s.helper mat.semantic.lambda mat.semantic.chi = .ok raw) → alpha.length = 10 →
    let a := liftArith421 s.arith4
    let z := a.columns (restrictMaterial4 mat)
    a.terminalOk z mat.semantic alpha (expectedRunning a z mat.semantic alpha) = true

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

theorem installed_clear_terminal (pc : PC50)
    (facts : witnessValidClear_added pivot g base layout words tower pre index variant terminal) :
    ClearTerminal (withCoins50 S pc) := by
  intro mat alpha hok hl
  have he := eps_terminal_equality pivot g base layout words tower ext pre index variant terminal data
    publicInput history domain queryPoint foldPoint early trace guard weights evaluation facts mat alpha hok hl
  change decide (_ = _) = true
  exact decide_eq_true he
end Installed

#print axioms installed_clear_terminal
end V1Close
