import V1EnteredArithmetic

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

theorem installed_arithmetic_success (pc : PC50) (store : Store)
    (hguard : sourcePublicCheck publicInput = true)
    (entry : EntersMaterial44 (withCoins50 S pc) store)
    (hpivot : pivot ∉ g.inactive)
    (facts : witnessValidClear_added pivot g base layout words tower pre index variant terminal)
    (alpha : List Q4) (length : alpha.length = 10) (pass : early alpha = true) :
    let s := withCoins50 S pc
    let d := attemptData7 (backbone21 s).data 0 store
    ∃ H : Hash,
      let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
      (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
        s.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)).2.cut = .success := by
  apply entered_arithmetic_success (withCoins50 S pc) store hguard entry
    (installed_helperReachable pivot g base layout words tower ext pre index variant terminal data
      publicInput history domain queryPoint foldPoint early trace guard weights evaluation pc hpivot
      facts.helper_balance_added)
    (installed_clear_boundaries pivot g base layout words tower ext pre index variant terminal data
      publicInput history domain queryPoint foldPoint early trace guard weights evaluation pc facts)
    (installed_clear_terminal pivot g base layout words tower ext pre index variant terminal data
      publicInput history domain queryPoint foldPoint early trace guard weights evaluation pc facts)
    _ alpha length pass
  exact c2width52 pivot g base layout words tower (canonicalRep22 base words tower) ext pre index variant terminal
    data publicInput history domain queryPoint foldPoint early trace guard weights evaluation
end Installed

#print axioms installed_arithmetic_success
end V1Close
