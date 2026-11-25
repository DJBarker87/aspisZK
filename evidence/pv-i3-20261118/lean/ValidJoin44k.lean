import ValidJoin44a

noncomputable section
namespace I3
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeInstance42P
open PTOP.ComposeChallenge40P
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- W42 supplies its own model helper at exactly the issued early challenges. -/
theorem issued_witness44 {F E C D : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (pre : Columns F 10)
    (index : ℕ) (variant : R0P.Variant)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store) (tc : TCs42 s store) :
    W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc =
      witnessAt23 pivot (issued42 g rep ext queryPoint foldPoint s store tc) pre index variant
        (issued42 g rep ext queryPoint foldPoint s store tc).challenge.lambda
        (issued42 g rep ext queryPoint foldPoint s store tc).challenge.chi := by
  rfl

 theorem issued_terminal_shape44 {F E C D : Type} [Field F] [Field E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (shape : PTOP.TraceReadsP.TerminalShape pivot g)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store) (tc : TCs42 s store) :
    PTOP.TraceReadsP.TerminalShape pivot (issued42 g rep ext queryPoint foldPoint s store tc) :=
  ⟨⟨⟨shape.toSelectedShape.toPublicShape.lastInactive⟩, shape.toSelectedShape.shiftedPoint⟩, shape.inactiveCopy⟩

#print axioms issued_witness44
#print axioms issued_terminal_shape44
end I3
