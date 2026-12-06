import ModelJoin40d
noncomputable section
namespace I3
open PTOP.EarlyRows PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeInstance42P
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude

/-- Literal `compose_finalV` degree premise, with its R52e and T52e
actual arguments abstracted as `rep` and `s`. No assertion is made. -/
def ComposeFinalVDegree40 {F E C D : Type} [Field F] [Field E] [Fintype F]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (rep : _root_.Equiv PVSim.Causal.Q4 F) (ext : _root_.Equiv PVSim.Causal.E5 E)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F) : Prop :=
  ∀ c, specPassT pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store c)
      (PTOP.ConcreteSources2Pivot.bTyped pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g)) →
      terminalDegree terminal (issued42 g rep ext queryPoint foldPoint s store c)

#check ComposeFinalVDegree40
#check TerminalIsEmitted39
#check terminal_is_emitted40
#check fixed_round_lt40
end I3
