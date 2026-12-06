import ComposeDegree42
import ComposeStopV
import ConcreteSources2Pivot
import CausalWitness20V
import Never38m
import CompilerRowTermFinal33

noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeInstance42P PTOP.ComposeStopV
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Verbatim body of SpecAttemptPivot.lean:71-74. -/
def BoundaryValid43 {F E A B Ch : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}
    (pivot : Fin n → Bool) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (T : Columns F n) : Prop :=
  ∀ (a : A) (b : B), cube n (fun x => terminal
    ((traceClaims (row25 (extraCoefficients c.order c.first) c.shift x
      (sourceColumns pivot c.inactive aSource bSource T a b))).1) x c.challenge) = 0

/-- Verbatim body of CausalWitness20V.lean:38-40. -/
def ValidClear43 {F E A B Ch C : Type} [Field F] [Field E]
    [AddCommGroup A] [AddCommGroup B] [Fintype F] [Fintype E]
    [Fintype A] [Fintype B] [Fintype C] {n m nq : ℕ}
    (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (bTyped : ∀ b, bSource b ∈ typedColumns base)
    (issued : C → Public F E Ch n m nq)
    (clear : C → Prop) (W : C → Columns F n) : Prop :=
  ∀ i, clear i → specPassT pivot base aSource bSource (issued i) bTyped →
    boundaryValid pivot aSource bSource terminal (issued i) (W i)

/-- The literal compose_finalV validity premise (ComposeFinalV.lean:254-259),
with R52e and T52e abstracted as rep and s, as in ComposeFinalVDegree40.
validClear is CausalWitness20V.lean:38-40; boundaryValid is
SpecAttemptPivot.lean:71-74; poleV is ComposeStopV.lean:51-53.
No assertion is made by this definition. -/
def ComposeFinalVValid43 {F E C D : Type} [Field F] [Field E] [Fintype F]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F) : Prop :=
  PTOP.CausalWitness20V.validClear pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g)) terminal
      (PTOP.ConcreteSources2Pivot.bTyped pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store)
      (fun tc => ¬ poleV s store rep pre index variant tc)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)

#check ComposeFinalVValid43
#check PTOP.CausalWitness20V.validClear
#check PTOP.SpecAttemptPivot.boundaryValid
#check PTOP.ComposeStopV.poleV
#check PTOP.ConcreteSources2Pivot.boundary_valid
#check I3.ModelOracleMatch42
#check I3.mask_match41
#check I3.terminal_cube_sum_zero33
#check I3.execution_facts38
#check I3.CompileReturn32
#check I3.preOf39
end I3
