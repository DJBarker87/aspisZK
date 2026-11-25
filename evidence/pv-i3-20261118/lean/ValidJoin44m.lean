import ValidJoin44l
import ValidJoin44k
import ValidJoin44e

noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeInstance42P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- ADDED, unresolved source/model obligation, not a standard-library row.
The first conjunct is a cellwise genuine-helper readback for the emitted
136-link fold at the issued early challenges; the second is exactly the two
helper sums used by the emitted terminal. Trace agreements and base lift are
separate proved theorems, and no zero-composition or validity conclusion is
assumed in this definition. -/
def ModelCopyJoin44 {E C D : Type} [Field E]
    (pivot : Fin 10 → Bool) (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (ext : _root_.Equiv E5 E)
    (payment : Payment32) (compiled : I1.Compilation) (index : ℕ) (variant : R0P.Variant)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (sp : DigestPublic) : Prop :=
  let pre := preOf39 (canonicalEmbedding42 base) compiled
  CompileReturn32 payment compiled → ∀ tc : TCs42 s store,
    CovPrefix37 s store → ¬ poleTC45 s store rep pre index variant tc →
     specPassT pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store tc)
      (PTOP.ConcreteSources2Pivot.bTyped pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g)) →
    GenuineColumns44 sp
      (emittedChallenge42 (issued42 g rep ext queryPoint foldPoint s store tc).challenge
        (issued42 g rep ext queryPoint foldPoint s store tc).eta)
      (encodeColumns42 (W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc)) ∧
    LaneSums31 (encodeColumns42 (W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc))

#check ModelCopyJoin44
#check model_comp_zero44
#check model_helper_genuine44
#check issued_witness44
end I3
