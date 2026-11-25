import ValidJoin45a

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

/-- Covered-clear composition target. The body of boundaryValid is
verbatim SpecAttemptPivot.lean:71-74 at the composition pin. Its universal
quantifiers over both masks are retained. The current composition branch
still spells its interface validClear (CausalWitness20V.lean:38-40);
validCov is the requested covered-clear specialization, not a declaration
already found at the pin. No inhabitant is asserted here. -/
def ValidCov45 {E C D : Type} [Field E]
    (pivot : Fin 10 → Bool) (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (ext : _root_.Equiv E5 E)
    (payment : Payment32) (compiled : I1.Compilation) (index : ℕ) (variant : R0P.Variant)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (sp : DigestPublic) : Prop :=
  let pre := preOf39 (canonicalEmbedding42 base) compiled
  let terminal := terminal40 (terminalTransport42 base (canonicalEmbedding42 base)) sp
  CompileReturn32 payment compiled → ∀ tc : TCs42 s store,
    CovPrefix37 s store → ¬ poleTC45 s store rep pre index variant tc →
     specPassT pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store tc)
      (PTOP.ConcreteSources2Pivot.bTyped pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g)) →
    boundaryValid pivot (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      terminal (issued42 g rep ext queryPoint foldPoint s store tc)
      (W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc)

#check ValidCov45
#check PTOP.SpecAttemptPivot.boundaryValid
#check PTOP.CausalWitness20V.validClear
end I3
