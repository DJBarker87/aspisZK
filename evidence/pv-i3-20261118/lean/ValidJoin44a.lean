import ValidJoin43n
import ValidJoin43i
import ValidJoin43j
import ValidJoin43f
import ValidJoin43l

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

/-- Covered-clear zero-mask target. poleTC45 is definitionally the negation
of helperClear23 at the decoded lambda and chi (ComposeStop45P). No assertion
is made here; all public/input correspondence remains to be supplied. -/
def ValidCovered44 {E C D : Type} [Field E]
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
    cube 10 (fun x => terminal
      ((traceClaims (row25
        (extraCoefficients (issued42 g rep ext queryPoint foldPoint s store tc).order
          (issued42 g rep ext queryPoint foldPoint s store tc).first)
        (issued42 g rep ext queryPoint foldPoint s store tc).shift x
        (sourceColumns pivot (issued42 g rep ext queryPoint foldPoint s store tc).inactive
          (PTOP.ConcreteSources.aSource base 10)
          (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
          (W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc) 0 0))).1) x
      (issued42 g rep ext queryPoint foldPoint s store tc).challenge) = 0

#check ValidCovered44
#check boundary_iff_zero43
#check model_helper_residual_zero43
#check model_helper_active43
#check mask_match41
#check ModelOracleMatch42
#check terminal_match42
#check execution_facts38
#check CompileReturn32
#check I1.i1_target
end I3
