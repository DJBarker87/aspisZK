import ComposeReplayXt0

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


/-- ADDED hypotheses state the native execution path and its publication assembly. -/
theorem round_payload_lookupX {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (cursor : Cursor4) (sc : SumResult4)
    (path_added : SumPath4 a columns sem x H 10 0 cursor sc) (success_added : sc.cut = none)
    (o : Result6) (op : OpeningResult6) (qs : List Nat) (circ : CircleResult4)
    (hsc_added : o.priorResult.sumcheck = some sc) (hcirc_added : o.priorResult.circle = some circ)
    (i : Fin 10) :
    recordPayload23 (assemble8 o op qs) (15+i.val) =
      ((sc.rows[i.val]?).map Row4.payload).getD [] := by
  let values : Fin 10 → Bytes := fun i => ((sc.rows[i.val]?).map Row4.payload).getD []
  have labels := sumcheck_labels23 a columns sem x H 10 0 cursor sc path_added success_added
  have hlen : sc.rows.length = 10 := by
    have h := congrArg List.length labels
    simpa using h
  have hp : sc.rows.map Row4.payload = List.ofFn values := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj hk
      have hj' : j < sc.rows.length := by simpa using hj
      simp only [List.getElem_map, List.getElem_ofFn, values, List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
  exact assemble_round_lookup23 a columns sem x H cursor sc path_added success_added values hp
    o op qs circ hsc_added hcirc_added i

#print axioms round_payload_lookupX
end PTOP.ComposeReplayX
end
