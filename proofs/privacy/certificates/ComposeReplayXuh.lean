import ComposeReplayXug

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


/-- ADDED receipt-shape hypotheses locate the rho block after the query receipt. -/
theorem opening_rho_slotX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) pub) (b : Block5) (qr : QueryReceipt5) (rho : Block5)
    (start_added : q.op.start.length = 1) (first_added : q.op.first.length = 3)
    (salts_added : q.op.saltReads.length = 2*2^18)
    (tree_added : (sreads s.publicInput q.op.tree).length = PModel.offset 18 19)
    (second_added : q.op.second = some b) (query_added : q.op.queries = some qr)
    (length_added : qr.reads.length = 17) (rho_added : q.op.rho = some rho) (phase : Fin 3) :
    (sourceOpening36s H s k st).1[B40+29+phase.val]? = rho.reads[phase.val]? := by
  let initialReads := q.op.start ++ q.op.first.flatMap Block5.reads ++ q.op.saltReads ++
    sreads s.publicInput q.op.tree ++ b.reads ++ qr.reads
  have length : initialReads.length = B40+29 := by
    have hf := flatMap_const_lengthX q.op.first Block5.reads 3 (fun _ => rfl)
    have hB := B40_eq
    have ho := height18_count36s
    simp only [initialReads,List.length_append,hf,start_added,first_added,salts_added,tree_added,
      Block5.reads,List.length_cons,List.length_nil,length_added]
    omega
  have reads : (sourceOpening36s H s k st).1 = initialReads ++ rho.reads := by
    rw [stage_opening_readsX H s k st pub q]
    simp only [OpeningResult6.reads,second_added,query_added,rho_added,Option.map_some,Option.getD_some,initialReads,List.append_assoc]
  rw [reads, ← length, app_slot40 _ _ initialReads.length phase.val rfl]

#print axioms opening_rho_slotX
end PTOP.ComposeReplayX
end
