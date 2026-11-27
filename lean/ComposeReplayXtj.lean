import ComposeReplayXti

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


/-- All phases of the claims and endpoint rows occur in the attempt. -/
theorem arithmetic_circle_memberX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (i : Fin 2) (phase : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k,.arithmetic,3*(10+i.val)+phase.val) ∧
      ((semanticRow10 g (25+i.val)).reads s.publicInput)[phase.val]? = some (ev.ra.2,ev.val) := by
  intro g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  obtain ⟨path,cut,hcirc⟩ := body_sumcheck26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.ready q.sem q.sc q.circ
    q.accepted q.semantic q.body_cut q.sumcheck q.circle
  have len : q.sc.rows.length = 10 := by
    have count := (sumcheck_count4 _ _ _ _ _ _ _ _ _ path).1
    simpa only [cut,sumCount4] using count
  have rows := congrArg CircleResult4.rows hcirc
  rw [circleCode_eval] at rows
  have clen : q.circ.rows.length = 2 := by rw [rows]; rfl
  have ib : i.val < q.circ.rows.length := by omega
  let z := q.circ.rows[i.val]'ib
  have seen : q.circ.rows[i.val]? = some z := List.getElem?_eq_getElem ib
  have allseen : (q.sc.rows ++ q.circ.rows)[10+i.val]? = some z := by
    rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
    exact seen
  have tag : z.tag = if i.val = 0 then 4 else 5 := by
    have tags : q.circ.rows.map Row4.tag = [4,5] := by rw [rows]; rfl
    have hit := congrArg (fun l : List (Fin 256) => l[i.val]?) tags
    rw [List.getElem?_map, seen] at hit
    fin_cases i <;> simpa using hit
  have pp := published_circle_payloadX H s k st pub q i
  rw [seen] at pp
  simp only [Option.map_some, Option.getD_some] at pp
  have pay : g.payload10 (25+i.val) = z.payload := by
    have pred : (fun p : PublishedRecord8 => decide (p.row = 25+i.val)) = (fun p => p.row == 25+i.val) := by
      funext p
      by_cases eq : p.row = 25+i.val <;> simp [eq]
    change ((pub.records.find? (fun p => decide (p.row = 25+i.val))).map PublishedRecord8.payload).getD [] = _
    rw [pred]
    exact pp
  have payload : semanticPayload10 g (15+(10+i.val)) = (z.tag,z.payload) := by
    fin_cases i <;> simp_all [semanticPayload10]
  have equal := arithmetic_row_readsX t G k st reached pub q (10+i.val) (by omega) z allseen payload
  obtain ⟨ev,hev,lab,read,ans⟩ := arithmetic_row_phaseX t G k st reached pub q (10+i.val) (by omega) z allseen phase
  refine ⟨ev,hev,lab,?_⟩
  have index : 15+(10+i.val) = 25+i.val := by omega
  rw [index] at equal
  rw [equal]
  exact read

#print axioms arithmetic_circle_memberX
end PTOP.ComposeReplayX
end
