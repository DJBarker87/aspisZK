import ComposeReplayXtt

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


/-- Every phase of opening rows 27, 28, and 29 occurs in the attempt. -/
theorem opening_first_memberX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (i : Fin 3) (phase : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k,.opening,1+3*i.val+phase.val) ∧
      ((openingRow10 g (27+i.val)).reads)[phase.val]? = some (ev.ra.2,ev.val) := by
  intro g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  obtain ⟨b0,b1,b2,start,first,facts⟩ := opening_first_answersX t G k st reached pub q
  let b := if i.val = 0 then b0 else if i.val = 1 then b1 else b2
  have f := facts i
  change b.row = 27+i.val ∧ g.payload10 (27+i.val) = b.payload ∧
    b.before = g.answer10 (82+3*i.val) ∧ b.absorbed = g.answer10 (83+3*i.val) ∧
    b.squeezed = g.answer10 (84+3*i.val) ∧ b.advanced = g.answer10 (85+3*i.val) at f
  have e0 : (if 27+i.val = 27 then 82 else 3*(27+i.val)+1) = 82+3*i.val := by
    fin_cases i <;> decide
  have e1 : 3*(27+i.val)+2 = 83+3*i.val := by omega
  have e2 : 3*(27+i.val)+3 = 84+3*i.val := by omega
  have e3 : 3*(27+i.val)+4 = 85+3*i.val := by omega
  have equal : (openingRow10 g (27+i.val)).reads = b.reads := by
    simp only [openingRow10,Block5.reads,e0,e1,e2,e3, ← f.2.1,
      ← f.2.2.1, ← f.2.2.2.1, ← f.2.2.2.2.1, ← f.2.2.2.2.2]
    rw [f.1]
  obtain ⟨ev,he,lab,read,ans⟩ := opening_first_phaseX t G k st reached pub q _ b0 b1 b2 start first i phase
  refine ⟨ev,he,lab,?_⟩
  rw [equal]
  exact read

#print axioms opening_first_memberX
end PTOP.ComposeReplayX
end
