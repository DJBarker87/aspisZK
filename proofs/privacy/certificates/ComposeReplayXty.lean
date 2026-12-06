import ComposeReplayXtx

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


/-- Every phase of opening row 30 occurs in the attempt. -/
theorem opening_thirty_memberX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (phase : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k,.opening,B40+9+phase.val) ∧
      ((openingRow10 g 30).reads)[phase.val]? = some (ev.ra.2,ev.val) := by
  intro g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have variant : (attemptData7 (backbone21 s).data k st).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp G.precheck).1
  obtain ⟨b0,b1,b2,b3,start,first,salts,tree,second,row,before,payload⟩ :=
    opening_thirty_blockX H s k st pub q variant
  obtain ⟨c0,c1,c2,st0,first',facts⟩ := opening_first_answersX t G k st reached pub q
  have eqs := first.symm.trans first'
  have eq2 : b2 = c2 := by
    have h := congrArg (fun l : List Block5 => l[2]?) eqs
    simpa using h
  have c2facts := facts ⟨2,by omega⟩
  change c2.row = 29 ∧ g.payload10 29 = c2.payload ∧ c2.before = g.answer10 88 ∧
    c2.absorbed = g.answer10 89 ∧ c2.squeezed = g.answer10 90 ∧ c2.advanced = g.answer10 91 at c2facts
  have hbefore : b3.before = g.answer10 91 := before.trans (eq2 ▸ c2facts.2.2.2.2.2)
  have pay : g.payload10 30 = b3.payload := by
    have pred : (fun p : PublishedRecord8 => decide (p.row = 30)) = (fun p => p.row == 30) := by
      funext p; by_cases eq : p.row = 30 <;> simp [eq]
    change ((pub.records.find? (fun p => decide (p.row = 30))).map PublishedRecord8.payload).getD [] = _
    rw [pred]
    exact payload
  have firstLen : q.op.first.length = 3 := by rw [first]; rfl
  have vals : ∀ p : Fin 3, ∃ ev ∈ G.g.evs, b3.reads[p.val]? = some (ev.ra.2,ev.val) ∧ ev.val = g.answer10 (92+p.val) := by
    intro p
    obtain ⟨ev,he,lab,read,ans⟩ := opening_thirty_phaseX t G k st reached pub q b3 start firstLen salts tree second p
    exact ⟨ev,he,read,ans⟩
  obtain ⟨e0,_,r0,v0⟩ := vals ⟨0,by omega⟩
  obtain ⟨e1,_,r1,v1⟩ := vals ⟨1,by omega⟩
  obtain ⟨e2,_,r2,v2⟩ := vals ⟨2,by omega⟩
  have x0 := congrArg (Option.map Prod.snd) r0
  have x1 := congrArg (Option.map Prod.snd) r1
  have x2 := congrArg (Option.map Prod.snd) r2
  simp only [Block5.reads,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.some.injEq] at x0 x1 x2
  have absorbed : b3.absorbed = g.answer10 92 := by simpa [Block5.reads] using x0.trans v0
  have squeezed : b3.squeezed = g.answer10 93 := by simpa [Block5.reads] using x1.trans v1
  have advanced : b3.advanced = g.answer10 94 := by simpa [Block5.reads] using x2.trans v2
  have equal : (openingRow10 g 30).reads = b3.reads := by
    simp only [openingRow10,Block5.reads,show (30:Nat) ≠ 27 by omega,if_false,
      ← hbefore, ← pay, ← absorbed, ← squeezed, ← advanced, row]
  obtain ⟨ev,he,lab,read,ans⟩ := opening_thirty_phaseX t G k st reached pub q b3 start firstLen salts tree second phase
  exact ⟨ev,he,lab,by rw [equal]; exact read⟩

#print axioms opening_thirty_memberX
end PTOP.ComposeReplayX
end
