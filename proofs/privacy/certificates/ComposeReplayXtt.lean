import ComposeReplayXts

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


/-- The first three opening blocks have the attempt's decoded answers. -/
theorem opening_first_answersX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    ∃ b0 b1 b2 : Block5,
      let a := (OpeningFrame5.start 2 q.circ.state).address
      let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
        (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
      q.op.start = [(a,(sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) a)] ∧
      q.op.first = [b0,b1,b2] ∧
      (∀ i : Fin 3, let b := if i.val = 0 then b0 else if i.val = 1 then b1 else b2
        b.row = 27+i.val ∧ g.payload10 (27+i.val) = b.payload ∧
        b.before = g.answer10 (82+3*i.val) ∧
        b.absorbed = g.answer10 (83+3*i.val) ∧
        b.squeezed = g.answer10 (84+3*i.val) ∧ b.advanced = g.answer10 (85+3*i.val)) := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
    (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
  let a := (OpeningFrame5.start 2 q.circ.state).address
  have variant : (attemptData7 (backbone21 s).data k st).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp G.precheck).1
  obtain ⟨b0,b1,b2,start,first,hb0,hb1,hb2,hr0,hr1,hr2,hp0,hp1,hp2⟩ := opening_first_blocksX H s k st pub q variant
  have evs : ∀ i : Fin 3, ∀ phase : Fin 3,
      ∃ ev ∈ G.g.evs, (if i.val = 0 then b0 else if i.val = 1 then b1 else b2).reads[phase.val]? = some (ev.ra.2,ev.val) ∧
        ev.val = g.answer10 (83+3*i.val+phase.val) := by
    intro i phase
    obtain ⟨ev,he,lab,rd,ans⟩ := opening_first_phaseX t G k st reached pub q (a,H a) b0 b1 b2 start first i phase
    exact ⟨ev,he,rd,ans⟩
  have vals : ∀ i : Fin 3, let b := if i.val = 0 then b0 else if i.val = 1 then b1 else b2
      b.absorbed = g.answer10 (83+3*i.val) ∧ b.squeezed = g.answer10 (84+3*i.val) ∧
      b.advanced = g.answer10 (85+3*i.val) := by
    intro i b
    have f (phase : Fin 3) := evs i phase
    obtain ⟨e0,_,r0,v0⟩ := f ⟨0,by omega⟩
    obtain ⟨e1,_,r1,v1⟩ := f ⟨1,by omega⟩
    obtain ⟨e2,_,r2,v2⟩ := f ⟨2,by omega⟩
    have x0 := congrArg (Option.map Prod.snd) r0
    have x1 := congrArg (Option.map Prod.snd) r1
    have x2 := congrArg (Option.map Prod.snd) r2
    simp only [Block5.reads, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.some.injEq] at x0 x1 x2
    change b.absorbed = e0.val at x0
    change b.squeezed = e1.val at x1
    change b.advanced = e2.val at x2
    have n1 : 83+3*i.val+1 = 84+3*i.val := by omega
    have n2 : 83+3*i.val+2 = 85+3*i.val := by omega
    refine ⟨?_,?_,?_⟩
    · simpa using x0.trans v0
    · simpa only [Fin.isValue,n1] using x1.trans v1
    · simpa only [Fin.isValue,n2] using x2.trans v2
  obtain ⟨e,he,lab,pair⟩ := opening_start_memberX t G k st reached pub q
  have final := arithmetic_final_stateX t G k st reached pub q
  change ((OpeningFrame5.start 2 (g.answer10 81)).address,g.answer10 82) = (e.ra.2,e.val) at pair
  change g.answer10 81 = q.circ.state at final
  rw [final] at pair
  have address := congrArg Prod.fst pair
  have value := congrArg Prod.snd pair
  change a = e.ra.2 at address
  change g.answer10 82 = e.val at value
  have hash := hash_events38 s store sigma (fun (_ : Nat) ra => rhoT38 s store t ra) G.g G.hg e he
  change H e.ra.2 = e.val at hash
  rw [← address, ← value] at hash
  have startValue : g.answer10 82 = H a := hash.symm
  have pred (r : Nat) : (fun p : PublishedRecord8 => decide (p.row = r)) = (fun p => p.row == r) := by
    funext p; by_cases eq : p.row = r <;> simp [eq]
  have pay (r : Nat) : g.payload10 r = recordPayload23 pub r := by
    change ((pub.records.find? (fun p => decide (p.row = r))).map PublishedRecord8.payload).getD [] = _
    rw [pred]; rfl
  have v0 := vals ⟨0,by omega⟩
  have v1 := vals ⟨1,by omega⟩
  have v2 := vals ⟨2,by omega⟩
  change b0.absorbed = g.answer10 83 ∧ b0.squeezed = g.answer10 84 ∧ b0.advanced = g.answer10 85 at v0
  change b1.absorbed = g.answer10 86 ∧ b1.squeezed = g.answer10 87 ∧ b1.advanced = g.answer10 88 at v1
  change b2.absorbed = g.answer10 89 ∧ b2.squeezed = g.answer10 90 ∧ b2.advanced = g.answer10 91 at v2
  refine ⟨b0,b1,b2,start,first,?_⟩
  intro i
  fin_cases i
  · change b0.row = 27 ∧ g.payload10 27 = b0.payload ∧ b0.before = g.answer10 82 ∧ _
    exact ⟨hr0,(pay 27).trans hp0,hb0.trans startValue.symm,v0⟩
  · change b1.row = 28 ∧ g.payload10 28 = b1.payload ∧ b1.before = g.answer10 85 ∧ _
    exact ⟨hr1,(pay 28).trans hp1,hb1.trans v0.2.2,v1⟩
  · change b2.row = 29 ∧ g.payload10 29 = b2.payload ∧ b2.before = g.answer10 88 ∧ _
    exact ⟨hr2,(pay 29).trans hp2,hb2.trans v1.2.2,v2⟩

#print axioms opening_first_answersX
end PTOP.ComposeReplayX
end
