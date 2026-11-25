import AspisPrivacyCertificate63g11
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX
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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


section Native
variable {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target) pub)

attribute [local irreducible] PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
include precheck_added reached_added stage_added

/-- Three native first opening blocks reconstructed from their native coordinates. -/
theorem native_opening_first_answers63 :
    ∃ b0 b1 b2 : Block5,
      let a := (OpeningFrame5.start 2 stage_added.circ.state).address
      let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
      stage_added.op.start = [(a,H a)] ∧ stage_added.op.first = [b0,b1,b2] ∧
      (∀ i : Fin 3, let b := if i.val = 0 then b0 else if i.val = 1 then b1 else b2
        b.row = 27+i.val ∧ g.payload10 (27+i.val) = b.payload ∧
        b.before = g.answer10 (82+3*i.val) ∧ b.absorbed = g.answer10 (83+3*i.val) ∧
        b.squeezed = g.answer10 (84+3*i.val) ∧ b.advanced = g.answer10 (85+3*i.val)) := by
  let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
  let a := (OpeningFrame5.start 2 stage_added.circ.state).address
  have variant : (attemptData7 (backbone21 s).data k target).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
  obtain ⟨b0,b1,b2,start,first,hb0,hb1,hb2,hr0,hr1,hr2,hp0,hp1,hp2⟩ := opening_first_blocksX H s k target pub stage_added variant
  have evs : ∀ i : Fin 3, ∀ phase : Fin 3,
      ∃ e : Bytes × State, (if i.val = 0 then b0 else if i.val = 1 then b1 else b2).reads[phase.val]? = some e ∧
        e.2 = g.answer10 (83+3*i.val+phase.val) := by
    intro i phase
    obtain ⟨e,rd,ans,_⟩ := native_opening_first_phase63 H s store precheck_added k target reached_added pub stage_added (a,H a) b0 b1 b2 start first i phase
    exact ⟨e,rd,ans⟩
  have vals : ∀ i : Fin 3, let b := if i.val = 0 then b0 else if i.val = 1 then b1 else b2
      b.absorbed = g.answer10 (83+3*i.val) ∧ b.squeezed = g.answer10 (84+3*i.val) ∧
      b.advanced = g.answer10 (85+3*i.val) := by
    intro i b
    have f (phase : Fin 3) := evs i phase
    obtain ⟨e0,r0,v0⟩ := f ⟨0,by omega⟩
    obtain ⟨e1,r1,v1⟩ := f ⟨1,by omega⟩
    obtain ⟨e2,r2,v2⟩ := f ⟨2,by omega⟩
    have x0 := congrArg (Option.map Prod.snd) r0
    have x1 := congrArg (Option.map Prod.snd) r1
    have x2 := congrArg (Option.map Prod.snd) r2
    simp only [Block5.reads, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.some.injEq] at x0 x1 x2
    change b.absorbed = e0.2 at x0
    change b.squeezed = e1.2 at x1
    change b.advanced = e2.2 at x2
    have n1 : 83+3*i.val+1 = 84+3*i.val := by omega
    have n2 : 83+3*i.val+2 = 85+3*i.val := by omega
    refine ⟨?_,?_,?_⟩
    · simpa using x0.trans v0
    · simpa only [Fin.isValue,n1] using x1.trans v1
    · simpa only [Fin.isValue,n2] using x2.trans v2
  have startValue := (native_opening_start63 H s store precheck_added k target reached_added pub stage_added).1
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

/-- Each first opening row replay pair is faithful and contained in the native call. -/
theorem native_opening_first63 (i : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∀ e ∈ (openingRow10 g (27+i.val)).reads,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g e member_added
  obtain ⟨b0,b1,b2,start,first,facts⟩ := native_opening_first_answers63 H s store precheck_added k target reached_added pub stage_added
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
  rw [equal] at member_added
  obtain ⟨j,jb,hit⟩ := List.getElem_of_mem member_added
  have jlt : j < 3 := by simpa [Block5.reads] using jb
  let phase : Fin 3 := ⟨j,jlt⟩
  obtain ⟨e0,read,_,both⟩ := native_opening_first_phase63 H s store precheck_added k target reached_added pub stage_added _ b0 b1 b2 start first i phase
  have rd : b.reads[phase.val]? = some e := by rw [List.getElem?_eq_getElem jb,hit]
  have eq : e = e0 := Option.some.inj (rd.symm.trans read)
  rw [eq]
  exact both

end Native
#print axioms native_opening_first_answers63
#print axioms native_opening_first63
end PTOP.AspisPrivacyCertificate62
end
