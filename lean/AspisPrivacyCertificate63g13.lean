import AspisPrivacyCertificate63g12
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

/-- Native row-30 phase. ADDED segment-shape premises are literal source-list facts. -/
theorem native_opening_thirty_phase63 (b : Block5)
    (start_added : stage_added.op.start.length = 1) (first_added : stage_added.op.first.length = 3)
    (salts_added : stage_added.op.saltReads.length = 2*2^18)
    (tree_added : (sreads s.publicInput stage_added.op.tree).length = PModel.offset 18 19)
    (second_added : stage_added.op.second = some b) (phase : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∃ e : Bytes × State, b.reads[phase.val]? = some e ∧ e.2 = g.answer10 (92+phase.val) ∧
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g
  have slot := opening_thirty_slotX H s k target pub stage_added b start_added first_added salts_added tree_added second_added phase
  obtain ⟨⟨a,v⟩,hit⟩ : ∃ e, b.reads[phase.val]? = some e := by fin_cases phase <;> simp [Block5.reads]
  rw [hit] at slot
  refine ⟨(a,v),hit,?_,native_slot_pair63 H s store precheck_added k target reached_added pub stage_added .opening (Or.inr (Or.inr rfl)) _ _ slot⟩
  have ans := opening_answer_coordinateX pub (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k) ⟨3,by omega⟩ phase
  change g.answer10 (92+phase.val) = _ at ans
  simp only [show ¬ (3:Nat) < 3 by omega,if_false] at ans
  rw [ans]
  exact (native_slot_value63 H s store precheck_added k target reached_added .opening (Or.inr (Or.inr rfl)) _ _ slot).symm

/-- The fourth opening block reconstructed from native answers is a native-call segment. -/
theorem native_opening_thirty63 :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∀ e ∈ (openingRow10 g 30).reads,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g e member_added
  have variant : (attemptData7 (backbone21 s).data k target).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
  obtain ⟨b0,b1,b2,b3,start,first,salts,tree,second,row,before,payload⟩ :=
    opening_thirty_blockX H s k target pub stage_added variant
  obtain ⟨c0,c1,c2,st0,first',facts⟩ := native_opening_first_answers63 H s store precheck_added k target reached_added pub stage_added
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
  have firstLen : stage_added.op.first.length = 3 := by rw [first]; rfl
  have vals : ∀ p : Fin 3, ∃ e : Bytes × State, b3.reads[p.val]? = some e ∧ e.2 = g.answer10 (92+p.val) := by
    intro p
    obtain ⟨e,read,ans,_⟩ := native_opening_thirty_phase63 H s store precheck_added k target reached_added pub stage_added b3 start firstLen salts tree second p
    exact ⟨e,read,ans⟩
  obtain ⟨e0,r0,v0⟩ := vals ⟨0,by omega⟩
  obtain ⟨e1,r1,v1⟩ := vals ⟨1,by omega⟩
  obtain ⟨e2,r2,v2⟩ := vals ⟨2,by omega⟩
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
  rw [equal] at member_added
  obtain ⟨j,jb,hit⟩ := List.getElem_of_mem member_added
  have jlt : j < 3 := by simpa [Block5.reads] using jb
  let phase : Fin 3 := ⟨j,jlt⟩
  obtain ⟨e0,read,_,both⟩ := native_opening_thirty_phase63 H s store precheck_added k target reached_added pub stage_added b3 start firstLen salts tree second phase
  have rd : b3.reads[phase.val]? = some e := by rw [List.getElem?_eq_getElem jb,hit]
  have eq : e = e0 := Option.some.inj (rd.symm.trans read)
  rw [eq]
  exact both

end Native
#print axioms native_opening_thirty_phase63
#print axioms native_opening_thirty63
end PTOP.AspisPrivacyCertificate62
end
