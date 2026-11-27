import AspisPrivacyCertificate63g15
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

/-- The native rho block starts at the reconstructed native scanner outcome. -/
theorem native_stage_rho63 :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∃ rho : Block5, stage_added.op.rho = some rho ∧ rho.row = 32 ∧ rho.payload = [] ∧
      rho.before = (match (scanner10 g).outcome with | .accepted _ state => state | .exhausted _ => zero) := by
  intro g
  let s7 := attemptInput27 H s k target
  let d := attemptData7 (backbone21 s).data k target
  let m := mat50 s7 d stage_added.ready stage_added.sem stage_added.sc stage_added.circ
  have variant : d.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
  obtain ⟨ctx,seed,w,word,hop,hw,he,hfirst,hsecond,hquery,htree⟩ := stage_ops50 H s7 d pub stage_added variant
  let qr := queryReceipt24 s7.arith5 m s.publicInput H stage_added.circ.state (nonceId d.coins.1) ctx seed w word
  have scanner := native_scanner_receipt63 H s store precheck_added k target reached_added pub stage_added
  have equal : qr = scanner10 g := Option.some.inj (hquery.symm.trans scanner)
  have hclosed := hop
  rw [openingCode_eval] at hclosed
  dsimp only at hclosed
  change stage_added.op = closedOpening6 s7.arith5 m s.publicInput H 2 stage_added.circ.state (nonceId d.coins.1) ctx seed at hclosed
  have success : (closedOpening6 s7.arith5 m s.publicInput H 2 stage_added.circ.state (nonceId d.coins.1) ctx seed).cut = .success := by
    rw [← hclosed]; exact stage_added.op_cut
  obtain ⟨ps,last,accepted⟩ := opening_accepted40 s7.arith5 m s.publicInput H stage_added.circ.state (nonceId d.coins.1) ctx seed w word hw he success
  have scan : (scanner10 g).outcome = .accepted ps last := by rw [← equal]; exact accepted
  have rho := closed_rho_blockX s7.arith5 m s.publicInput H stage_added.circ.state (nonceId d.coins.1) ctx seed w word hw he ps last accepted
  refine ⟨blockAnswers5 H last 32 [], ?_, rfl, rfl, ?_⟩
  · rw [hclosed]; exact rho
  · rw [scan]; rfl

/-- Native rho phase. ADDED receipt-shape premises name the literal source segments. -/
theorem native_rho_phase63 (b : Block5) (qr : QueryReceipt5) (rho : Block5)
    (start_added : stage_added.op.start.length = 1) (first_added : stage_added.op.first.length = 3)
    (salts_added : stage_added.op.saltReads.length = 2*2^18)
    (tree_added : (sreads s.publicInput stage_added.op.tree).length = PModel.offset 18 19)
    (second_added : stage_added.op.second = some b) (query_added : stage_added.op.queries = some qr)
    (length_added : qr.reads.length = 17) (rho_added : stage_added.op.rho = some rho) (phase : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∃ e : Bytes × State, rho.reads[phase.val]? = some e ∧ e.2 = g.answer10 (112+phase.val) ∧
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g
  have slot := opening_rho_slotX H s k target pub stage_added b qr rho start_added first_added salts_added tree_added
    second_added query_added length_added rho_added phase
  obtain ⟨⟨a,v⟩,hit⟩ : ∃ e, rho.reads[phase.val]? = some e := by fin_cases phase <;> simp [Block5.reads]
  rw [hit] at slot
  refine ⟨(a,v),hit,?_,native_slot_pair63 H s store precheck_added k target reached_added pub stage_added .opening (Or.inr (Or.inr rfl)) _ _ slot⟩
  rw [rho_answer_coordinateX pub _ phase]
  exact (native_slot_value63 H s store precheck_added k target reached_added .opening (Or.inr (Or.inr rfl)) _ _ slot).symm

/-- Native rho replay pairs are faithful and contained in the original call. -/
theorem native_rho63 :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∀ e ∈ (rhoRow10 g).reads,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g e member_added
  have variant : (attemptData7 (backbone21 s).data k target).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
  obtain ⟨b,qr,start,first,salts,tree,second,query,before,pairs,qlen,payload,accepted⟩ :=
    opening_query_receiptX H s k target pub stage_added variant
  obtain ⟨rho,hrho,row,pay,hbefore⟩ := native_stage_rho63 H s store precheck_added k target reached_added pub stage_added
  have vals : ∀ p : Fin 3, ∃ e : Bytes × State, rho.reads[p.val]? = some e ∧ e.2 = g.answer10 (112+p.val) := by
    intro p
    obtain ⟨e,rd,ans,_⟩ := native_rho_phase63 H s store precheck_added k target reached_added pub stage_added b qr rho start first salts tree second query qlen hrho p
    exact ⟨e,rd,ans⟩
  obtain ⟨e0,r0,v0⟩ := vals ⟨0,by omega⟩
  obtain ⟨e1,r1,v1⟩ := vals ⟨1,by omega⟩
  obtain ⟨e2,r2,v2⟩ := vals ⟨2,by omega⟩
  have x0 := congrArg (Option.map Prod.snd) r0
  have x1 := congrArg (Option.map Prod.snd) r1
  have x2 := congrArg (Option.map Prod.snd) r2
  simp only [Block5.reads,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.some.injEq] at x0 x1 x2
  have absorbed : rho.absorbed = g.answer10 112 := by simpa using x0.trans v0
  have squeezed : rho.squeezed = g.answer10 113 := by simpa using x1.trans v1
  have advanced : rho.advanced = g.answer10 114 := by simpa using x2.trans v2
  change rho.before = (match (scanner10 g).outcome with | .accepted _ state => state | .exhausted _ => zero) at hbefore
  have equal : (rhoRow10 g).reads = rho.reads := by
    simp only [rhoRow10,Block5.reads, ← pay, ← absorbed, ← squeezed, ← advanced, row]
    cases hs : (scanner10 g).outcome <;> simp only [hs] at hbefore ⊢ <;> rw [hbefore]
  rw [equal] at member_added
  obtain ⟨j,jb,hit⟩ := List.getElem_of_mem member_added
  have jlt : j < 3 := by simpa [Block5.reads] using jb
  let phase : Fin 3 := ⟨j,jlt⟩
  obtain ⟨e0,read,_,both⟩ := native_rho_phase63 H s store precheck_added k target reached_added pub stage_added b qr rho start first salts tree second query qlen hrho phase
  have rd : rho.reads[phase.val]? = some e := by rw [List.getElem?_eq_getElem jb,hit]
  have eq : e = e0 := Option.some.inj (rd.symm.trans read)
  rw [eq]
  exact both

end Native
#print axioms native_stage_rho63
#print axioms native_rho_phase63
#print axioms native_rho63
end PTOP.AspisPrivacyCertificate62
end
