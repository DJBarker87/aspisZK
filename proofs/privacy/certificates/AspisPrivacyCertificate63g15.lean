import AspisPrivacyCertificate63g14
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

/-- Every native query receipt value is its native transcript coordinate. -/
theorem native_query_receipt_values63 :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∃ qr : QueryReceipt5, stage_added.op.queries = some qr ∧ qr.before = g.answer10 94 ∧
      qr.payload = g.payload10 31 ∧ qr.absorbed = g.answer10 95 ∧
      qr.pairs = pairsAnswers5 H 8 qr.absorbed ∧
      (∀ i, i < 8 → ∀ p, qr.pairs[i]? = some p →
        p.squeezed = g.answer10 (96+2*i) ∧ p.advanced = g.answer10 (97+2*i)) := by
  intro g
  have variant : (attemptData7 (backbone21 s).data k target).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
  obtain ⟨b,qr,start,first,salts,tree,second,query,qbefore,pairs,qlen,payload,accepted⟩ :=
    opening_query_receiptX H s k target pub stage_added variant
  have event (n : Nat) (hn : n < 17) := native_query_phase63 H s store precheck_added k target reached_added pub stage_added b qr start first salts tree second query n hn qlen
  obtain ⟨eb,br,bv,_⟩ := native_opening_thirty_phase63 H s store precheck_added k target reached_added pub stage_added b start first salts tree second ⟨2,by omega⟩
  have bv' : b.advanced = g.answer10 94 := by
    have h := congrArg (Option.map Prod.snd) br
    simp only [Block5.reads,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.some.injEq] at h
    simpa using h.trans bv
  obtain ⟨e0,r0,v0,_⟩ := event 0 (by omega)
  have root : qr.absorbed = g.answer10 95 := by
    have h := congrArg (Option.map Prod.snd) r0
    simp only [QueryReceipt5.reads,List.getElem?_cons_zero,Option.map_some,Option.some.injEq] at h
    simpa using h.trans v0
  have pay : qr.payload = g.payload10 31 := by
    have pred : (fun p : PublishedRecord8 => decide (p.row = 31)) = (fun p => p.row == 31) := by
      funext p; by_cases eq : p.row = 31 <;> simp [eq]
    change qr.payload = ((pub.records.find? (fun p => decide (p.row = 31))).map PublishedRecord8.payload).getD []
    rw [pred]
    exact payload.symm
  have plen : qr.pairs.length = 8 := by rw [pairs,pairsAnswers5_length]
  refine ⟨qr,query,qbefore.trans bv',pay,root,pairs,?_⟩
  intro i hi p seen
  have ib : i < qr.pairs.length := by omega
  have e : qr.pairs[i] = p := Option.some.inj ((List.getElem?_eq_getElem ib).symm.trans seen)
  have slot (ph : Fin 2) : qr.reads[1+2*i+ph.val]? = (p.reads)[ph.val]? := by
    rw [QueryReceipt5.reads, show 1+2*i+ph.val = Nat.succ (2*i+ph.val) by omega,
      List.getElem?_cons_succ,
      flatmap_fixed_slot36s Pair5.reads 2 (fun _ => rfl) qr.pairs i ph.val ib ph.isLt, e]
  obtain ⟨e1,r1,v1,_⟩ := event (1+2*i) (by omega)
  obtain ⟨e2,r2,v2,_⟩ := event (2+2*i) (by omega)
  have s1 := slot ⟨0,by omega⟩
  have s2 := slot ⟨1,by omega⟩
  have h1 := congrArg (Option.map Prod.snd) (s1.symm.trans r1)
  have s2' : qr.reads[2+2*i]? = p.reads[1]? := by
    simpa only [Fin.isValue,show 1+2*i+1 = 2+2*i by omega] using s2
  have h2 := congrArg (Option.map Prod.snd) (s2'.symm.trans r2)
  simp only [Pair5.reads,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.some.injEq] at h1 h2
  constructor
  · simpa only [show 95+(1+2*i) = 96+2*i by omega] using h1.trans v1
  · simpa only [show 95+(2+2*i) = 97+2*i by omega] using h2.trans v2

/-- The reconstructed scanner is the native publishing stage's scanner. -/
theorem native_scanner_receipt63 :
    stage_added.op.queries = some (scanner10 ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩) := by
  let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
  obtain ⟨qr,query,before,payload,root,pairs,vals⟩ := native_query_receipt_values63 H s store precheck_added k target reached_added pub stage_added
  have len : qr.pairs.length = 8 := by rw [pairs,pairsAnswers5_length]
  have point (i : Nat) (hi : i < 8) (p : Pair5) (seen : qr.pairs[i]? = some p) :
      p = scannerPair10 g i := by
    have pv := vals i hi p seen
    have seen' : (pairsAnswers5 H 8 qr.absorbed)[i]? = some p := by rw [← pairs]; exact seen
    have hb : p.before = g.answer10 (95+2*i) := by
      rcases pair_previousX H 8 qr.absorbed i p seen' with ⟨zero,first⟩ | ⟨prev,pos,seenprev,previous⟩
      · subst i
        simpa using first.trans root
      · have seenprev' : qr.pairs[i-1]? = some prev := by rw [pairs]; exact seenprev
        have prevval := (vals (i-1) (by omega) prev seenprev').2
        have idx : 97+2*(i-1) = 95+2*i := by omega
        rw [idx] at prevval
        exact previous.trans prevval
    cases p with
    | mk s0 s1 s2 =>
      change s0 = _ at hb
      change s1 = _ ∧ s2 = _ at pv
      simp only [scannerPair10]
      rw [hb,pv.1,pv.2]
  have reconstructed : qr.pairs = (List.range 8).map (scannerPair10 g) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,len]
    · intro i hi hj
      have ib : i < qr.pairs.length := by simpa using hi
      have seen : qr.pairs[i]? = some qr.pairs[i] := List.getElem?_eq_getElem ib
      simp only [List.getElem_map,List.getElem_range]
      exact point i (by omega) qr.pairs[i] seen
  have equal : scanner10 g = qr := by
    cases qr with
    | mk s0 p0 a0 ps =>
      simp only [scanner10, QueryReceipt5.mk.injEq] at *
      exact ⟨before.symm,payload.symm,root.symm,reconstructed.symm⟩
  rw [← equal] at query
  exact query

/-- Native scanner replay pairs are faithful and contained in the original call. -/
theorem native_scanner63 :
    let g : GamePublication := ⟨pub,transcriptAnswersX (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)⟩
    ∀ e ∈ (scanner10 g).reads,
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro g e member_added
  have variant : (attemptData7 (backbone21 s).data k target).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp precheck_added).1
  obtain ⟨b,qr,start,first,salts,tree,second,query,before,pairs,qlen,payload,accepted⟩ :=
    opening_query_receiptX H s k target pub stage_added variant
  have qscanner := native_scanner_receipt63 H s store precheck_added k target reached_added pub stage_added
  have eq : qr = scanner10 g := Option.some.inj (query.symm.trans qscanner)
  rw [← eq] at member_added
  obtain ⟨i,ib,hit⟩ := List.getElem_of_mem member_added
  have bound : i < 17 := by omega
  obtain ⟨e0,read,_,both⟩ := native_query_phase63 H s store precheck_added k target reached_added pub stage_added b qr start first salts tree second query i bound qlen
  have rd : qr.reads[i]? = some e := by rw [List.getElem?_eq_getElem ib,hit]
  have eq : e = e0 := Option.some.inj (rd.symm.trans read)
  rw [eq]
  exact both

end Native
#print axioms native_query_receipt_values63
#print axioms native_scanner_receipt63
#print axioms native_scanner63
end PTOP.AspisPrivacyCertificate62
end
