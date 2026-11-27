import ComposeReplayXud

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


/-- The native scanner's payload and answers come from the publication and attempt TC slice. -/
theorem query_receipt_valuesX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    ∃ qr : QueryReceipt5, q.op.queries = some qr ∧ qr.before = g.answer10 94 ∧
      qr.payload = g.payload10 31 ∧ qr.absorbed = g.answer10 95 ∧
      qr.pairs = pairsAnswers5 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) 8 qr.absorbed ∧
      (∀ i, i < 8 → ∀ p, qr.pairs[i]? = some p →
        p.squeezed = g.answer10 (96+2*i) ∧ p.advanced = g.answer10 (97+2*i)) := by
  intro g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have variant : (attemptData7 (backbone21 s).data k st).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp G.precheck).1
  obtain ⟨b,qr,start,first,salts,tree,second,query,qbefore,pairs,qlen,payload,accepted⟩ :=
    opening_query_receiptX H s k st pub q variant
  have event (n : Nat) (hn : n < 17) := opening_query_phaseX t G k st reached pub q b qr start first salts tree second query n hn qlen
  obtain ⟨eb,_,_,br,bv⟩ := opening_thirty_phaseX t G k st reached pub q b start first salts tree second ⟨2,by omega⟩
  have bv' : b.advanced = g.answer10 94 := by
    have h := congrArg (Option.map Prod.snd) br
    simp only [Block5.reads,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.some.injEq] at h
    simpa using h.trans bv
  obtain ⟨e0,_,_,r0,v0⟩ := event 0 (by omega)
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
  obtain ⟨e1,_,_,r1,v1⟩ := event (1+2*i) (by omega)
  obtain ⟨e2,_,_,r2,v2⟩ := event (2+2*i) (by omega)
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

#print axioms query_receipt_valuesX
end PTOP.ComposeReplayX
end
