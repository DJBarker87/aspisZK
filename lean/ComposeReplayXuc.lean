import ComposeReplayXub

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


/-- ADDED variant hypothesis identifies the native query receipt and its published payload. -/
theorem opening_query_receiptX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (variant_added : (attemptData7 (backbone21 s).data k st).variant = 2) :
    ∃ b : Block5, ∃ qr : QueryReceipt5,
      q.op.start.length = 1 ∧ q.op.first.length = 3 ∧ q.op.saltReads.length = 2*2^18 ∧
      (sreads s.publicInput q.op.tree).length = PModel.offset 18 19 ∧ q.op.second = some b ∧
      q.op.queries = some qr ∧ qr.before = b.advanced ∧
      qr.pairs = pairsAnswers5 H 8 qr.absorbed ∧ qr.reads.length = 17 ∧
      recordPayload23 pub 31 = qr.payload ∧ ∃ ps finalState, qr.outcome = .accepted ps finalState := by
  let s7 := attemptInput27 H s k st
  let d := attemptData7 (backbone21 s).data k st
  let m := mat50 s7 d q.ready q.sem q.sc q.circ
  obtain ⟨b0,b1,b2,b3,start,first,salts,tree,second,row,before,payload⟩ :=
    opening_thirty_blockX H s k st pub q variant_added
  have firstLen : q.op.first.length = 3 := by rw [first]; rfl
  obtain ⟨ctx,seed,w,word,hop,hw,he,hfirst,hsecond,hquery,htree⟩ := stage_ops50 H s7 d pub q variant_added
  let nativeB := a1Block24 s7.arith5 m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word
  let qr := queryReceipt24 s7.arith5 m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word
  have beq : b3 = nativeB := Option.some.inj (second.symm.trans hsecond)
  have hclosed := hop
  rw [openingCode_eval] at hclosed
  dsimp only at hclosed
  change q.op = closedOpening6 s7.arith5 m s.publicInput H 2 q.circ.state (nonceId d.coins.1) ctx seed at hclosed
  have success : (closedOpening6 s7.arith5 m s.publicInput H 2 q.circ.state (nonceId d.coins.1) ctx seed).cut = .success := by
    rw [← hclosed]; exact q.op_cut
  have accepted := opening_accepted40 s7.arith5 m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word hw he success
  have qrlen : qr.reads.length = 17 := by unfold qr queryReceipt24; exact query_reads_len40 _ _ _
  have published := published_opening_payloadsX H s k st pub q variant_added
  obtain ⟨x0,x1,x2,x3,xq,xf,xs,xquery,l0,l1,l2,l3,p0,p1,p2,p3,pq⟩ := published
  have eq : qr = xq := Option.some.inj (hquery.symm.trans xquery)
  have p31 : recordPayload23 pub 31 = qr.payload := by rw [eq]; exact pq
  refine ⟨b3,qr,start,firstLen,salts,tree,second,hquery,?_,?_,qrlen,p31,accepted⟩
  · rw [beq]; rfl
  · rfl

#print axioms opening_query_receiptX
end PTOP.ComposeReplayX
end
