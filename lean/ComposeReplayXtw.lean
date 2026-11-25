import ComposeReplayXtv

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


/-- ADDED variant hypothesis identifies the row-30 receipt and preceding lengths. -/
theorem opening_thirty_blockX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (variant_added : (attemptData7 (backbone21 s).data k st).variant = 2) :
    ∃ b0 b1 b2 b3 : Block5,
      q.op.start.length = 1 ∧ q.op.first = [b0,b1,b2] ∧ q.op.saltReads.length = 2*2^18 ∧
      (sreads s.publicInput q.op.tree).length = PModel.offset 18 19 ∧ q.op.second = some b3 ∧
      b3.row = 30 ∧ b3.before = b2.advanced ∧ recordPayload23 pub 30 = b3.payload := by
  let s7 := attemptInput27 H s k st
  let d := attemptData7 (backbone21 s).data k st
  let m := mat50 s7 d q.ready q.sem q.sc q.circ
  obtain ⟨ctx,seed,w,word,hop,hw,he,hfirst,hsecond,hquery,htree⟩ := stage_ops50 H s7 d pub q variant_added
  let b0 := gBlock24 s7.arith5 m s.publicInput H q.circ.state
  let b1 := kBlock24 s7.arith5 m s.publicInput H q.circ.state
  let b2 := a0Block24 s7.arith5 m s.publicInput H q.circ.state w
  let b3 := a1Block24 s7.arith5 m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word
  let qr := queryReceipt24 s7.arith5 m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word
  have hclosed := hop
  rw [openingCode_eval] at hclosed
  dsimp only at hclosed
  change q.op = closedOpening6 s7.arith5 m s.publicInput H 2 q.circ.state (nonceId d.coins.1) ctx seed at hclosed
  have success : (closedOpening6 s7.arith5 m s.publicInput H 2 q.circ.state (nonceId d.coins.1) ctx seed).cut = .success := by
    rw [← hclosed]; exact q.op_cut
  have fields := opening_fields40 s7.arith5 m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word hw he success
  have start : q.op.start.length = 1 := by rw [hclosed,fields.1]; rfl
  have salts : q.op.saltReads.length = 2*2^18 := by rw [hclosed]; exact fields.2.1
  have tree : (sreads s.publicInput q.op.tree).length = PModel.offset 18 19 := by
    rw [htree]; exact fold_tree_len40 _ _ _
  have payloads := assemble_late24 (body27 H s7 d).2 q.op q.received.queries b0 b1 b2 b3 qr
    hfirst hsecond hquery ⟨rfl,rfl,rfl,rfl⟩ (stage_earlier27 H s7 d pub q)
  have hp := congrArg (fun p => recordPayload23 p 30) q.publication
  exact ⟨b0,b1,b2,b3,start,hfirst,salts,tree,hsecond,rfl,rfl,hp.trans payloads.2.2.2.1⟩

#print axioms opening_thirty_blockX
end PTOP.ComposeReplayX
end
