import ComposeReplayXui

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


/-- The native final rho block starts at the reconstructed scanner outcome. -/
theorem stage_rho_blockX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    ∃ rho : Block5, q.op.rho = some rho ∧ rho.row = 32 ∧ rho.payload = [] ∧
      rho.before = (match (scanner10 g).outcome with | .accepted _ state => state | .exhausted _ => zero) := by
  intro g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let s7 := attemptInput27 H s k st
  let d := attemptData7 (backbone21 s).data k st
  let m := mat50 s7 d q.ready q.sem q.sc q.circ
  have variant : d.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp G.precheck).1
  obtain ⟨ctx,seed,w,word,hop,hw,he,hfirst,hsecond,hquery,htree⟩ := stage_ops50 H s7 d pub q variant
  let qr := queryReceipt24 s7.arith5 m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word
  have scanner := scanner_receiptX t G k st reached pub q
  have equal : qr = scanner10 g := Option.some.inj (hquery.symm.trans scanner)
  have hclosed := hop
  rw [openingCode_eval] at hclosed
  dsimp only at hclosed
  change q.op = closedOpening6 s7.arith5 m s.publicInput H 2 q.circ.state (nonceId d.coins.1) ctx seed at hclosed
  have success : (closedOpening6 s7.arith5 m s.publicInput H 2 q.circ.state (nonceId d.coins.1) ctx seed).cut = .success := by
    rw [← hclosed]; exact q.op_cut
  obtain ⟨ps,last,accepted⟩ := opening_accepted40 s7.arith5 m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word hw he success
  have scan : (scanner10 g).outcome = .accepted ps last := by rw [← equal]; exact accepted
  have rho := closed_rho_blockX s7.arith5 m s.publicInput H q.circ.state (nonceId d.coins.1) ctx seed w word hw he ps last accepted
  refine ⟨blockAnswers5 H last 32 [], ?_, rfl, rfl, ?_⟩
  · rw [hclosed]; exact rho
  · rw [scan]; rfl

#print axioms stage_rho_blockX
end PTOP.ComposeReplayX
end
