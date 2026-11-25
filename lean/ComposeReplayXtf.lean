import ComposeReplayXte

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


/-- ADDED row-index and payload hypotheses identify a reconstructed native row. -/
theorem arithmetic_row_readsX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (j : Nat) (hj : j < 12) (z : Row4) (seen_added : (q.sc.rows ++ q.circ.rows)[j]? = some z)
    (payload_added : semanticPayload10 ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩ (15+j) = (z.tag,z.payload)) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    (semanticRow10 g (15+j)).reads s.publicInput = z.reads s.publicInput := by
  intro g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have row := row_chain_row35 s.publicInput H 15 q.sem.state _ (stage_arithmetic_chainX H s k st pub q) j z seen_added
  have before := arithmetic_row_beforeX t G k st reached pub q j hj z seen_added
  have vals : ∀ phase : Fin 3, (rowSlotRead36s s.publicInput z phase).2 = g.answer10 (46+3*j+phase.val) := by
    intro phase
    obtain ⟨ev,hev,lab,reads,ans⟩ := arithmetic_row_phaseX t G k st reached pub q j hj z seen_added phase
    have he := Option.some.inj ((row_slot_read36s s.publicInput z phase).symm.trans reads)
    exact (congrArg Prod.snd he).trans ans
  have v0 := vals ⟨0,by omega⟩
  have v1 := vals ⟨1,by omega⟩
  have v2 := vals ⟨2,by omega⟩
  change z.absorbed = g.answer10 (46+3*j+0) at v0
  change z.squeezed = g.answer10 (46+3*j+1) at v1
  change z.advanced = g.answer10 (46+3*j+2) at v2
  change semanticPayload10 g (15+j) = (z.tag,z.payload) at payload_added
  change g.answer10 (45+3*j) = z.before at before
  have e0 : 3*(15+j) = 45+3*j := by omega
  have e1 : 1+3*(15+j) = 46+3*j+0 := by omega
  have e2 : 2+3*(15+j) = 46+3*j+1 := by omega
  have e3 : 3+3*(15+j) = 46+3*j+2 := by omega
  have e1a : 1+(45+3*j) = 46+3*j+0 := by omega
  have e2a : 2+(45+3*j) = 46+3*j+1 := by omega
  have e3a : 3+(45+3*j) = 46+3*j+2 := by omega
  simp only [semanticRow10, payload_added, Prod.fst, Prod.snd, Row4.reads,
    row, e0, e1, e2, e3, e1a, e2a, e3a, before, ← v0, ← v1, ← v2]

#print axioms arithmetic_row_readsX
end PTOP.ComposeReplayX
end
