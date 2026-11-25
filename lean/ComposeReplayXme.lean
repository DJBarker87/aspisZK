import ComposeReplayXmd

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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


/-- The C2 path for every published query consists of global attempt events. -/
theorem c2_path_memberX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k target)
    (pub : Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k target)
      (attemptData7 (backbone21 s).data k target) pub)
    (i : Nat) (hi : i ∈ q.received.queries) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    let es := (body27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target)).2.priorResult.priorCall.privateRun.events ++ q.op.tree
    ∀ e ∈ pathReadsX s.publicInput (trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2)
      .prefixTranscript (2*2^18+6) (openingData8 es .C2 i),
      ∃ ev ∈ G.g.evs, ev.ra.1.1 = k ∧ ev.ra.2 = e.1 ∧ ev.val = e.2 := by
  intro H es
  let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) q.ready q.sem.helper
    (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))
  let tr := trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2
  let P : Bytes × State → Prop := fun e => ∃ ev ∈ G.g.evs, ev.ra.1.1 = k ∧ ev.ra.2 = e.1 ∧ ev.val = e.2
  have hb : i < 2^18 := (queries_bound49 H s k target pub q i hi).1
  obtain ⟨_, leaves, nodes⟩ := c2_events49 H s k target pub q
  have shape := openingData8_eq49 es .C2 i hb ⟨0xf1, d.payload i, d.salt i, PModel.leafWord s.publicInput (Semantic.c2Hash H) d i⟩
    (fun l idx => PModel.foldRow s.publicInput (Semantic.c2Hash H) d l idx) (leaves i hb)
    (tree_nodes49 es .C2 s.publicInput (Semantic.c2Hash H) d 0xf1 leaves nodes)
  rw [shape]
  apply path_tree_memberX s.publicInput tr .prefixTranscript (2*2^18+6) H d .c2 .C2 i hb P
  · intro l idx hl hidx
    have bound := offset_lt49 l idx hl hidx
    rw [show 2*2^18+6 + PModel.offset 18 l + idx = 2*2^18+6 + (PModel.offset 18 l + idx) by omega]
    dsimp only [tr]
    rw [trAt50_eq s store t k .prefixTranscript _ (tr_prefix2_50 _ bound).1 (tr_prefix2_50 _ bound).2]
    exact (c2_fold49 G k target reached pub q l idx hl hidx).symm
  · intro l idx hl hidx
    obtain ⟨ev, mem, label, addr, val⟩ := c2_slice_eventX t G k target reached pub q l idx hl hidx
    refine ⟨ev, mem, congrArg Prod.fst label, addr, ?_⟩
    simpa [tr, Nat.add_assoc] using val

#print axioms c2_path_memberX
end PTOP.ComposeReplayX
end
