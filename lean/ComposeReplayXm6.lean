import ComposeReplayXm5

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


/-- Every bounded C2 coordinate supplies its native address and slice answer to a global event. -/
theorem c2_slice_eventX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k target)
    (pub : Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k target)
      (attemptData7 (backbone21 s).data k target) pub)
    (l idx : Nat) (hl : l ≤ 18) (hi : idx < PModel.width 18 l) :
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .prefixTranscript, 2*2^18+6+(PModel.offset 18 l + idx)) ∧
      ev.ra.2 = nativeTreeAddress36s s.publicInput
        (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) q.ready q.sem.helper
          (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) .c2 l idx ∧
      ev.val = trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .prefixTranscript (2*2^18+6+(PModel.offset 18 l + idx)) := by
  have hb := offset_lt49 l idx hl hi
  obtain ⟨l', hl', idx', hi', same, ev, mem, label, addr, value⟩ :=
    c2_tree_slot_globalX G k target reached pub q (PModel.offset 18 l + idx) hb
  obtain ⟨rfl, rfl⟩ := offset_inj49 18 l l' idx idx' hi hi' same
  refine ⟨ev, mem, label, addr, ?_⟩
  rw [value, c2_fold49 G k target reached pub q l idx hl hi]
  exact (trAt50_eq s store t k .prefixTranscript _ (tr_prefix2_50 _ hb).1 (tr_prefix2_50 _ hb).2).symm

#print axioms c2_slice_eventX
end PTOP.ComposeReplayX
end
