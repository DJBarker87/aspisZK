import ComposeReplayXtb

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


/-- ADDED row-index hypothesis identifies the native row to read back. -/
theorem arithmetic_row_phaseX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub)
    (j : Nat) (hj : j < 12) (z : Row4) (seen_added : (q.sc.rows ++ q.circ.rows)[j]? = some z)
    (phase : Fin 3) :
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k,.arithmetic,3*j+phase.val) ∧
      (z.reads s.publicInput)[phase.val]? = some (ev.ra.2,ev.val) ∧
      ev.val = (⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
        (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩ : GamePublication).answer10 (46+3*j+phase.val) := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have bound : j < (q.sc.rows ++ q.circ.rows).length := List.getElem?_eq_some_iff.mp seen_added |>.1
  have hit : (q.sc.rows ++ q.circ.rows)[j] = z := Option.some.inj ((List.getElem?_eq_getElem bound).symm.trans seen_added)
  have slot : (sourceArithmetic36s H s k st).1[3*j+phase.val]? = some (rowSlotRead36s s.publicInput z phase) := by
    rw [stage_arithmetic_rowsX H s k st pub q,
      flatmap_fixed_slot36s _ 3 (fun _ => by rfl) _ j phase.val bound phase.isLt, hit]
    exact row_slot_read36s _ _ _
  obtain ⟨ev, hev, lab, addr, val⟩ := event_in_evs40 G k st reached .arithmetic (Or.inr (Or.inl rfl))
    (3*j+phase.val) (rowSlotRead36s s.publicInput z phase) slot
  have value := arithmetic_phase_valueX t G k st reached j hj phase _ _ slot
  refine ⟨ev,hev,lab,?_,?_⟩
  · have ee : rowSlotRead36s s.publicInput z phase = (ev.ra.2,ev.val) := Prod.ext addr.symm val.symm
    simpa only [ee] using row_slot_read36s s.publicInput z phase
  · rw [arithmetic_answer_coordinateX pub _ j hj phase, ← value]
    exact val

#print axioms arithmetic_row_phaseX
end PTOP.ComposeReplayX
end
