import ComposeReplayXhd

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


/-- ADDED named hypotheses specify the unique TC site and the actual native slot. -/
theorem tc_slot_readbackX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (b : Block33) (block_added : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening)
    (j : Nat) (a : Bytes) (v : State)
    (slot_added : (nativeAfterBlock36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st b)[j]? = some (a, v))
    (kd : Kind35) (shape_added : Shape35 s.publicInput.pubBytes.length kd a) (kind_added : kd ≠ .statement)
    (not_statement_added : site33 b j ≠ .statement) (not_precommit_added : site33 b j ≠ .precommit)
    (unique_added : ∀ b0 i0, site33 b0 i0 = site33 b j → b0 = b ∧ i0 = j)
    (tc_added : tcIndex33 (b,j)) :
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k,b,j) ∧ ev.ra.2 = a ∧
      ev.val = tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 b j := by
  obtain ⟨ev, hev, lab, addr, val⟩ := event_in_evs40 G k st reached b block_added j (a,v) slot_added
  have cover := slot_cover40 G k st reached b block_added j (a,v) slot_added
  have value := tc_slot_value40 G k st reached b block_added j a v slot_added kd shape_added kind_added
    not_statement_added not_precommit_added unique_added
  rw [rhoT38_tc40 t k b j cover tc_added, ← tcReader40_eq _ (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 b j cover tc_added] at value
  exact ⟨ev, hev, lab, addr, val.trans value⟩

#print axioms tc_slot_readbackX
end PTOP.ComposeReplayX
end
