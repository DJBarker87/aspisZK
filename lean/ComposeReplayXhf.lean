import ComposeReplayXhe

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


theorem start_site_uniqueX (b : Block33) (i : Nat) (h : site33 b i = .semanticStart) :
    b = .prefixTranscript ∧ i = PVSim.PModel.offset 18 19 := by
  have cnt := height18_count36s
  cases b <;> simp only [site33, saltSite33, treeSite33, prefixSite33, openingSite33] at h
  all_goals first
    | (exfalso; (try split_ifs at h) <;> (try simp at h) <;> omega)
    | (refine ⟨rfl, ?_⟩; split_ifs at h <;> simp at h <;> omega)

/-- The semantic start read is present with its TC-coordinate answer. -/
theorem transcript_start_memberX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    let a := startAddrX H s k st q.ready
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .prefixTranscript, PModel.offset 18 19) ∧ ev.ra.2 = a ∧
      ev.val = tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 .prefixTranscript (PModel.offset 18 19) := by
  intro H a
  have slot := prefix_start_slotX H s k st q.ready q.accepted
  have site := prefix_start_site36s
  apply tc_slot_readbackX t G k st reached .prefixTranscript (Or.inl rfl) _ a (H a) slot .semanticStart
  · exact semantic_start_shape35 s.publicInput _
  · decide
  · rw [site]; decide
  · rw [site]; decide
  · intro b i hh
    rw [site] at hh
    exact start_site_uniqueX b i hh
  · simp only [tcIndex33, site]

#print axioms transcript_start_memberX
end PTOP.ComposeReplayX
end
