import ComposeReplayXhm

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


/-- The thirteen post-C2 semantic rows read their own TC coordinates. -/
theorem later_semantic_coordinatesX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (i : Nat) (hi : i < 13) (phase : Fin 3) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    let d := attemptData7 (backbone21 s).data k st
    let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18)).2.1
    let messages := Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper)
    let a := semanticRowAddress36s H (startAddrX H s k st q.ready) messages (2+i) phase
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .prefixTranscript, B40+5+3*i+phase.val) ∧ ev.ra.2 = a ∧
      ev.val = tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1
        .prefixTranscript (B40+5+3*i+phase.val) := by
  intro H d c2 messages a
  let j := B40+5+3*i+phase.val
  let kd : Kind35 := if phase.val = 0 then semanticKind35 (2+i) else if phase.val = 1 then .squeeze else .advance
  have slot := semantic_later_slotsX H s k st pub q i hi phase
  have site : site33 .prefixTranscript j = .semantic (2+i) phase.val := by
    have h := site_prefix_pos40 (2+i) phase.val (by omega) phase.isLt
    simpa [j, posPrefix40, show ¬ 2+i < 2 by omega] using h
  have shape : Shape35 s.publicInput.pubBytes.length kd a := by
    fin_cases phase
    · change Shape35 _ (semanticKind35 (2+i)) (semanticAbsorbAddress _ _ _ _)
      exact semantic_shape35 _ _ _ _ _ (by omega) (semantic_prefix_payload_width35 _ _ _ (by omega))
    · change Shape35 _ .squeeze (challengeInput _)
      exact squeeze_shape35 _ _
    · change Shape35 _ .advance (advanceInput _)
      exact advance_shape35 _ _
  apply tc_slot_readbackX t G k st reached .prefixTranscript (Or.inl rfl) j a (H a) slot kd shape
  · fin_cases phase <;> simp [kd, semanticKind35] <;> split_ifs <;> simp
  · rw [site]; simp
  · rw [site]; simp
  · intro b j0 hh
    rw [site] at hh
    obtain ⟨hb, hj⟩ := site_prefix_row40 b j0 (2+i) phase.val (by omega) hh
    refine ⟨hb, ?_⟩
    simpa [j, show ¬ 2+i < 2 by omega] using hj
  · simp only [tcIndex33, site]

#print axioms later_semantic_coordinatesX
end PTOP.ComposeReplayX
end
