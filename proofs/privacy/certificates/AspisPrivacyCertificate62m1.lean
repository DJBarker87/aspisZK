import AspisPrivacyCertificate62m0

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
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


open PTOP.ComposeReplayX

theorem statement_native_event62 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k target)
    (pub : Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    ∃ ev ∈ G.g.evs, ev.ra.2 = s.publicInput.pubBytes ∧ ev.val = H s.publicInput.pubBytes := by
  intro H
  obtain ⟨p⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k target) s.publicInput q.ready q.accepted
  have member : (((k, Block33.statement, 0), s.publicInput.pubBytes), H s.publicInput.pubBytes) ∈
      (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1 := by
    unfold labelledPrelude36s
    rw [labelled_prelude_reads36s, p.secrets]
    exact List.mem_append_left _ (List.mem_cons_self)
  have attempt : (((k, Block33.statement, 0), s.publicInput.pubBytes), H s.publicInput.pubBytes) ∈
      (eval (nativeLabelHash36s H) (attempt33 s k target)).1 := by
    rw [labelled_attempt_reads36s]
    exact List.mem_append_left _ member
  have call := reached_labelled39 H s 8 0 store k target reached _ attempt
  have guard : guarded33 s store = call33 s 8 0 store := by unfold guarded33; rw [if_pos G.precheck]
  rw [← guard, labelled38 s store sigma (fun (_ : Nat) ra => rho ra) G.g G.hg] at call
  obtain ⟨ev, mem, eq⟩ := List.mem_map.mp call
  have h1 := congrArg Prod.fst eq
  exact ⟨ev, mem, congrArg Prod.snd h1, congrArg Prod.snd eq⟩

section Run
variable {C D : Type} {s : CallInputs21 C D} {store : Store}
  {sigma : ↥(sourceShared35 s store) → State}
  (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
  (k : Nat) (st : Store)
  (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
  (pub : Publication)
  (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
    (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
    (attemptData7 (backbone21 s).data k st) pub)

set_option hygiene false in
local notation "H" => sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
set_option quotPrecheck false in
set_option hygiene false in
local notation "L" => replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
  (tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)
  (trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2)

include reached q

/-- A reached publication includes the shared anchor read in its own trace. -/
theorem trace_anchor62 : traceHash62 (G.g.evs.map (fun ev => (ev.ra,ev.val)))
    s.publicInput.pubBytes = H s.publicInput.pubBytes := by
  obtain ⟨ev,he,ha,hv⟩ := statement_native_event62 G k st reached pub q
  have ht := traceHash_run62 G ev he
  rw [ha,hv] at ht
  exact ht

/-- The candidate-existence condition is discharged on every published
collision-free run, using membership from the composition lane. -/
theorem candidate_run62 : Candidate62 (G.g.evs.map (fun ev => (ev.ra,ev.val)))
    s.publicInput pub s.variant
    (traceHash62 (G.g.evs.map (fun ev => (ev.ra,ev.val))) s.publicInput.pubBytes)
    (s.data k).coins.1 (transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k%8,Nat.mod_lt _ (by omega)⟩).1)) := by
  rw [trace_anchor62 t G k st reached pub q]
  intro e he
  have eq := reconstruct_trace_eq62 t G k st reached pub q
  rw [eq] at he
  refine ⟨replay_trace_answers62 t G k st reached pub q e he,?_⟩
  obtain ⟨ev,hm,_,ha,hv⟩ := replayLogX_member t G k st reached pub q e he
  exact List.mem_map.mpr ⟨(ev.ra,ev.val),List.mem_map.mpr ⟨ev,hm,rfl⟩,Prod.ext ha hv⟩

/-- The internal selector emits exactly the X replay, including its ordering
and duplicate leaf prefix. No new lane premise occurs. -/
theorem selectReads_run62 : selectReads62 (G.g.evs.map (fun ev => (ev.ra,ev.val)))
    s.publicInput pub s.variant
    (traceHash62 (G.g.evs.map (fun ev => (ev.ra,ev.val))) s.publicInput.pubBytes)
    (s.data k).coins.1 = L := by
  rw [selectReads_eq62 _ _ _ _ _ _ _ (candidate_run62 t G k st reached pub q),
    trace_anchor62 t G k st reached pub q]
  exact reconstruct_trace_eq62 t G k st reached pub q

end Run
#print axioms statement_native_event62
#print axioms trace_anchor62
#print axioms candidate_run62
#print axioms selectReads_run62
end PTOP.AspisPrivacyCertificate62
end
