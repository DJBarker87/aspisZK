import AspisPrivacyCertificate63g17
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate50P
open PTOP.ComposeReplayX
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


/-- The trace oracle is faithful on every native replay pair, from literal containment. -/
theorem native_replay_trace63 {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash)
    (k : Nat) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k pub) :
    ∀ e ∈ replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
      (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)
      (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k),
      traceHash62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 e.1 = e.2 := by
  intro e he
  have both := native_replay63 s store H k pub published_added e he
  obtain ⟨ev,hm,eq⟩ := List.mem_map.mp both.2
  change (ev.1.2,ev.2) = e at eq
  rw [← eq]
  exact traceHash_native_mem63 s store H ev hm

/-- The selector always has a native candidate on publishing runs and selects the native replay.
ADDED `published_added` names the observed branch only. -/
theorem native_select63 {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash)
    (k : Nat) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k pub) :
    let es := (eval (nativeLabelHash36s H) (guarded33 s store)).1
    selectReads62 es s.publicInput pub s.variant (traceHash62 es s.publicInput.pubBytes) (s.data k).coins.1 =
      replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
        (nativeReader62 es k) (nativeReader62 es k) := by
  intro es
  have anchor := native_anchor63 s store H k pub published_added
  have faithful := native_replay_trace63 s store H k pub published_added
  have reconstruct := reconstruct_eqX62 (traceHash62 es) s.publicInput pub s.variant
    (H s.publicInput.pubBytes) (s.data k).coins.1 (nativeReader62 es k) (nativeReader62 es k) faithful
  have candidate : Candidate62 es s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
      (transcriptAnswersX (nativeReader62 es k)) := by
    unfold Candidate62
    rw [reconstruct]
    intro e he
    exact ⟨faithful e he,(native_replay63 s store H k pub published_added e he).2⟩
  rw [anchor,selectReads_eq62 es s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1 _ candidate,reconstruct]

/-- The exact lead-confirmed native-emission identity holds on every native oracle run.
No guard, width, collision exclusion, library row or native-identity premise is added. -/
theorem realEmission63 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : RealEmissionRemaining62 s0 store publish0 := by
  intro c H
  let s := withCoins50 s0 c
  let r := eval (nativeLabelHash36s H) (guarded33 s store)
  change emit62 s publish0 r = nativeEmitX62 s publish0 H r
  cases branch : r.2.outcome with
  | published k pub =>
    have same := native_select63 s store H k pub branch
    simp only [emit62,nativeEmitX62,branch]
    split_ifs
    · rw [same]
    · rfl
  | terminal tag => simp only [emit62,nativeEmitX62,branch]
  | exhausted => simp only [emit62,nativeEmitX62,branch]
  | invalidPublic => simp only [emit62,nativeEmitX62,branch]
  | invalidVariant => simp only [emit62,nativeEmitX62,branch]

#print axioms native_replay_trace63
#print axioms native_select63
#print axioms realEmission63
end PTOP.AspisPrivacyCertificate62
end
