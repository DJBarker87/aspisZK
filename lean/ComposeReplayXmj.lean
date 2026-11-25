import ComposeReplayXmi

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


/-- The precommit read occurs in the reached published attempt's global events. -/
theorem precommit_native_eventX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k target)
    (pub : Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    let a := (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) (s.data k).coins.1).address
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .precommit, 0) ∧ ev.ra.2 = a ∧ ev.val = H a := by
  intro H a
  obtain ⟨p⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k target) s.publicInput q.ready q.accepted
  have nonce := get_secrets_nonce36s _ _ _ p.secrets
  have member : (((k, Block33.precommit, 0), a), H a) ∈
      (eval (nativeLabelHash36s H) (labelledPrelude36s s k target)).1 := by
    unfold labelledPrelude36s
    rw [labelled_prelude_reads36s, p.secrets]
    apply List.mem_append_left
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    right
    simp only [attemptData7, backbone21] at nonce
    simp only [a, attemptData7, backbone21, nonce]
  have attempt : (((k, Block33.precommit, 0), a), H a) ∈
      (eval (nativeLabelHash36s H) (attempt33 s k target)).1 := by
    rw [labelled_attempt_reads36s]
    exact List.mem_append_left _ member
  have call := reached_labelled39 H s 8 0 store k target reached _ attempt
  have guard : guarded33 s store = call33 s 8 0 store := by unfold guarded33; rw [if_pos G.precheck]
  rw [← guard, labelled38 s store sigma (fun (_ : Nat) ra => rho ra) G.g G.hg] at call
  obtain ⟨ev, mem, eq⟩ := List.mem_map.mp call
  have h1 := congrArg Prod.fst eq
  exact ⟨ev, mem, congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.snd eq⟩

#print axioms precommit_native_eventX
end PTOP.ComposeReplayX
end
