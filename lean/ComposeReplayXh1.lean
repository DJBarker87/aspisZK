import ComposeReplayXh0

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


/-- A published stage cannot reuse the nonce of an earlier entered precommit. -/
theorem published_nonce_freshX {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (k : Nat) (target : Store) (reached : Reached35 H s 8 0 store k target)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub)
    (i : Nat) (before : i < k) (earlier : Secrets)
    (oldOk : getSecrets (s.data i).coins (s.data i).available = .ok earlier) :
    (s.data k).coins.1 ≠ earlier.nonce := by
  obtain ⟨p⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k target) s.publicInput q.ready q.accepted
  have nonce := get_secrets_nonce36s _ _ _ p.secrets
  intro same
  have hs : p.sec.nonce = earlier.nonce := by simpa only [attemptData7, backbone21] using nonce.trans same
  have none := reserved_reread37 H s store i k target before reached earlier p.sec oldOk hs
    (preludeContext26 H ⟨s.publicInput, s.variant⟩ p.sec).digest
  have some := p.reservation
  simp only [attemptData7, backbone21] at some
  rw [none] at some
  contradiction

#print axioms published_nonce_freshX
end PTOP.ComposeReplayX
end
