import ComposeReplayXup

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


section ExtendedAttemptX
variable {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type}

/-- The replay of a single published attempt uses that attempt's own tape and nonce. -/
def attachAttemptX (publish0 : Publication → Pi) (pv : State) (k : Nat) (x : Slice38 s store)
    (pub : Publication) : Pi × List (Bytes × State) :=
  (publish0 pub, replayLogX s.publicInput pub s.variant pv (s.data k).coins.1
    (tcReader40 (guarded33 s store) x.1) (trAt50 s store x.2.2))

def attemptFX (publish0 : Publication → Pi) (pv : State) : Unit → Nat → Slice38 s store → Outcome31 (Pi × List (Bytes × State)) :=
  fun _ k x => att31 (attachAttemptX s store publish0 pv k x)
    (iaOut38 s store sigma (rhoT38 s store (fun _ => x)) k (stAt38 s store (dig38 s store sigma) k))

def dropAttemptX : Outcome31 (Pi × List (Bytes × State)) → Outcome31 Pi
  | .inl e => .inl e
  | .inr none => .inr none
  | .inr (some x) => .inr (some x.1)

/-- Forgetting the log restores the prior attempt output. -/
theorem attemptFX_projection (publish0 : Publication → Pi) (pv : State) (k : Nat) (x : Slice38 s store) :
    dropAttemptX (attemptFX s store sigma publish0 pv () k x) = attemptF38 s store sigma publish0 () k x := by
  unfold attemptFX attemptF38 att31
  cases h : (iaOut38 s store sigma (rhoT38 s store (fun _ => x)) k
    (stAt38 s store (dig38 s store sigma) k)).outcome <;> simp [h,dropAttemptX,attachAttemptX]

#print axioms attemptFX_projection
end ExtendedAttemptX
end PTOP.ComposeReplayX
end
