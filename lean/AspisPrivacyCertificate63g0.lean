import AspisPrivacyCertificate63f
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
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


/-- A native post-prelude slot occurs in the reached guarded call, without collision exclusion.
ADDED `precheck_added`, `reached_added`, `block_added` and `slot_added` name local control-flow and list facts. -/
theorem native_slot63 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target)
    (b : Block33) (block_added : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening)
    (j : Nat) (e : Bytes × State)
    (slot_added : (nativeAfterBlock36s H s k target b)[j]? = some e) :
    (((k,b,j),e.1),e.2) ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1 := by
  have mem := slot_event40 H s k target b block_added j e slot_added
  have mem2 : (((k,b,j),e.1),e.2) ∈ (eval (nativeLabelHash36s H) (attempt33 s k target)).1 := by
    rw [labelled_attempt_reads36s]
    exact List.mem_append_right _ mem
  have mem3 := reached_labelled39 H s 8 0 store k target reached_added _ mem2
  have call : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33
    rw [if_pos precheck_added]
  rw [← call] at mem3
  exact mem3

/-- The native reader recovers that slot's actual answer. Same explicitly named local premises. -/
theorem native_slot_value63 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target)
    (b : Block33) (block_added : b = .prefixTranscript ∨ b = .arithmetic ∨ b = .opening)
    (j : Nat) (e : Bytes × State)
    (slot_added : (nativeAfterBlock36s H s k target b)[j]? = some e) :
    nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k b j = e.2 :=
  nativeReader_mem63 s store H _ (native_slot63 H s store precheck_added k target reached_added b block_added j e slot_added)

#print axioms native_slot63
#print axioms native_slot_value63
end PTOP.AspisPrivacyCertificate62
end
