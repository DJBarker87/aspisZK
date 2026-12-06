import AspisPrivacyCertificate63g0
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


section Native
variable {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target) pub)

include precheck_added reached_added

/-- Native C1 coordinates and literal events, with named stage/control-flow premises. -/
theorem native_c1_tree63 (l idx : Nat) (level_added : l ≤ 18) (index_added : idx < PModel.width 18 l) :
    let d := input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready
    let value := PModel.foldRow s.publicInput (H) d l idx
    nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k .prefixTranscript (PModel.offset 18 l + idx) = value ∧
    (((k, Block33.prefixTranscript, PModel.offset 18 l + idx), nativeTreeAddress36s s.publicInput H d .c1 l idx), value) ∈
      (eval (nativeLabelHash36s H) (guarded33 s store)).1 := by
  intro d value
  have bound := offset_lt49 l idx level_added index_added
  obtain ⟨l2, hl2, idx2, hi2, same, slot⟩ := c1_slot44 H s k target pub stage_added (PModel.offset 18 l + idx) bound
  obtain ⟨rfl, rfl⟩ := offset_inj49 18 l l2 idx idx2 index_added hi2 same
  have member := native_slot63 H s store precheck_added k target reached_added .prefixTranscript (Or.inl rfl) _ _ slot
  exact ⟨nativeReader_mem63 s store H _ member, member⟩

/-- Native C2 coordinates and literal events, with named stage/control-flow premises. -/
theorem native_c2_tree63 (l idx : Nat) (level_added : l ≤ 18) (index_added : idx < PModel.width 18 l) :
    let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready stage_added.sem.helper
      (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
    let value := PModel.foldRow s.publicInput (Semantic.c2Hash H) d l idx
    nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k .prefixTranscript (2*2^18+6+(PModel.offset 18 l + idx)) = value ∧
    (((k, Block33.prefixTranscript, 2*2^18+6+(PModel.offset 18 l + idx)), nativeTreeAddress36s s.publicInput H d .c2 l idx), value) ∈
      (eval (nativeLabelHash36s H) (guarded33 s store)).1 := by
  intro d value
  have bound := offset_lt49 l idx level_added index_added
  obtain ⟨hs, rfl, l2, hl2, idx2, hi2, same, slot⟩ := c2_slot47 H s k target pub stage_added (PModel.offset 18 l + idx) bound
  obtain ⟨rfl, rfl⟩ := offset_inj49 18 l l2 idx idx2 index_added hi2 same
  have member := native_slot63 H s store precheck_added k target reached_added .prefixTranscript (Or.inl rfl) _ _ slot
  exact ⟨nativeReader_mem63 s store H _ member, member⟩

end Native
#print axioms native_c1_tree63
#print axioms native_c2_tree63
end PTOP.AspisPrivacyCertificate62
end
