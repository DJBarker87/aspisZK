import AspisPrivacyCertificate63g2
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

/-- All native C1 path replay pairs are faithful original-call reads. -/
theorem native_c1_path63 (i : Nat) (query_added : i ∈ stage_added.received.queries) :
    let es := (body27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree
    ∀ e ∈ pathReadsX s.publicInput (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)
      .prefixTranscript (0) (openingData8 es .C1 i),
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro es
  let d := input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready
  let tr := nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k
  let P : Bytes × State → Prop := fun e => H e.1 = e.2 ∧
    e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s
  have hb : i < 2^18 := (queries_bound49 H s k target pub stage_added i query_added).1
  obtain ⟨_, leaves, nodes⟩ := c1_events47 H s k target pub stage_added
  have shape := openingData8_eq49 es .C1 i hb ⟨0x71, d.payload i, d.salt i, PModel.leafWord s.publicInput (H) d i⟩
    (fun l idx => PModel.foldRow s.publicInput (H) d l idx) (leaves i hb)
    (tree_nodes49 es .C1 s.publicInput (H) d 0x71 leaves nodes)
  rw [shape]
  apply path_tree_memberX s.publicInput tr .prefixTranscript (0) H d .c1 .C1 i hb P
  · intro l idx hl hi
    have both := native_c1_tree63 H s store precheck_added k target reached_added pub stage_added l idx hl hi
    simpa only [tr, treeBackend36s, Nat.zero_add, Nat.add_assoc] using both.1
  · intro l idx hl hi
    have both := native_c1_tree63 H s store precheck_added k target reached_added pub stage_added l idx hl hi
    have coord : tr .prefixTranscript (0+PModel.offset 18 l+idx) = PModel.foldRow s.publicInput (H) d l idx := by
      simpa only [tr, Nat.zero_add, Nat.add_assoc] using both.1
    dsimp only [P]
    rw [coord]
    exact ⟨eval_value63 (nativeLabelHash36s H) (guarded33 s store) _ both.2,
      List.mem_map.mpr ⟨_,both.2,rfl⟩⟩

/-- All native C2 path replay pairs are faithful original-call reads. -/
theorem native_c2_path63 (i : Nat) (query_added : i ∈ stage_added.received.queries) :
    let es := (body27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree
    ∀ e ∈ pathReadsX s.publicInput (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)
      .prefixTranscript (2*2^18+6) (openingData8 es .C2 i),
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro es
  let d := Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k target).coins.1) stage_added.ready stage_added.sem.helper
      (fun _ => (backbone21 s).encodeC2 (restrictReady stage_added.ready))
  let tr := nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k
  let P : Bytes × State → Prop := fun e => H e.1 = e.2 ∧
    e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s
  have hb : i < 2^18 := (queries_bound49 H s k target pub stage_added i query_added).1
  obtain ⟨_, leaves, nodes⟩ := c2_events49 H s k target pub stage_added
  have shape := openingData8_eq49 es .C2 i hb ⟨0xf1, d.payload i, d.salt i, PModel.leafWord s.publicInput (Semantic.c2Hash H) d i⟩
    (fun l idx => PModel.foldRow s.publicInput (Semantic.c2Hash H) d l idx) (leaves i hb)
    (tree_nodes49 es .C2 s.publicInput (Semantic.c2Hash H) d 0xf1 leaves nodes)
  rw [shape]
  apply path_tree_memberX s.publicInput tr .prefixTranscript (2*2^18+6) H d .c2 .C2 i hb P
  · intro l idx hl hi
    have both := native_c2_tree63 H s store precheck_added k target reached_added pub stage_added l idx hl hi
    simpa only [tr, treeBackend36s, Nat.zero_add, Nat.add_assoc] using both.1
  · intro l idx hl hi
    have both := native_c2_tree63 H s store precheck_added k target reached_added pub stage_added l idx hl hi
    have coord : tr .prefixTranscript (2*2^18+6+PModel.offset 18 l+idx) = PModel.foldRow s.publicInput (Semantic.c2Hash H) d l idx := by
      simpa only [tr, Nat.zero_add, Nat.add_assoc] using both.1
    dsimp only [P]
    rw [coord]
    exact ⟨eval_value63 (nativeLabelHash36s H) (guarded33 s store) _ both.2,
      List.mem_map.mpr ⟨_,both.2,rfl⟩⟩

end Native
#print axioms native_c1_path63
#print axioms native_c2_path63
end PTOP.AspisPrivacyCertificate62
end
