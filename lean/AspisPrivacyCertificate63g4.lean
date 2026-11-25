import AspisPrivacyCertificate63g3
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

/-- Native folded opening replay pairs are faithful original reads, including collision runs. -/
theorem native_folded_path63 (i : Nat) (query_added : i ∈ stage_added.received.queries) :
    let es := (body27 H (attemptInput27 H s k target) (attemptData7 (backbone21 s).data k target)).2.priorResult.priorCall.privateRun.events ++ stage_added.op.tree
    ∀ e ∈ pathReadsX s.publicInput (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)
      .opening (10+2*2^18) (openingData8 es .folded (i/4)),
      H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s := by
  intro es
  obtain ⟨d, htree, both⟩ := native_folded_tree63 H s store precheck_added k target reached_added pub stage_added
  let tr := nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k
  let P : Bytes × State → Prop := fun e => H e.1 = e.2 ∧ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1.map unlabelRead36s
  have hb : i / 4 < 2^18 := by
    have h := (queries_bound49 H s k target pub stage_added i query_added).2
    omega
  obtain ⟨_, leaves, nodes⟩ := folded_events49 H s k target pub stage_added d htree
  have shape := openingData8_eq49 es .folded (i/4) hb ⟨0x72, d.payload (i/4), d.salt (i/4), PModel.leafWord s.publicInput (foldedHash6 H) d (i/4)⟩
    (fun l idx => PModel.foldRow s.publicInput (foldedHash6 H) d l idx) (leaves (i/4) hb)
    (tree_nodes49 es .folded s.publicInput (foldedHash6 H) d 0x72 leaves nodes)
  rw [shape]
  apply path_tree_memberX s.publicInput tr .opening (10+2*2^18) H d .folded .folded (i/4) hb P
  · intro l idx hl hidx
    simpa only [tr, treeBackend36s, Nat.add_assoc] using (both l idx hl hidx).1
  · intro l idx hl hidx
    have bb := both l idx hl hidx
    have coord : tr .opening (10+2*2^18+PModel.offset 18 l+idx) = PModel.foldRow s.publicInput (foldedHash6 H) d l idx := by
      simpa only [tr, Nat.add_assoc] using bb.1
    dsimp only [P]
    rw [coord]
    exact ⟨eval_value63 (nativeLabelHash36s H) (guarded33 s store) _ bb.2,
      List.mem_map.mpr ⟨_,bb.2,rfl⟩⟩

end Native
#print axioms native_folded_path63
end PTOP.AspisPrivacyCertificate62
end
