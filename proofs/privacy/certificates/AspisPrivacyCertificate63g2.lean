import AspisPrivacyCertificate63g1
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

/-- The folded tree's native coordinates and events; all premises name the reached publishing stage. -/
theorem native_folded_tree63 :
    ∃ d : PModel.Input, stage_added.op.tree = foldedEvents6 s.publicInput H d 18 ∧
    ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k .opening
        (10+2*2^18+(PModel.offset 18 l + idx)) = PModel.foldRow s.publicInput (foldedHash6 H) d l idx ∧
      (((k, Block33.opening, 10+2*2^18+(PModel.offset 18 l + idx)),
        nativeTreeAddress36s s.publicInput H d .folded l idx), PModel.foldRow s.publicInput (foldedHash6 H) d l idx) ∈
        (eval (nativeLabelHash36s H) (guarded33 s store)).1 := by
  obtain ⟨d, word, ctx, seed, before, after, hlen, hreads, hpay, hsalt, hbefore, htree⟩ :=
    opening_block49 H s k target pub stage_added
  refine ⟨d, htree, ?_⟩
  intro l idx hl hi
  have hb := offset_lt49 l idx hl hi
  obtain ⟨l', hl', idx', hi', same, slot0⟩ := native_tree_ordinal36s s.publicInput
    (H) d .folded 18 (PModel.offset 18 l + idx) hb
  obtain ⟨rfl, rfl⟩ := offset_inj49 18 l l' idx idx' hi hi' same
  have slot : (nativeAfterBlock36s (H)
      s k target .opening)[10+2*2^18+(PModel.offset 18 l + idx)]? = some
      (nativeTreeAddress36s s.publicInput (H) d .folded l idx,
        PModel.foldRow s.publicInput (foldedHash6 (H)) d l idx) := by
    change (sourceOpening36s _ s k target).1[10+2*2^18+(PModel.offset 18 l + idx)]? = _
    rw [hreads, List.getElem?_append_left (by
      rw [List.length_append]
      have cnt := native_tree_count36s s.publicInput (H) d .folded 18
      change _ < before.length + (eval _ (foldedTreeCode6 s.publicInput d 18)).1.length
      rw [hlen]
      change (eval _ (foldedTreeCode6 s.publicInput d 18)).1.length = _ at cnt
      rw [cnt]
      exact Nat.add_lt_add_left hb _), List.getElem?_append_right (by omega)]
    have e : 10 + 2*2^18 + (PModel.offset 18 l + idx) - before.length = PModel.offset 18 l + idx := by omega
    rw [e]
    exact slot0
  have member := native_slot63 H s store precheck_added k target reached_added .opening (Or.inr (Or.inr rfl)) _ _ slot
  exact ⟨nativeReader_mem63 s store H _ member, member⟩
end Native
#print axioms native_folded_tree63
end PTOP.AspisPrivacyCertificate62
end
