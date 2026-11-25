import ComposeReplayXme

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


/-- Every bounded folded coordinate supplies its native address and slice answer to a global event. -/
theorem folded_slice_bundleX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k target)
    (pub : Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    ∃ d : PModel.Input, q.op.tree = foldedEvents6 s.publicInput
        (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) d 18 ∧
      (∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
        PModel.foldRow s.publicInput (foldedHash6 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)) d l idx =
          trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .opening (10+2*2^18+(PModel.offset 18 l + idx))) ∧
      ∀ l idx, l ≤ 18 → idx < PModel.width 18 l →
      ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .opening, 10+2*2^18+(PModel.offset 18 l + idx)) ∧
        ev.ra.2 = nativeTreeAddress36s s.publicInput
          (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) d .folded l idx ∧
        ev.val = trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .opening
          (10+2*2^18+(PModel.offset 18 l + idx)) := by
  obtain ⟨d, word, ctx, seed, before, after, hlen, hreads, hpay, hsalt, hbefore, htree⟩ :=
    opening_block49 _ s k target pub q
  refine ⟨d, htree, ?_, ?_⟩
  · intro l idx hl hi
    have hb := offset_lt49 l idx hl hi
    obtain ⟨l', hl', idx', hi', same, v⟩ := folded_value_at49 G k target reached pub q d word ctx seed before after hlen
      hreads hpay hsalt hbefore (PModel.offset 18 l + idx) hb
    obtain ⟨rfl, rfl⟩ := offset_inj49 18 l l' idx idx' hi hi' same
    rw [v]
    exact (trAt50_eq s store t k .opening _ (tr_openTree50 _ hb).1 (tr_openTree50 _ hb).2).symm
  · intro l idx hl hi
    have hb := offset_lt49 l idx hl hi
    obtain ⟨l', hl', idx', hi', same, slot0⟩ := native_tree_ordinal36s s.publicInput
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) d .folded 18 (PModel.offset 18 l + idx) hb
    obtain ⟨rfl, rfl⟩ := offset_inj49 18 l l' idx idx' hi hi' same
    have slot : (nativeAfterBlock36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        s k target .opening)[10+2*2^18+(PModel.offset 18 l + idx)]? = some
        (nativeTreeAddress36s s.publicInput (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) d .folded l idx,
          PModel.foldRow s.publicInput (foldedHash6 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)) d l idx) := by
      change (sourceOpening36s _ s k target).1[10+2*2^18+(PModel.offset 18 l + idx)]? = _
      rw [hreads, List.getElem?_append_left (by
        rw [List.length_append]
        have cnt := native_tree_count36s s.publicInput (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) d .folded 18
        change _ < before.length + (eval _ (foldedTreeCode6 s.publicInput d 18)).1.length
        rw [hlen]
        change (eval _ (foldedTreeCode6 s.publicInput d 18)).1.length = _ at cnt
        rw [cnt]
        exact Nat.add_lt_add_left hb _), List.getElem?_append_right (by omega)]
      have e : 10 + 2*2^18 + (PModel.offset 18 l + idx) - before.length = PModel.offset 18 l + idx := by omega
      rw [e]
      exact slot0
    obtain ⟨ev, mem, label, addr, value⟩ := event_in_evs40 G k target reached .opening (Or.inr (Or.inr rfl)) _ _ slot
    refine ⟨ev, mem, label, addr, ?_⟩
    obtain ⟨l', hl', idx', hi', same, v⟩ := folded_value_at49 G k target reached pub q d word ctx seed before after hlen
      hreads hpay hsalt hbefore (PModel.offset 18 l + idx) hb
    obtain ⟨rfl, rfl⟩ := offset_inj49 18 l l' idx idx' hi hi' same
    rw [value, v]
    exact (trAt50_eq s store t k .opening _ (tr_openTree50 _ hb).1 (tr_openTree50 _ hb).2).symm
#print axioms folded_slice_bundleX
end PTOP.ComposeReplayX
end
