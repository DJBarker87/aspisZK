import ComposeReplayXha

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


/-- An early pool-binding site must be the second source/binding read. -/
theorem pool_site_earlyX (b : Block33) (i : Nat) (rank : blockRank33 b ≤ 4)
    (site : site33 b i = .poolBinding) : b = .sourceBinding ∧ i ≠ 0 := by
  cases b <;> simp only [blockRank33] at rank
  all_goals try omega
  all_goals simp [site33] at site ⊢
  exact site

/-- The first pool-binding read of any reached attempt is a first touch. -/
theorem binding_first_touchX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (e : Ev38 (AdS38 s store)) (he : e ∈ G.g.evs)
    (label : e.ra.1 = (k, .sourceBinding, 1))
    (shape : Shape35 s.publicInput.pubBytes.length .binding e.ra.2) :
    e.first = true ∧ e.val = rho (k, .sourceBinding, 1) := by
  have first : e.first = true := by
    by_contra hf
    have hf' : e.first = false := by simpa using hf
    obtain ⟨pre, post, hev⟩ := List.append_of_mem he
    rcases first_false39 (sourceShared35 s store) (enc38 s store) (fun (_ : Nat) ra => rho ra) sigma _ _ _ _ G.g G.hg pre e post hev hf'
      with shared | impossible | ⟨e0, he0, hea⟩
    · exact tc_unshared40 G e he .binding shape (by decide) shared
    · exact impossible rfl
    · have he0' : e0 ∈ G.g.evs := by rw [hev]; exact List.mem_append_left _ he0
      have hint := hall38 s store sigma (fun (_ : Nat) ra => rho ra) G.g G.hg G.guard G.precheck G.c2width G.safe e0 e he0' he hea
      have siteE : site33 e.ra.1.2.1 e.ra.1.2.2 = .poolBinding := by rw [label]; rfl
      unfold Intended36s IntendedSite36s callSite36s at hint
      have both : e0.ra.1.1 = k ∧ site33 e0.ra.1.2.1 e0.ra.1.2.2 = .poolBinding := by
        rcases hint with hh | ⟨_, hh⟩ | ⟨_, hh, _⟩
        · exact ⟨by simpa only [label] using congrArg Prod.fst hh, (congrArg Prod.snd hh).trans siteE⟩
        · rw [siteE] at hh; contradiction
        · rw [siteE] at hh; contradiction
      let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
      have ord := call_block_orderX H s 8 0 store
      have guard : guarded33 s store = call33 s 8 0 store := by unfold guarded33; rw [if_pos G.precheck]
      rw [← guard, labelled38 s store sigma (fun (_ : Nat) ra => rho ra) G.g G.hg] at ord
      simp only [List.pairwise_map] at ord
      rw [hev, List.pairwise_append] at ord
      have rank : blockRank33 e0.ra.1.2.1 ≤ 4 := by
        have hle := ord.2.2 e0 he0 e (by simp) (by simpa only [label] using both.1)
        simpa only [label, blockRank33] using hle
      obtain ⟨block, positive⟩ := pool_site_earlyX _ _ rank both.2
      have bound := source_binding_index_boundX G e0 he0' block
      have idx : e0.ra.1.2.2 = 1 := by omega
      have lab : e0.ra.1 = e.ra.1 := by rw [label]; exact Prod.ext both.1 (Prod.ext block idx)
      have nd := labels_nodup39 G
      rw [hev, List.map_append, List.map_cons] at nd
      obtain ⟨_, _, hd⟩ := List.nodup_append.mp nd
      exact hd e0.ra.1 (List.mem_map.mpr ⟨e0, he0, rfl⟩) e.ra.1 List.mem_cons_self lab
  refine ⟨first, ?_⟩
  obtain ⟨j, hj⟩ := val_first39 (sourceShared35 s store) (enc38 s store) (fun (_ : Nat) ra => rho ra) sigma _ _ _ _ G.g G.hg e he first
  simpa only [label] using hj

#print axioms binding_first_touchX
end PTOP.ComposeReplayX
end
