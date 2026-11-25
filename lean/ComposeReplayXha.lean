import ComposeReplayXh9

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


/-- A source/binding block has exactly two possible read indices. -/
theorem source_binding_index_boundX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (e : Ev38 (AdS38 s store)) (he : e ∈ G.g.evs)
    (block : e.ra.1.2.1 = .sourceBinding) : e.ra.1.2.2 < 2 := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have mem : (e.ra,e.val) ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1 := by
    rw [labelled38 s store sigma (fun (_ : Nat) ra => rho ra) G.g G.hg]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨_, target, reached, member⟩ := labelled_guarded_read_attempt36s H s store (e.ra,e.val) mem
  rw [labelled_attempt_reads36s, List.mem_append] at member
  rcases member with pre | after
  · have paths := labelled_prelude_paths36s H e.ra.1.1 (attemptData7 (backbone21 s).data e.ra.1.1 target)
      s.publicInput (e.ra,e.val) pre
    rcases paths with ⟨role, _⟩ | ⟨sec, ok, role, _⟩ | ⟨entry, seen⟩
    · have bb := congrArg (fun x : Occurrence33 => x.2.1) role
      simp only at bb
      rw [block] at bb
      contradiction
    · have bb := congrArg (fun x : Occurrence33 => x.2.1) role
      simp only at bb
      rw [block] at bb
      contradiction
    · obtain ⟨i, ib, eq⟩ := labelled_material_slot36s H e.ra.1.1 _ _ _ entry.sec entry.nextStore (e.ra,e.val) seen
      have index : e.ra.1.2.2 = i := by
        have hh := congrArg (fun x => x.1.1.2.2) eq
        exact hh
      simp only at ib
      rw [block] at ib
      simp only [materialBlockReads36s, materialBlockReadsAt36s, materialBlockShape36s] at ib
      split at ib <;> simp only [List.length_cons, List.length_nil] at ib <;> omega
  · have bound := eval_all33 _ _ (nativeLabelHash36s H) (by
      unfold labelledAfter36s
      exact (afterPrelude_bounds33 _ _ _ _ _ _ _ _ _ _ _).1) (e.ra,e.val) after
    simp [block, blockRank33] at bound

#print axioms source_binding_index_boundX
end PTOP.ComposeReplayX
end
