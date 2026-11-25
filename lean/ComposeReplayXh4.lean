import ComposeReplayXh3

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


/-- The published attempt's precommit event is its own first touch. -/
theorem published_precommit_first_touchX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k target)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k target)
      (attemptData7 (backbone21 s).data k target) pub)
    (e : Ev38 (AdS38 s store)) (he : e ∈ G.g.evs) (label : e.ra.1 = (k, .precommit, 0))
    (addr : e.ra.2 = (ExtraFrame.precommit s.publicInput.pubBytes s.variant
      ((sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s.publicInput.pubBytes)
      (s.data k).coins.1).address) : e.first = true ∧ e.val = rho (k, .precommit, 0) := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have shape : Shape35 s.publicInput.pubBytes.length .precommit e.ra.2 := by
    rw [addr]
    exact extra_shape35 s.publicInput G.guard (.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) (s.data k).coins.1) rfl
  have first : e.first = true := by
    by_contra hf
    have hf' : e.first = false := by simpa using hf
    obtain ⟨pre, post, hev⟩ := List.append_of_mem he
    rcases first_false39 (sourceShared35 s store) (enc38 s store) (fun (_ : Nat) ra => rho ra) sigma _ _ _ _ G.g G.hg pre e post hev hf'
      with shared | impossible | ⟨e0, he0, hea⟩
    · exact tc_unshared40 G e he .precommit shape (by decide) shared
    · exact impossible rfl
    · have he0' : e0 ∈ G.g.evs := by rw [hev]; exact List.mem_append_left _ he0
      have hint := hall38 s store sigma (fun (_ : Nat) ra => rho ra) G.g G.hg G.guard G.precheck G.c2width G.safe e0 e he0' he hea
      have nd := labels_nodup39 G
      rw [hev, List.map_append, List.map_cons] at nd
      obtain ⟨_, _, hd⟩ := List.nodup_append.mp nd
      have ord := call_attempt_orderX H s 8 0 store
      have guard : guarded33 s store = call33 s 8 0 store := by unfold guarded33; rw [if_pos G.precheck]
      rw [← guard, labelled38 s store sigma (fun (_ : Nat) ra => rho ra) G.g G.hg] at ord
      simp only [List.pairwise_map] at ord
      rw [hev, List.pairwise_append] at ord
      have le : e0.ra.1.1 ≤ k := by
        have hle := ord.2.2 e0 he0 e (by simp)
        simpa only [label] using hle
      unfold Intended36s IntendedSite36s callSite36s at hint
      have siteE : site33 e.ra.1.2.1 e.ra.1.2.2 = .precommit := by rw [label]; rfl
      have site0 : site33 e0.ra.1.2.1 e0.ra.1.2.2 = .precommit := by
        rcases hint with h | ⟨_, h⟩ | ⟨h, _, _⟩
        · exact (congrArg Prod.snd h).trans siteE
        · rw [siteE] at h
          contradiction
        · exact h
      obtain ⟨sec, ok, lab0⟩ := precommit_event_secretsX G e0 he0' site0
      have diff : e0.ra.1.1 ≠ k := by
        intro eq
        have lab : e0.ra.1 = e.ra.1 := by rw [label]; exact Prod.ext eq lab0
        exact hd e0.ra.1 (List.mem_map.mpr ⟨e0, he0, rfl⟩) e.ra.1 List.mem_cons_self lab
      have before : e0.ra.1.1 < k := by omega
      have nonce : (s.data e0.ra.1.1).coins.1 = (s.data k).coins.1 := by
        rcases hint with h | ⟨_, h⟩ | ⟨_, _, h⟩
        · exact (diff (by simpa only [label] using congrArg Prod.fst h)).elim
        · rw [siteE] at h; contradiction
        · simpa only [label] using h
      have oldnonce := get_secrets_nonce36s _ _ _ ok
      exact (published_nonce_freshX H s store k target reached pub q e0.ra.1.1 before sec ok) (nonce.symm.trans oldnonce.symm)
  refine ⟨first, ?_⟩
  obtain ⟨j, hj⟩ := val_first39 (sourceShared35 s store) (enc38 s store) (fun (_ : Nat) ra => rho ra) sigma _ _ _ _ G.g G.hg e he first
  simpa only [label] using hj

#print axioms published_precommit_first_touchX
end PTOP.ComposeReplayX
end
