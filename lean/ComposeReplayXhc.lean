import ComposeReplayXhb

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


/-- Both head replay pairs occur in the published attempt's global events. -/
theorem headReadsX_member {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k target)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    ∀ e ∈ headReadsX s.publicInput s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
      (trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2),
      ∃ ev ∈ G.g.evs, ev.ra.1.1 = k ∧ ev.ra.2 = e.1 ∧ ev.val = e.2 := by
  intro H e he
  let a := (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) (s.data k).coins.1).address
  have ht : ¬tcIndex33 (Block33.precommit, 0) := by simp [tcIndex33, site33]
  have hj : ¬jIndex33 (Block33.precommit, 0) := by simp [jIndex33, site33]
  have bt : ¬tcIndex33 (Block33.sourceBinding, 1) := by simp [tcIndex33, site33]
  have bj : ¬jIndex33 (Block33.sourceBinding, 1) := by simp [jIndex33, site33]
  have pre : trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .precommit 0 = H a := by
    rw [trAt50_eq s store t k .precommit 0 ht hj]
    exact published_precommit_valueX G k target reached pub q
  obtain ⟨ev, hev, lab, addr, val⟩ := binding_native_eventX G k target reached pub q
  have shape : Shape35 s.publicInput.pubBytes.length .binding ev.ra.2 := by
    rw [addr]
    exact extra_shape35 s.publicInput G.guard _ trivial
  have own := (binding_first_touchX G k ev hev lab shape).2
  have binding : ev.val = trAt50 s store (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).2.2 .sourceBinding 1 := by
    rw [trAt50_eq s store t k .sourceBinding 1 bt bj]
    exact own
  simp only [headReadsX, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact precommit_head_memberX t G k target reached pub q
  · refine ⟨ev, hev, congrArg Prod.fst lab, ?_, binding⟩
    simpa only [pre] using addr

#print axioms headReadsX_member
end PTOP.ComposeReplayX
end
