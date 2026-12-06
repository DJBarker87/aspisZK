import ComposeReplayXh6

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


/-- The attempt-binding read is present in the published attempt's native events. -/
theorem binding_native_eventX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (target : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k target)
    (pub : Publication) (stage : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    let pre := H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) (s.data k).coins.1).address
    let a := (ExtraFrame.attemptBinding pre (H s.publicInput.pubBytes) (s.data k).coins.1).address
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .sourceBinding, 1) ∧ ev.ra.2 = a ∧ ev.val = H a := by
  intro H pre a
  obtain ⟨ps⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k target) s.publicInput stage.ready stage.accepted
  let q : MaterialEntry35 H (attemptData7 (backbone21 s).data k target) s.publicInput :=
    ⟨ps.sec, ps.nextStore, ps.secrets, ps.reservation⟩
  let ctx := entryContext35 H (attemptData7 (backbone21 s).data k target) s.publicInput q
  have enabled := (Bool.and_eq_true_iff.mp (salts_enabled47 H _ _ _ _ _ _ ps.accepted)).1
  have lst := material_binding_list_at36s H ctx q.sec 21375 4096 enabled
  have ib : 1 < (materialBlockReads36s H ctx q.sec .sourceBinding).length := by
    unfold materialBlockReads36s
    rw [lst]
    simp only [List.length_cons, List.length_nil]
    omega
  obtain ⟨e, hmem, hlab, hval⟩ := material_event39 H k (attemptData7 (backbone21 s).data k target).encoder
    (attemptData7 (backbone21 s).data k target).witness ctx q.sec q.nextStore .sourceBinding 1 ib
  obtain ⟨j, ij, eq⟩ := labelled_material_slot36s H k (attemptData7 (backbone21 s).data k target).encoder
    (attemptData7 (backbone21 s).data k target).witness ctx q.sec q.nextStore e hmem
  have inc := material_in_guarded39 H s store G.precheck k target reached q e hmem
  rw [labelled38 s store sigma (fun (_ : Nat) ra => rho ra) G.g G.hg] at inc
  obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp inc
  have jj : j = 1 := by
    have hh := congrArg (fun x => x.1.1.2.2) eq
    simp only at hh
    rw [hlab] at hh
    exact hh.symm
  subst j
  have sl : (materialBlockReads36s H ctx q.sec .sourceBinding)[1]? =
      some ((bindingFrame ctx).address, answer H (bindingFrame ctx)) := by
    unfold materialBlockReads36s
    rw [lst]
    rfl
  have bb : ev.ra.1.2.1 = .sourceBinding := by rw [hlab]
  have sl' : (materialBlockReads36s H ctx q.sec ev.ra.1.2.1)[1]? =
      some ((bindingFrame ctx).address, answer H (bindingFrame ctx)) := by
    rw [bb]; exact sl
  have pair := Option.some.inj ((List.getElem?_eq_getElem ij).symm.trans sl')
  have haddr : ev.ra.2 = (bindingFrame ctx).address := by
    have hh := congrArg (fun x => x.1.2) eq
    simp only at hh
    rw [hh, pair]
  have hv : ev.val = answer H (bindingFrame ctx) := by
    have hh := congrArg (fun x => x.2) eq
    simp only at hh
    rw [hh, pair]
  have nonce := get_secrets_nonce36s _ _ _ ps.secrets
  have hc : ctx = ⟨H s.publicInput.pubBytes, pre, (s.data k).coins.1⟩ := by
    dsimp only [ctx]
    rw [entry_context_values36s]
    simp only [attemptData7, backbone21] at nonce ⊢
    rw [nonce]
  refine ⟨ev, hev, hlab, ?_, ?_⟩
  · simpa only [hc, bindingFrame, a] using haddr
  · simpa only [hc, bindingFrame, answer, a] using hv

#print axioms binding_native_eventX
end PTOP.ComposeReplayX
end
