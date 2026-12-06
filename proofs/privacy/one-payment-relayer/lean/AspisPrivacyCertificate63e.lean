import AspisPrivacyCertificate63d
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62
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


/-- The binding event in the native trace, with no collision exclusion.
ADDED `precheck_added`, `reached_added`, `stage_added` are supplied by native_published_stage63. -/
theorem native_binding_event63 {C D : Type} (s : CallInputs21 C D) (store : Store) (H : Hash)
    (precheck_added : publicPrecheck21 s = true) (k : Nat) (target : Store)
    (reached_added : Reached35 H s 8 0 store k target) (pub : Publication)
    (stage_added : Stage27 H (attemptInput27 H s k target)
      (attemptData7 (backbone21 s).data k target) pub) :
    let pre := H (ExtraFrame.precommit s.publicInput.pubBytes s.variant (H s.publicInput.pubBytes) (s.data k).coins.1).address
    let a := (ExtraFrame.attemptBinding pre (H s.publicInput.pubBytes) (s.data k).coins.1).address
    ∃ e ∈ (eval (nativeLabelHash36s H) (guarded33 s store)).1,
      e.1.1 = (k, .sourceBinding, 1) ∧ e.1.2 = a ∧ e.2 = H a := by
  intro pre a
  obtain ⟨ps⟩ := prelude_source35 H (attemptData7 (backbone21 s).data k target) s.publicInput stage_added.ready stage_added.accepted
  let q : MaterialEntry35 H (attemptData7 (backbone21 s).data k target) s.publicInput :=
    ⟨ps.sec, ps.nextStore, ps.secrets, ps.reservation⟩
  let ctx := entryContext35 H (attemptData7 (backbone21 s).data k target) s.publicInput q
  have enabled := (Bool.and_eq_true_iff.mp (salts_enabled47 H _ _ _ _ _ _ ps.accepted)).1
  have lst := material_binding_list_at36s H ctx q.sec 21345 4096 enabled
  have ib : 1 < (materialBlockReads36s H ctx q.sec .sourceBinding).length := by
    unfold materialBlockReads36s
    rw [lst]
    simp only [List.length_cons, List.length_nil]
    omega
  obtain ⟨e, hmem, hlab, hval⟩ := material_event39 H k (attemptData7 (backbone21 s).data k target).encoder
    (attemptData7 (backbone21 s).data k target).witness ctx q.sec q.nextStore .sourceBinding 1 ib
  obtain ⟨j, ij, eq⟩ := labelled_material_slot36s H k (attemptData7 (backbone21 s).data k target).encoder
    (attemptData7 (backbone21 s).data k target).witness ctx q.sec q.nextStore e hmem
  have inc := material_in_guarded39 H s store precheck_added k target reached_added q e hmem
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
  have bb : e.1.1.2.1 = .sourceBinding := by rw [hlab]
  have sl' : (materialBlockReads36s H ctx q.sec e.1.1.2.1)[1]? =
      some ((bindingFrame ctx).address, answer H (bindingFrame ctx)) := by
    rw [bb]; exact sl
  have pair := Option.some.inj ((List.getElem?_eq_getElem ij).symm.trans sl')
  have haddr : e.1.2 = (bindingFrame ctx).address := by
    have hh := congrArg (fun x => x.1.2) eq
    simp only at hh
    rw [hh, pair]
  have hv : e.2 = answer H (bindingFrame ctx) := by
    have hh := congrArg (fun x => x.2) eq
    simp only at hh
    rw [hh, pair]
  have nonce := get_secrets_nonce36s _ _ _ ps.secrets
  have hc : ctx = ⟨H s.publicInput.pubBytes, pre, (s.data k).coins.1⟩ := by
    dsimp only [ctx]
    rw [entry_context_values36s]
    simp only [attemptData7, backbone21] at nonce ⊢
    rw [nonce]
  refine ⟨e, inc, hlab, ?_, ?_⟩
  · simpa only [hc, bindingFrame, a] using haddr
  · simpa only [hc, bindingFrame, answer, a] using hv

#print axioms native_binding_event63
end PTOP.AspisPrivacyCertificate62
end
