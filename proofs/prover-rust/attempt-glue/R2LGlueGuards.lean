import R2LSingleAttemptInterface
import R2LGuards2CallSites

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PTOP.AspisPrivacyCertificate50P
open PVSim.Causal PVSim.Prelude
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.C PTOP.R2L.Asm PVQM31 PVSim.SourceGuard
attribute [local instance] Classical.propDecidable
local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

/-! ## 1. Discharge of `AllFiveGuardsDecision2Hyp` by `PTOP.R2L.C.all_five_guards_decision2` -/

/-- The exact proposition proved by `PTOP.R2L.C.all_five_guards_decision2` (from `r2l-guard-pin3`). -/
def AllFiveGuardsDecision2Prop : Prop :=
  ∀ {Ch H : Type}
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (hactive_masks : ActiveRowMasksReturned)
    (payload : PTOP.GuardModel.Public Ch)
    (inst : aspis_core.digest.Digest32 H)
    (sem : host_semantic.BuiltSemantics H) (hP3 : Package3SemanticInputsCanonical sem)
    (t t1 t2 t3 t4 t5 : transcript.Transcript H)
    (s2 s5 s9 s19 s22 : Slice U8)
    (gamma kappa alpha0 alpha1 : aspis_core.field.wide_exact.WideExact)
    (w : weights.Weights)
    (val1 : alloc.vec.Vec aspis_core.field.wide_exact.WideExact)
    (queries : Array U32 22#usize),
    transcript.Transcript.scalar inst t 27#u8 s2 true = ok (gamma, t1) →
    weights.Weights.new .S2 sem.alpha sem.z = ok (.Ok w) →
    transcript.Transcript.scalar inst t1 28#u8 s5 false = ok (kappa, t2) →
    weights.Weights.materialize w kappa = ok (.Ok val1) →
    transcript.Transcript.scalar inst t2 29#u8 s9 false = ok (alpha0, t3) →
    transcript.Transcript.scalar inst t3 30#u8 s19 false = ok (alpha1, t4) →
    transcript.Transcript.queries inst t4 31#u8 s22 = ok (.Ok queries, t5) →
    let c := issuedGuardRecord2 R payload sem.alpha sem.z gamma kappa alpha0 alpha1 queries
    (prover.check_extra_mask_challenges 9#u32 sem.alpha =
      ok (if decide (AspisRefine.CompleteV2Guard.ExtraFullRank
              (iota (absQM31 sem.alpha.val[8]!)) (iota (absQM31 sem.alpha.val[9]!)) ∧
            PTOP.GuardModel.early16 c ∧ PTOP.GuardModel.earlySearch c)
          then core.result.Result.Ok ()
          else core.result.Result.Err r1_wire.Error.ActivePole)) ∧
    (lateGuardsGate w sem.alpha (alloc.vec.Vec.deref val1) gamma alpha0 alpha1 queries =
      ok (if decide (PTOP.GuardModel.traceGuard c ∧ PTOP.GuardModel.guard4Fixed c)
          then core.result.Result.Ok ()
          else core.result.Result.Err verifier.Error.Rejected))

/-- Discharge of `AllFiveGuardsDecision2Hyp` by the compiled `r2l-guard-pin3` theorem. -/
theorem all_five_guards_decision2_discharged :
    AllFiveGuardsDecision2Hyp AllFiveGuardsDecision2Prop := by
  intro Ch H R hAny hPair hactive_masks payload inst sem hP3 t t1 t2 t3 t4 t5
    s2 s5 s9 s19 s22 gamma kappa alpha0 alpha1 w val1 queries
    hgamma hw_new hkappa hmat halpha0 halpha1 hqueries
  exact PTOP.R2L.C.all_five_guards_decision2 R hAny hPair hactive_masks payload inst sem hP3
    t t1 t2 t3 t4 t5 s2 s5 s9 s19 s22 gamma kappa alpha0 alpha1 w val1 queries
    hgamma hw_new hkappa hmat halpha0 halpha1 hqueries

/-! ## 2. Injectivity of `sourceState` and direct proof of `hreads_det` from `Stages1To8AttemptBridge` -/

theorem sourceState_injective : Function.Injective sourceState := by
  intro s₁ s₂ h
  funext i
  have hval : (sourceState s₁).val = (sourceState s₂).val := congrArg Array.val h
  have hi : i.val < 32 := i.isLt
  have hlen1 : (sourceState s₁).val.length = 32 := (sourceState s₁).property
  have hlen2 : (sourceState s₂).val.length = 32 := (sourceState s₂).property
  have hget : (sourceState s₁).val[i.val]'(by omega) = (sourceState s₂).val[i.val]'(by omega) := by
    simp only [hval]
  have h1 : ((sourceState s₁).val[i.val]'(by omega)).val = (s₁ i).val := by
    have hv : (sourceState s₁).val = List.ofFn (fun j : Fin 32 => U8.ofNatCore (s₁ j).val (s₁ j).isLt) := rfl
    simp only [hv, List.getElem_ofFn]
    rfl
  have h2 : ((sourceState s₂).val[i.val]'(by omega)).val = (s₂ i).val := by
    have hv : (sourceState s₂).val = List.ofFn (fun j : Fin 32 => U8.ofNatCore (s₂ j).val (s₂ j).isLt) := rfl
    simp only [hv, List.getElem_ofFn]
    rfl
  exact Fin.ext (by rw [← h1, ← h2, hget])

/-- `hreads_det` is NOT an independent hypothesis: it follows directly from
`Stages1To8AttemptBridge` (`nonce_eq` + `reads_eq`) and `sourceState_injective`. -/
theorem hreads_det_of_bridge {C D : Type}
    (s : CallInputs21 C D)
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (secret : PC50 → Nat → StateOnlyAttemptSecrets)
    (nonceOf : PC50 → Nat → State)
    (payload : Nat → Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (hbr : Stages1To8AttemptBridge s st payment compiled secret nonceOf payload fatal) :
    ∀ (H : Hash) (store : Store) (pc₁ pc₂ : PC50) (k₁ k₂ : Nat),
      k₁ < 8 → k₂ < 8 → secret pc₁ k₁ = secret pc₂ k₂ →
      (eval H (attemptCode21 (withCoins50 s pc₁) k₁ store)).1 =
        (eval H (attemptCode21 (withCoins50 s pc₂) k₂ store)).1 := by
  intro H store pc₁ pc₂ k₁ k₂ hk₁ hk₂ hsec
  have hnonce : nonceOf pc₁ k₁ = nonceOf pc₂ k₂ := by
    apply sourceState_injective
    rw [← hbr.nonce_eq pc₁ k₁ hk₁, ← hbr.nonce_eq pc₂ k₂ hk₂, hsec]
  rw [← hbr.reads_eq pc₁ H store k₁ hk₁, ← hbr.reads_eq pc₂ H store k₂ hk₂, hsec, hnonce]

#print axioms all_five_guards_decision2_discharged
#print axioms sourceState_injective
#print axioms hreads_det_of_bridge

end PTOP.R2L.Glue
end
