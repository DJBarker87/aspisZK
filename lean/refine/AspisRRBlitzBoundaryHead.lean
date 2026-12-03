import AspisRRBlitzBoundaryReuse

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzBoundary
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealHiddenFinal AspisRR.RealSwap
  AspisRR.RealSwapFinal AspisRR.RealReuse AspisRR.RealReuseKS
open AspisRR.RealCaseR (Req EventAt ValidReq kernelC caseR_union kernelC_nonneg)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State bytes)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisR1.BinCombinedMerkleCollision (Coll kappa)

open AspisRR.BlitzB2d
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx) (isT : Bytes → Prop)

/-- Every shown head failure is literally a shown transcript failure at the
same address, owner and NEW-statement submission. No change to `FailAtC`. -/
theorem head_failure_transcript (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hCls : ProviderClassified (clsL isT BindingShape) RPL)
    (hCoverage : AbsorbTranscriptCoverage isT)
    (c : Coins) (d : Draw Secrets Bytes State Seed) :
    ShownKindFailureC RPL V RelS (extPub toIn D c) (clsL isT BindingShape) .head (simJournal RPL E ctx C d) →
    ShownKindFailureC RPL V RelS (extPub toIn D c) (clsL isT BindingShape) .transcript (simJournal RPL E ctx C d) := by
  rintro ⟨pos,j,pub,hFail,q,k,hRead,hShown,hHead⟩
  have hShape := (patched_facts RPL E ctx (clsL isT BindingShape) VerifierShape hCls
    (fun i => by rw [hver]; exact verifier_reads D (toIn i)) C d (.verifier j) q k hRead).2 j rfl
  obtain ⟨s,row,payload,e⟩ := verifierShape_head_absorb q hShape hHead
  exact ⟨pos,j,pub,hFail,q,k,hRead,hShown,e ▸ hCoverage s row payload⟩

/-- Published pin: discharge hHd using the existing hTr and only syntactic
coverage. This does not claim hTr has been proved. -/
theorem headInclusion_of_transcript (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hCls : ProviderClassified (clsL isT BindingShape) RPL)
    (hCoverage : AbsorbTranscriptCoverage isT)
    {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
    (hTr : TranscriptInclusion RPL E V ctx D toIn law C (clsL isT BindingShape) prog iv N tgt) :
    HeadInclusion RPL E V ctx D toIn law C (clsL isT BindingShape) prog iv N tgt := by
  intro d hd H c h
  exact hTr d hd H c (head_failure_transcript RPL E V ctx D toIn C isT hver hCls hCoverage c _ h)

/-- Concrete classification: no new premise beyond the final theorem's
existing verifier equality, classification, and transcript inclusion. -/
theorem headInclusion_concrete (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hCls : ProviderClassified (clsL TranscriptShape BindingShape) RPL)
    {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
    (hTr : TranscriptInclusion RPL E V ctx D toIn law C (clsL TranscriptShape BindingShape) prog iv N tgt) :
    HeadInclusion RPL E V ctx D toIn law C (clsL TranscriptShape BindingShape) prog iv N tgt :=
  headInclusion_of_transcript RPL E V ctx D toIn law C TranscriptShape hver hCls transcript_coverage prog iv N tgt hTr

#check @headInclusion_concrete
#print axioms headInclusion_concrete
end AspisRR.BlitzBoundary
end
