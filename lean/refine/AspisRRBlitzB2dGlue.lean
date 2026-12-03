import AspisRRBlitzB2dVerifier

/-! Head reuse reduces to the already-named transcript residual; no independent
collision inclusion is claimed. The relayer case instead has an empty event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2d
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

/-- A syntactic classification condition, with no campaign, probability,
acceptance, collision, or target-hit assertion. -/
def AbsorbTranscriptCoverage (isT : Bytes → Prop) : Prop :=
  ∀ s row payload, isT (AspisR1.RawTranscriptFrameBytes.absorb s row payload)

/-- A concrete transcript grammar satisfying coverage, without admitting
all tree frames by fiat. Classification is intentionally non-disjoint. -/
def TranscriptShape (q : Bytes) : Prop :=
  AbsorbShape q ∨
  (∃ x root, q = Fixed.semanticStartAddress x root) ∨
  (∃ s, q = Fixed.challengeInput s) ∨
  (∃ s, q = Fixed.advanceInput s) ∨
  (∃ tag s, q = AspisR1.RawTranscriptFrameBytes.reseed tag s)

theorem transcript_coverage : AbsorbTranscriptCoverage TranscriptShape :=
  fun s row payload => Or.inl ⟨s,row,payload,rfl⟩

/-- Fully instantiated word carrier: the syntactic counterexample has no
inhabitation premise and asserts no validity of this raw payment input. -/
theorem headUnread_false_closed (D : Decoder) (isT ab : Bytes → Prop) :
    ¬ HeadUnread D (clsL isT ab) :=
  headUnread_false D isT ab (fun _ => (fun _ => 0, 0))

/-- Attempt-binding points are syntactically unread, at either visibility pin. -/
theorem binding_unread (D : Decoder) (i : Input) :
    AllAsk (fun q => ¬ BindingShape q) (verifyI D i) := by
  apply allAsk_mono VerifierShape _ _ _ (verifier_reads D i)
  intro q hq hb
  rcases hq with hr | hl
  · exact read_not_binding q hr hb
  · obtain ⟨p,dg,n,e⟩ := hb
    subst q
    simp [Round121.bindingFrame, binding_domain] at hl

section Run
variable {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
variable (ctx : Ctx) (D : Decoder) (law : HonestCall.Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Input Bytes State Ctx) (isT : Bytes → Prop)

/-- Every shown head failure is literally a shown transcript failure at the
same address, owner and NEW-statement submission. No change to `FailAtC`. -/
theorem head_failure_transcript (hver : E.verify = verifyI D)
    (hCls : ProviderClassified (clsL isT BindingShape) RPL)
    (hCoverage : AbsorbTranscriptCoverage isT)
    (c : Coins) (d : Draw Secrets Bytes State Seed) :
    ShownKindFailureC RPL V RelS (extF D c) (clsL isT BindingShape) .head (simJournal RPL E ctx C d) →
    ShownKindFailureC RPL V RelS (extF D c) (clsL isT BindingShape) .transcript (simJournal RPL E ctx C d) := by
  rintro ⟨pos,j,pub,hFail,q,k,hRead,hShown,hHead⟩
  have hShape := (patched_facts RPL E ctx (clsL isT BindingShape) VerifierShape hCls
    (fun i => by rw [hver]; exact verifier_reads D i) C d (.verifier j) q k hRead).2 j rfl
  obtain ⟨s,row,payload,e⟩ := verifierShape_head_absorb q hShape hHead
  exact ⟨pos,j,pub,hFail,q,k,hRead,hShown,e ▸ hCoverage s row payload⟩

/-- Published pin: discharge hHd using the existing hTr and only syntactic
coverage. This does not claim hTr has been proved. -/
theorem headInclusion_of_transcript (hver : E.verify = verifyI D)
    (hCls : ProviderClassified (clsL isT BindingShape) RPL)
    (hCoverage : AbsorbTranscriptCoverage isT)
    {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
    (hTr : TranscriptInclusion RPL E V ctx D law C (clsL isT BindingShape) prog iv N tgt) :
    HeadInclusion RPL E V ctx D law C (clsL isT BindingShape) prog iv N tgt := by
  intro d hd H c h
  exact hTr d hd H c (head_failure_transcript RPL E V ctx D C isT hver hCls hCoverage c _ h)

/-- Concrete classification: no new premise beyond the final theorem's
existing verifier equality, classification, and transcript inclusion. -/
theorem headInclusion_concrete (hver : E.verify = verifyI D)
    (hCls : ProviderClassified (clsL TranscriptShape BindingShape) RPL)
    {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State)
    (hTr : TranscriptInclusion RPL E V ctx D law C (clsL TranscriptShape BindingShape) prog iv N tgt) :
    HeadInclusion RPL E V ctx D law C (clsL TranscriptShape BindingShape) prog iv N tgt :=
  headInclusion_of_transcript RPL E V ctx D law C TranscriptShape hver hCls transcript_coverage prog iv N tgt hTr

/-- Unpublished pin: no nonce freshness assertion is needed for B2. Its
unexposed head patches are handled by the existing hidden branch, B3. -/
theorem headInclusion_unshown (cls : Classification Bytes)
    (hNS : ∀ pub q, q ∈ RPL.exposed pub → ¬ cls .head q)
    {O : Type} (prog : Draw Secrets Bytes State Seed → LProgram Bytes State O)
    (iv : State) (N : Nat) (tgt : Draw Secrets Bytes State Seed → List State) :
    HeadInclusion RPL E V ctx D law C cls prog iv N tgt := by
  intro d hd H c h
  exact (head_unshown RPL V RelS (extF D c) cls hNS _ h).elim

end Run

/-- Final reuse theorem with independent hHd removed. Specialize isT to
TranscriptShape and coverage to transcript_coverage for a premise-free grammar join. -/
theorem rr_delivered_generic_final_head
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed)) (jlaw : Nat → HonestCall.Law (CallDraw Bytes State Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 delta eps : ℚ) (Qh S I k n N : Nat)
    (isT : Bytes → Prop) (hCoverage : AbsorbTranscriptCoverage isT) (pad : Draw Secrets Bytes State Seed → Input)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Nr : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (hver : E.verify = verifyI D)
    (hstmt : RPL.base.publicationStatement = Input.statement)
    (hT : VisibleTransportFor RP E ctx law C eps0)
    (hd : 0 ≤ delta) (hS : SimSwapClose RP RPL jlaw delta) (hR : SwapResample law jlaw) (hCn : CallsBelow n C)
    (hA : SimDeliveredAlignedFor RPL E V ctx law C)
    (hI : OracleResample law olaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ k)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (coupledOf RPL E ctx C d) N)
    (hCls : ProviderClassified (clsL isT BindingShape) RPL)
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] [])).1.length ≤ Nr)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] [])
      tgt beta)
    (hTr : TranscriptInclusion RPL E V ctx D law C (clsL isT BindingShape)
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) iv Nr tgt)
    (hRt : RootInclusion RPL E V ctx D law C (clsL isT BindingShape)
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) sel iv Nr tgt)
    (heps : 0 ≤ eps) (hC : CoinResample law slaw) (hPF : PatchFresh RPL slaw eps)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RPL E ctx C d)) ≤ n) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Ksplit (Qh + I) N (Qh + S + I) k + ((Nr:ℚ) * kernelC 264 + 3 * kappa Nr + 3 * beta) +
        n * (((Qh + S + I : Nat) : ℚ) * eps) + (eps0 + n * delta) +
        mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  have hHd := headInclusion_of_transcript RPL E V ctx D law C isT hver hCls hCoverage
    (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] [])
    iv Nr tgt hTr
  have h2 := B2_reuse RPL E V ctx D law C (clsL isT BindingShape) olaw
    (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] [])
    sel iv Nr tgt beta hCls hI hGp hcount hvalid hTgt hTr hHd hRt
  exact AspisRR.RealSplitFinal.rr_delivered_generic_final_split RP RPL E V ctx D x0 law olaw slaw jlaw C
    eps0 delta _ eps Qh S I k n N hver hstmt hT hd hS hR hCn hA hI (fun d hd => ⟨pad d, hGp d hd⟩) hb hLive h2
    heps hC hPF hn

#check headUnread_false_closed
#print axioms headUnread_false_closed
#check binding_unread
#print axioms binding_unread
#check transcript_coverage
#print axioms transcript_coverage

#check head_failure_transcript
#print axioms head_failure_transcript

#check headInclusion_of_transcript
#print axioms headInclusion_of_transcript

#check headInclusion_concrete
#print axioms headInclusion_concrete

#check headInclusion_unshown
#print axioms headInclusion_unshown

#check rr_delivered_generic_final_head
#print axioms rr_delivered_generic_final_head

#print AbsorbTranscriptCoverage
end AspisRR.BlitzB2d
