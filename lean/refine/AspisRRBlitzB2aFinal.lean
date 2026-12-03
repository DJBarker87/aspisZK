import AspisRRBlitzB2aBridge

/-! Same final bound, with hTr replaced by the proved row reduction and named
remaining obligations. Target not yet established; no premise is discharged
by calling it a provider property. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RealReuseKS
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealHiddenFinal AspisRR.RealSwap
  AspisRR.RealSwapFinal AspisRR.RealReuse
open AspisRR.RealCaseR (Req EventAt ValidReq kernelC caseR_union kernelC_nonneg)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State bytes bytes_length)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean mean_congr)
open AspisV8R19.MemoizedProgramLaw (eval lazyMean)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
open AspisR1.BinCombinedMerkleCollision (Coll kappa)

theorem rr_delivered_generic_final_reuse_b2a
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed)) (jlaw : Nat → HonestCall.Law (CallDraw Bytes State Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 delta eps : ℚ) (Qh S I k n N : Nat)
    (cls : Classification Bytes) (pad : Draw Secrets Bytes State Seed → Input)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State) (Nr : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (beta : ℚ)
    (patches : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → List (Bytes × State × Nat))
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
    (hCls : ProviderClassified cls RPL)
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      (eval H (AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] [])).1.length ≤ Nr)
    (hvalid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTgt : TargetHitBound law (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] [])
      tgt beta)
    (hB2aReceipt : AspisRR.BlitzB2a.FrozenVerifierReceipt RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) patches)
    (hB2aCover : AspisRR.BlitzB2a.FixedShownTargetCover RPL E ctx law C cls tgt)
    (hB2aResidual : AspisRR.BlitzB2a.ObstructionInclusion RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) patches iv Nr tgt)
    (hHd : HeadInclusion RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) iv Nr tgt)
    (hRt : RootInclusion RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) sel iv Nr tgt)
    (heps : 0 ≤ eps) (hC : CoinResample law slaw) (hPF : PatchFresh RPL slaw eps)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RPL E ctx C d)) ≤ n) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Ksplit (Qh + I) N (Qh + S + I) k + ((Nr:ℚ) * kernelC 264 + 3 * kappa Nr + 3 * beta) +
        n * (((Qh + S + I : Nat) : ℚ) * eps) + (eps0 + n * delta) +
        mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  have hTr := AspisRR.BlitzB2a.transcript_inclusion_of_obstruction RPL E V ctx D law C cls
    (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) patches iv Nr tgt hB2aReceipt hB2aCover hB2aResidual
  have h2 := B2_reuse RPL E V ctx D law C cls olaw
    (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] [])
    sel iv Nr tgt beta hCls hI hGp hcount hvalid hTgt hTr hHd hRt
  exact AspisRR.RealSplitFinal.rr_delivered_generic_final_split RP RPL E V ctx D x0 law olaw slaw jlaw C
    eps0 delta _ eps Qh S I k n N hver hstmt hT hd hS hR hCn hA hI (fun d hd => ⟨pad d, hGp d hd⟩) hb hLive h2
    heps hC hPF hn

end AspisRR.RealReuseKS
#check AspisRR.RealReuseKS.rr_delivered_generic_final_reuse_b2a
#print axioms AspisRR.RealReuseKS.rr_delivered_generic_final_reuse_b2a
end
