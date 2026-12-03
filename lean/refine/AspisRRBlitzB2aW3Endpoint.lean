import AspisRRBlitzB2aW3Corollary

/-! Existing final chain with transcript contacts routed to B2/B3, rather
than assuming the stronger original TranscriptInclusion. Honest statements
remain campaign-chosen and adaptive. This is conditional, not a security result. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW3
open HonestCall HonestCall.Rev2 AspisRR.BlitzB2a AspisRR.BlitzB2aW2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealAssemble AspisRR.RealKSBridge AspisRR.RealAssembleFinal
open AspisRR.RealHidden AspisRR.RealHiddenFinal AspisRR.RealSwap AspisRR.RealSwapFinal
open AspisRR.RealReuse AspisRR.RealReuseKS AspisRR.RealKSBridge2
open AspisRR.RealCaseR (Req ValidReq kernelC)
open AspisR1.BinCombinedMerkleCollision (kappa)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisV8R19.OracleResampling (mean)
open AspisR1.OraclePortStoredExperimentC4 (Input)

theorem rr_delivered_generic_final_reuse_b2a3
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
    (parser : ParserByBytes V) (frames : ExposedFrames40 RPL cls)
    (cover : FixedShownTargetCover RPL E ctx law C cls tgt)
    (hHd : HeadInclusion RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) iv Nr tgt)
    (hRt : RootInclusion RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) sel iv Nr tgt)
    (heps : 0 ≤ eps) (hC : CoinResample law slaw) (hPF : PatchFresh RPL slaw eps)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RPL E ctx C d)) ≤ n) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Ksplit (Qh + I) N (Qh + S + I) k + ((Nr:ℚ) * kernelC 264 + 2 * kappa Nr + 3 * beta) +
        n * (((Qh + S + I : Nat) : ℚ) * eps) + (eps0 + n * delta) +
        mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  have hT' := transport_swap RP RPL E ctx jlaw delta hd hS law hR n C hCn eps0 hT
  have hK := hK_split RPL E ctx D law olaw C Qh S N I k hver hstmt
    (fun d hd => ⟨pad d, hGp d hd⟩) hb hLive
  have hv := vpfC_avg_le RPL E V ctx RelS (extF D) law olaw hI C _ hK
  have h3 := (h3_of_patchFresh RPL E V ctx D law slaw C eps Qh S I k n heps hC hPF hb hn).2
  rw [← cmean_eq_mean] at h3
  have hfresh := third_wave_fresh_bound RPL E V ctx D C cls hver hstmt parser frames hCls law olaw
    tgt cover pad k Nr (fun d hd H => (hb d hd H).2.2.2) sel iv beta _ _ hI hGp hcount hvalid
    hTgt hHd hRt hv h3
  have hc : ∀ c : Coins,
      law.mass (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extF D c) (simJournal RPL E ctx C d)) +
        (eps0 + n * delta) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c)) := by
    intro c
    exact core_for RPL E V ctx RelS law (extF D c) C (eps0 + n * delta)
      (fun d => cTbl (simJournal RPL E ctx C d))
      (witnessAdversaryC RPL E V ctx x0 C (extF D c)) hT' hA
      (fun d h => (winAnyC_reduction RPL E V ctx RelS d x0 C (extF D c)).mp h)
  have hm := cmean_mono hc
  simp only [cmean_add,cmean_const] at hm
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d
    rw [realLog_swap RP RPL hS.1 E ctx C d,hS.1]
  rw [e] at hm
  rw [← cmean_eq_mean]
  linarith

end AspisRR.BlitzB2aW3
#print axioms AspisRR.BlitzB2aW3.rr_delivered_generic_final_reuse_b2a3
