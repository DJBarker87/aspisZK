import AspisRRBlitzB2aW3Endpoint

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

/-- Only support draws need a list-size bound. Targets stay fixed outside
oracle resampling; this discharges hTgt without an invariance assumption. -/
theorem targetHitBound_of_support {Secrets Seed O : Type}
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (prog : Draw Secrets Bytes State Seed → AspisV8R19.MemoizedProgramLaw.Program Bytes State O)
    (tgt : Draw Secrets Bytes State Seed → List State) (N M : Nat)
    (hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ N)
    (hM : ∀ d ∈ law.weights.map Prod.fst, (tgt d).length ≤ M) :
    TargetHitBound law prog tgt ((N : ℚ) * M / Fintype.card State) := by
  intro d hd
  have hpos : (0 : ℚ) < Fintype.card State := by exact_mod_cast Fintype.card_pos
  have h := targetHit_lazy (tgt d) (prog d) N (fun _ => none)
    (fun v => AspisV8R19.CausalFirstHitUnionBound.indicator (TargetHit (tgt d) v))
    (fun H _ => hcount d hd H) (fun j a h => by cases h) (fun v => le_refl _)
  refine le_trans h ?_
  apply div_le_div_of_nonneg_right _ hpos.le
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM d hd) (Nat.cast_nonneg _)

theorem rr_delivered_generic_final_reuse_b2a3_bounded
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
    (iv : State) (Nr : Nat) (tgt : Draw Secrets Bytes State Seed → List State) (M : Nat)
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
    (hM : ∀ d ∈ law.weights.map Prod.fst, (tgt d).length ≤ M)
    (parser : ParserByBytes V) (frames : ExposedFrames40 RPL cls)
    (cover : FixedShownTargetCover RPL E ctx law C cls tgt)
    (hHd : HeadInclusion RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) iv Nr tgt)
    (hRt : RootInclusion RPL E V ctx D law C cls
      (fun d => AspisRR.RoundKS2.camp D dsep (advOf (pad d) (coupledOf RPL E ctx C d)) k [] []) sel iv Nr tgt)
    (heps : 0 ≤ eps) (hC : CoinResample law slaw) (hPF : PatchFresh RPL slaw eps)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RPL E ctx C d)) ≤ n) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Ksplit (Qh + I) N (Qh + S + I) k + ((Nr:ℚ) * kernelC 264 + 2 * kappa Nr + 3 * ((Nr : ℚ) * M / Fintype.card State)) +
        n * (((Qh + S + I : Nat) : ℚ) * eps) + (eps0 + n * delta) +
        mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  exact rr_delivered_generic_final_reuse_b2a3 RP RPL E V ctx D x0 law olaw slaw jlaw C
    eps0 delta eps Qh S I k n N cls pad sel iv Nr tgt _ hver hstmt hT hd hS hR hCn hA hI hGp hb hLive
    hCls hcount hvalid
    (targetHitBound_of_support law _ tgt Nr M hcount hM) parser frames cover hHd hRt heps hC hPF hn

end AspisRR.BlitzB2aW3
#print axioms AspisRR.BlitzB2aW3.targetHitBound_of_support
#print axioms AspisRR.BlitzB2aW3.rr_delivered_generic_final_reuse_b2a3_bounded
