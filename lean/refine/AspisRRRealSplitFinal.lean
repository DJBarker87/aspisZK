import AspisRRRealSwapFinal
import AspisRRRealKSBridge2

/-! `rr_delivered_generic_final_b3_swap` (AspisRRRealSwapFinal.lean) with the
soundness term `Kcount (Qh + S + I) k` replaced by the origin-split bound
`Ksplit (Qh + I) N (Qh + S + I) k` of the second bridge
(AspisRRRealKSBridge2.lean): simulator-segment reads are honest-tagged and pay
capMax only at addresses that are not dead for `NodeDec`, at most `N` per run
(`SimLiveBelow`, the one added premise). Record: RR-REAL-KSBRIDGE2-RECORD.md.

No existing file is edited. Not a security result. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RealSplitFinal
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealHiddenFinal AspisRR.RealSwap
  AspisRR.RealSwapFinal
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow hK_split Ksplit_le_Kcount)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean)

/-- THE CHAIN FOR `RPL`, SPLIT FORM. The premises of
`rr_delivered_generic_final_b3_swap` plus `hLive`: in every run of every
support draw's coupled program, at most `N` simulator-segment reads are at
addresses that are not `DeadAddr NodeDec` (derivable from `SimShapeBelow`,
`simLiveBelow_of_shape`). -/
theorem rr_delivered_generic_final_split
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed)) (jlaw : Nat → HonestCall.Law (CallDraw Bytes State Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 delta B2 eps : ℚ) (Qh S I k n N : Nat)
    (hver : E.verify = verifyI D)
    (hstmt : RPL.base.publicationStatement = Input.statement)
    (hT : VisibleTransportFor RP E ctx law C eps0)
    (hd : 0 ≤ delta) (hS : SimSwapClose RP RPL jlaw delta) (hR : SwapResample law jlaw) (hCn : CallsBelow n C)
    (hA : SimDeliveredAlignedFor RPL E V ctx law C)
    (hI : OracleResample law olaw)
    (hG : ∀ d ∈ law.weights.map Prod.fst, ∃ pad : Input,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RPL E ctx C d)) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ k)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (coupledOf RPL E ctx C d) N)
    (h2 : mean (fun c : Coins => law.mass (fun d =>
      ShownReuseFailureC RPL V RelS (extF D c) (simJournal RPL E ctx C d))) ≤ B2)
    (heps : 0 ≤ eps) (hC : CoinResample law slaw) (hPF : PatchFresh RPL slaw eps)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RPL E ctx C d)) ≤ n) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Ksplit (Qh + I) N (Qh + S + I) k + B2 + n * (((Qh + S + I : Nat) : ℚ) * eps) + (eps0 + n * delta) +
        mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  have hT' := transport_swap RP RPL E ctx jlaw delta hd hS law hR n C hCn eps0 hT
  have hK := hK_split RPL E ctx D law olaw C Qh S N I k hver hstmt hG hb hLive
  have h3 := (h3_of_patchFresh RPL E V ctx D law slaw C eps Qh S I k n heps hC hPF hb hn).2
  have h := rr_delivered_avg RPL E V ctx RelS law (extF D) x0 olaw C (eps0 + n * delta) _ B2 _ hT' hA hI hK h2 h3
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d
    rw [realLog_swap RP RPL hS.1 E ctx C d, hS.1]
  rw [e] at h
  exact h

/-- The split form is never weaker than the swap form when `N ≤ S`. -/
theorem split_le_swap (Qh S I k N : Nat) (hN : N ≤ S) :
    Ksplit (Qh + I) N (Qh + S + I) k ≤ Kcount (Qh + S + I) k :=
  Ksplit_le_Kcount Qh S N I k hN

end AspisRR.RealSplitFinal

#check @AspisRR.RealSplitFinal.rr_delivered_generic_final_split
#print axioms AspisRR.RealSplitFinal.rr_delivered_generic_final_split
#print axioms AspisRR.RealSplitFinal.split_le_swap
end
