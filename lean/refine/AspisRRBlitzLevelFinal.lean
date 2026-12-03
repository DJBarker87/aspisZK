import AspisRRRealSplitFinal
import AspisRRBlitzLevelBound

/-! Same composed theorem and premises as the previous split final theorem,
with internal passes charged by verifierCharge40, not 1111 times capMax.
The inherited privacy, provider, law and witness premises remain explicit. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzLevelFinal
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealHiddenFinal AspisRR.RealSwap
  AspisRR.RealSwapFinal
open AspisRR.RealKSBridge2 (SimLiveBelow)
open AspisRR.BlitzLevelBridge (Klevel)
open AspisRR.BlitzLevelBound (ksbridge_level)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean)

theorem hK_level {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (ctx : Ctx) (D : Decoder)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (C : Campaign Pub Witness Request Input Bytes State Ctx) (Qh S N I k : Nat)
    (hver : E.verify = verifyI D)
    (hstmt : RP.base.publicationStatement = AspisR1.OraclePortStoredExperimentC4.Input.statement)
    (hG : ∀ d ∈ law.weights.map Prod.fst, ∃ pad : Input,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RP E ctx C d)) k [] []))
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (coupledOf RP E ctx C d) N) :
    ∀ d ∈ law.weights.map Prod.fst, cmean (fun c : Coins => olaw.mass (fun H =>
      CFail RP.base.publicationStatement RelS (extF D c) ((coupledOf RP E ctx C d).run E.verify H))) ≤
      Klevel Qh N (Qh + S + I) k := by
  intro d hd
  obtain ⟨pad, hR⟩ := hG d hd
  rw [hstmt, hver]
  exact ksbridge_level RP E ctx D olaw C d pad Qh S N I k hver hR (hb d hd) (hLive d hd)

/-- Final composition with the sharpened soundness term. The adaptive campaign
chooses honest requests and delivery flags; the hidden family supplies statements. -/
theorem rr_delivered_generic_final_level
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
      Klevel Qh N (Qh + S + I) k + B2 + n * (((Qh + S + I : Nat) : ℚ) * eps) + (eps0 + n * delta) +
        mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  have hT' := transport_swap RP RPL E ctx jlaw delta hd hS law hR n C hCn eps0 hT
  have hK := hK_level RPL E ctx D law olaw C Qh S N I k hver hstmt hG hb hLive
  have h3 := (h3_of_patchFresh RPL E V ctx D law slaw C eps Qh S I k n heps hC hPF hb hn).2
  have h := rr_delivered_avg RPL E V ctx RelS law (extF D) x0 olaw C (eps0 + n * delta) _ B2 _ hT' hA hI hK h2 h3
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d
    rw [realLog_swap RP RPL hS.1 E ctx C d, hS.1]
  rw [e] at h
  exact h


/-- Isolated per-submission linear soundness coefficient meets 100 bits.
Collision terms, observed-call costs and all other composition branches are separate. -/
theorem per_submission_le :
    2 * AspisRowStarts40.verifierCharge40 + 1/(2:ℚ)^126 ≤
      (301361:ℚ)/(1000000 * 2^100) := by
  have hv := AspisNumeric.verifierCharge40_le_tight
  linarith [show (2:ℚ)*(15068/(100000*2^100)) + 1/2^126 ≤ 301361/(1000000*2^100) by norm_num]

end AspisRR.BlitzLevelFinal
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzLevelFinal.hK_level
#print axioms AspisRR.BlitzLevelFinal.hK_level
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzLevelFinal.rr_delivered_generic_final_level
#print axioms AspisRR.BlitzLevelFinal.rr_delivered_generic_final_level
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzLevelFinal.per_submission_le
#print axioms AspisRR.BlitzLevelFinal.per_submission_le
end
