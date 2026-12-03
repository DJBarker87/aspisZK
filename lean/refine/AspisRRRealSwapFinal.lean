import AspisRRRealHiddenFinal
import AspisRRRealSwap

/-! T3 (RR-REAL-SWAP-RECORD.md): `rr_delivered_generic_final_b3` applied to the
AUXILIARY provider `RPL`, with its transport premise discharged through the swap
(`transport_swap`) from the privacy lane's transport for `RP`. The real world is
the same (`RPL.base = RP.base`), so the conclusion is stated for `RP`'s real
runs. Every other premise is the existing one, now about `RPL`.

No existing file is edited. Not a security result. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RealSwapFinal
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealHiddenFinal AspisRR.RealSwap
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean)

/-- The real log of `RPL` IS the real log of `RP` (same base). -/
theorem realLog_swap {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (hb : RPL.base = RP.base) (E : Environment Pub Witness Input Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Input Bytes State Ctx) (d : Draw Secrets Bytes State Seed) :
    realLog RPL E ctx C d = realLog RP E ctx C d := by
  unfold realLog
  rw [hb]

/-- T3. THE CHAIN FOR `RPL`. Premises and owners:
* `hT` transport for `RP` (privacy lane, unchanged);
* `hd`, `hS` the swap premise (privacy lane, one call of its simulator);
* `hR` joint resampling of oracle and one call's coins (wallet-law owner);
* `hCn` at most `n` honest-call requests on every branch (campaign budget, structural);
* `hstmt`, `hA`, `hG`, `hb`, `h2`, `hPF`, `hn`: the existing premises of
  `rr_delivered_generic_final_b3`, now about `RPL`; `hI`, `hC` about the law. -/
theorem rr_delivered_generic_final_b3_swap
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed)) (jlaw : Nat → HonestCall.Law (CallDraw Bytes State Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 delta B2 eps : ℚ) (Qh S I k n : Nat)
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
    (h2 : mean (fun c : Coins => law.mass (fun d =>
      ShownReuseFailureC RPL V RelS (extF D c) (simJournal RPL E ctx C d))) ≤ B2)
    (heps : 0 ≤ eps) (hC : CoinResample law slaw) (hPF : PatchFresh RPL slaw eps)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RPL E ctx C d)) ≤ n) :
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Kcount (Qh + S + I) k + B2 + n * (((Qh + S + I : Nat) : ℚ) * eps) + (eps0 + n * delta) +
        mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  have hT' := transport_swap RP RPL E ctx jlaw delta hd hS law hR n C hCn eps0 hT
  have h := rr_delivered_generic_final_b3 RPL E V ctx D x0 law olaw slaw C (eps0 + n * delta) B2 eps Qh S I k n
    hver hstmt hT' hA hI hG hb h2 heps hC hPF hn
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d
    rw [realLog_swap RP RPL hS.1 E ctx C d, hS.1]
  rw [e] at h
  exact h

end AspisRR.RealSwapFinal

#check @AspisRR.RealSwapFinal.rr_delivered_generic_final_b3_swap
#print axioms AspisRR.RealSwapFinal.realLog_swap
#print axioms AspisRR.RealSwapFinal.rr_delivered_generic_final_b3_swap
end
