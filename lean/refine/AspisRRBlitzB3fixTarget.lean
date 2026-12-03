import AspisRRBlitzB3fixFinalBelow
import AspisRRBlitzB3fixScrubbed

/-! FALLBACK DELIVERY: exact UNPROVED TARGET TYPE, not a theorem.
The requested rr_delivered_generic_final_all_fixed name is reserved for a proof;
no Prop-valued definition uses that name. The deterministic first-divergence
residual is Scrubbed.HiddenReadScrubbedInclusion. It is deliberately NOT a
hypothesis of this target. No security result is asserted by type-checking it. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB3fix
open AspisRR.BlitzGlue
open AspisRR.BlitzLevelBridge (Klevel)
open AspisRR.BlitzB2a
open AspisRR.BlitzB2c
open AspisRR.BlitzB2d (TranscriptShape BindingShape headInclusion_concrete)
open FS (emptyTable)
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealSwap
  AspisRR.RealSwapFinal AspisRR.RealReuse AspisRR.RealReuseKS
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow hK_split)
open AspisRR.RealCaseR (Req ValidReq kernelC)
open AspisR1.BinCombinedMerkleCollision (kappa)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.MemoizedProgramLaw (eval)

/-! Clean statement on ONE explicit finite product law:
arbitrary family/other-coins factor × independent simulator coin pairs × uniform
carrier oracle. The family-and-coins factor and carrier are sampled once. No
OracleResample, CoinResample, SwapResample or lazy-guard premise remains.
This is a conditional model theorem; no identification with the existing privacy
campaign law is asserted. Honest payment requests remain campaign-chosen. -/
def rr_delivered_generic_final_all_fixed_target
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier K : Type}
    [Fintype Seed] [Nonempty Seed]
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (base : HonestCall.Law (Draw Secrets Bytes State Seed)) (zero : Seed × Seed)
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 deltaSwap eps deltaFresh epsFwd deltaScrub : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (raw : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (data : Draw Secrets Bytes State Seed → Coins → (Bytes → State) → RootData)
    (patches : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → List (Bytes × State × Nat))
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State)
    (klaw : HonestCall.Law K) (scrub : Nat → K → SimStore → SimStore) : Prop :=
    let cls := clsL TranscriptShape BindingShape
    let claw := independentCoins base b.calls zero
    let olaw := carrierLaw (carrierOf D pad b.submissions (claw.weights.map fun z => coupledOf RPL E ctx C z.1))
    let law := prodLaw claw olaw
    let slaw := coinMarginal b.calls zero
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RPL E ctx C d)) b.submissions [] []
    let tgt := patchTargets RPL b.calls starts extra
    -- System description: verifier and publication projection.
    ∀ (hver : E.verify = verifyI D) (hstmt : RPL.base.publicationStatement = Input.statement)
    -- Privacy lane: original simulator transport and auxiliary one-call swap.
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hSwapNonneg : 0 ≤ deltaSwap) (hSwap : Swap.SimSwapCloseBelow RP RPL b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap)
    -- Campaign owner: structural call ceiling, and one budget on every oracle.
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C {d with oracle := H})))
    -- Provider/system owner: simulator and verifier service read envelopes.
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) verOrigin ≤ I)
    -- Provider owner: alignment and live simulator read grammar.
    (hAligned : SimDeliveredAlignedFor RPL E V ctx law C)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (coupledOf RPL E ctx C d) N)
    -- Provider owner: classification and at most P programmed points per call.
    (hClassified : ProviderClassified cls RPL) (hPatchCap : ProviderPatchCap RPL P)
    -- Soundness/coupling and provider: b2a's restricted transcript obligations.
    (hB2aReceipt : FrozenVerifierReceipt RPL E V ctx D law C cls prog patches)
    (hB2aCover : FixedShownTargetCover RPL E ctx law C cls tgt)
    (hB2aResidual : ObstructionInclusion RPL E V ctx D law C cls prog patches iv Nr tgt)
    -- Soundness/provider: b2c's three residuals at its proved canonical cut.
    (hRootChain : RootChainResidual RPL E V ctx D law C cls prog iv Nr tgt data)
    (hRootInventory : RootInventoryResidual RPL E V ctx D law C cls prog iv Nr tgt data)
    (hRootPrefix : RootPrefixResidual RPL E V ctx D law C cls prog iv Nr tgt
      (fun d c H => canonicalCut (eval H (prog d)) (data d c H)) raw)
    -- Privacy/provider: quotient removes BOTH current-call reads and retained nonces.
    (hEps : 0 ≤ eps) (hFreshNonneg : 0 ≤ deltaFresh)
    (hFresh : Scrubbed.ReachablePatchFreshQ RPL E ctx C law klaw scrub zero b.calls eps deltaFresh)
    (hFwdNonneg : 0 ≤ epsFwd)
    (hFwd : Forward.ForwardFreshBelow RPL b.calls slaw epsFwd)
    (hScrubNonneg : 0 ≤ deltaScrub)
    (hScrub : Scrubbed.StoreScrubBelow RPL E ctx C law klaw scrub zero b.calls deltaScrub),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + 3 * kappa Nr + 3 * ((Nr : ℚ) * M / Fintype.card State)) +
      b.calls * (((b.work + S + I : Nat) : ℚ) * eps + deltaFresh + deltaScrub) +
      b.calls * ((S : ℚ) * epsFwd) + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c)))

end AspisRR.BlitzB3fix
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzB3fix.rr_delivered_generic_final_all_fixed_target
end
