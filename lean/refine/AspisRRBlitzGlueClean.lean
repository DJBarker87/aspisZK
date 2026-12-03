import AspisRRBlitzGlueCoins
import AspisRRBlitzGlueCleanCore
import AspisRRBlitzGlueHiddenFinal
import AspisRRBlitzGlueBudget
import AspisRRBlitzGlueMapped
import AspisRRBlitzGlueTargets
import AspisRRBlitzGlueLaw

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzGlue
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
theorem rr_delivered_generic_final_clean
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    [Fintype Seed] [Nonempty Seed]
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (base : HonestCall.Law (Draw Secrets Bytes State Seed)) (zero : Seed × Seed)
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 deltaSwap eps deltaFresh : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (cls : Classification Bytes) (pad : Input)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) :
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
    (hSwapNonneg : 0 ≤ deltaSwap) (hSwap : SimSwapClose RP RPL (fun i => pairLaw olaw (slaw i)) deltaSwap)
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
    -- Soundness lane: actual branch inclusions and Case R selector validity.
    (hValid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTranscript : TranscriptInclusion RPL E V ctx D law C cls prog iv Nr tgt)
    (hHead : HeadInclusion RPL E V ctx D law C cls prog iv Nr tgt)
    (hRoot : RootInclusion RPL E V ctx D law C cls prog sel iv Nr tgt)
    -- Privacy lane: additive freshness given the literal raw visible tuple.
    (hEps : 0 ≤ eps) (hFreshNonneg : 0 ≤ deltaFresh)
    (hFresh : Hidden.PatchFresh RPL slaw eps deltaFresh),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Ksplit (b.work + I) N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + 3 * kappa Nr + 3 * ((Nr : ℚ) * M / Fintype.card State)) +
      b.calls * (((b.work + S + I : Nat) : ℚ) * eps + deltaFresh) + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  intro claw olaw law slaw Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads
    hAligned hLive hClassified hPatchCap hValid hTranscript hHead hRoot hEps hFreshNonneg hFresh
  have hI : OracleResample law olaw := prodLaw_resample claw olaw
  have hC : CoinResample law slaw := prodLaw_coin claw olaw slaw (independentCoins_resample base b.calls zero)
  have hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d) := by
    intro d hd
    obtain ⟨z, hz, H, rfl⟩ := mem_prodLaw claw olaw d hd
    apply realizesLazyFor_sub
    apply sub_carrierOf D pad b.submissions
    rw [coupledOf_oracle]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  exact rr_delivered_generic_final_clean_for RP RPL E V ctx D x0 law olaw slaw C eps0 deltaSwap eps deltaFresh
    b S I N P cls pad sel iv starts extra hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hClassified hPatchCap hValid hTranscript hHead hRoot hEps hFreshNonneg hFresh

end AspisRR.BlitzGlue
#check @AspisRR.BlitzGlue.rr_delivered_generic_final_clean
#print axioms AspisRR.BlitzGlue.rr_delivered_generic_final_clean
end
