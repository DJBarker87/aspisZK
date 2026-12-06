import AspisRRBlitzAll3InputCore
import AspisRRBlitzEventFamilyCoverage
import AspisRRBlitzB2aW3Bounded

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll3
open AspisRR.BlitzEvent
open AspisRR.BlitzB3fix
open AspisRR.BlitzB2aW3
open AspisRR.BlitzB2aW2
open AspisRR.BlitzB2a
open AspisRR.BlitzGlue
open AspisRR.BlitzLevelBridge (Klevel)
open AspisRR.BlitzLevelFinal (hK_level)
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

/-- Contract honest-contact bound, including mixed withheld/bottom contact and
the explicit prior-own-proof term. Family privacy and family swap are extra
instance obligations. Raw-view B3 remains unrepaired beyond its horizon. -/
theorem rr_contract_generic_level_clean_for_input
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier K : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 deltaSwap eps deltaFresh epsFwd deltaScrub : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (cls : Classification Bytes) (pad : Input)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State)
    (klaw : HonestCall.Law K) (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RPL E ctx C d)) b.submissions [] []
    let tgt := patchTargets RPL b.calls starts extra
    -- System description: verifier and publication projection.
    ∀ (hver : E.verify = verifyI D) (hstmt : RPL.base.publicationStatement = Input.statement)
    -- Privacy lane: original simulator transport and auxiliary one-call swap.
    (hTransport : FamilyVisibleTransportFor RP E ctx law C eps0)
    (hSwapNonneg : 0 ≤ deltaSwap) (hSwap : Swap.SimSwapCloseBelow RP RPL b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap)
    (hFamilySwap : FamilySimSwapFor RP RPL E ctx law C (b.calls * deltaSwap))
    (hRealAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RPL.base V (realLog RPL E ctx C d))
    -- Campaign owner: structural call ceiling, and one budget on every oracle.
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C {d with oracle := H})))
    -- Provider/system owner: simulator and verifier service read envelopes.
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) verOrigin ≤ I)
    -- Provider owner: alignment and live simulator read grammar.
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (coupledOf RPL E ctx C d) N)
    -- General law owner; discharged by the product specialization.
    (hI : OracleResample law olaw) (hC : CoinResample law slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    -- Provider owner: classification and at most P programmed points per call.
    (hClassified : ProviderClassified cls RPL) (hPatchCap : ProviderPatchCap RPL P)
    -- Soundness lane: actual branch inclusions and Case R selector validity.
    (hValid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (parser : ParserByBytes V) (frames : ExposedFrames40 RPL cls)
    (cover : FixedShownTargetCover RPL E ctx law C cls tgt)
    (hHead : HeadInclusion RPL E V ctx D law C cls prog iv Nr tgt)
    (hRoot : RootInclusion RPL E V ctx D law C cls prog sel iv Nr tgt)
    -- Horizon repair only: raw-view freshness remains, so Defect B is NOT repaired here.
    (hEps : 0 ≤ eps) (hFreshNonneg : 0 ≤ deltaFresh)
    (hFresh : Scrubbed.ReachablePatchFreshQ RPL E ctx C law klaw scrub zero b.calls eps deltaFresh)
    (hFwdNonneg : 0 ≤ epsFwd) (hFwd : Forward.ForwardFreshBelow RPL b.calls slaw epsFwd)
    (hScrubNonneg : 0 ≤ deltaScrub)
    (hScrub : Scrubbed.StoreScrubBelow RPL E ctx C law klaw scrub zero b.calls deltaScrub),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + 2 * kappa Nr + 3 * ((Nr : ℚ) * M / Fintype.card State)) +
      b.calls * (((b.work + S + I : Nat) : ℚ) * eps + deltaFresh + deltaScrub) + b.calls * ((S : ℚ) * epsFwd) + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) +
      law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) := by
  intro Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hFamilySwap hRealAligned hCalls hBudget hReads hLive
    hI hC hGp hClassified hPatchCap hValid parser frames cover hHead hRoot hEps hFreshNonneg hFresh hFwdNonneg hFwd hScrubNonneg hScrub
  have hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) callerOrigin ≤ b.work ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ b.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReads d hd H).1, (hReads d hd H).2,
      budget_submissions b _ (hBudget d hd H)⟩
  have hn := fun d (_ : d ∈ law.weights.map Prod.fst) => requests_of_callsBelow RPL E ctx C b.calls hCalls d
  have hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hTarget := targetHitBound_of_patchCap RPL law prog Nr P b.calls starts extra hPatchCap hcount
  have hTransport' := family_transport_swap RP RPL E ctx law C eps0 (b.calls * deltaSwap)
    hSwap.1 hTransport hFamilySwap
  have hK := hK_level RPL E ctx D law olaw C b.work S N I b.submissions hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 := (AspisRR.BlitzB3fix.W3Final.h3_of_patchFresh RPL E V ctx D law slaw C eps deltaFresh epsFwd deltaScrub b.work S I b.submissions b.calls
    hEps hFreshNonneg klaw scrub zero hC hFresh hFwdNonneg hFwd hScrub hb hn).2
  have hv := vpfC_avg_le RPL E V ctx RelS (extF D) law olaw hI C _ hK
  rw [← cmean_eq_mean] at h3
  have hfresh := third_wave_fresh_bound RPL E V ctx D C cls hver hstmt parser frames hClassified law olaw
    tgt cover (fun _ => pad) b.submissions Nr (fun d hd H => (hb d hd H).2.2.2)
    sel iv _ _ _ hI hGp hcount hValid hTarget hHead hRoot hv h3
  have hc : ∀ c : Coins,
      law.mass (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extF D c) (simJournal RPL E ctx C d)) +
        (eps0 + b.calls * deltaSwap) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c)) +
        law.mass (fun d => RedirectOwn RPL.base V (realLog RPL E ctx C d)) := by
    intro c
    exact contract_real_bound_family RPL E ctx law C V RelS x0 (extF D c)
      (eps0 + b.calls * deltaSwap) hTransport' hRealAligned
  have hm := cmean_mono hc
  simp only [cmean_add,cmean_const] at hm
  have e : (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) =
      (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) := by
    funext d
    unfold realLog
    rw [hSwap.1]
  have ho : (fun d => RedirectOwn RPL.base V (realLog RPL E ctx C d)) =
      (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) := by
    funext d
    unfold realLog
    rw [hSwap.1]
  rw [e, ho] at hm
  rw [← cmean_eq_mean]
  linarith

end AspisRR.BlitzAll3
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll3.rr_contract_generic_level_clean_for_input
#print axioms AspisRR.BlitzAll3.rr_contract_generic_level_clean_for_input
end
