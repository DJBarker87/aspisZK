import AspisRRBlitzBoundaryCore
import AspisRRBlitzB3fixW3Final
import AspisRRBlitzB3fixSwap

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll3
open AspisRR.BlitzBoundary
open AspisRR.BlitzGlue
open AspisRR.BlitzLevelBridge (Klevel)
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

theorem hidden_bound_scrubbed_pub
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier K : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps delta epsFwd deltaScrub : ℚ) (Qh S I k n : Nat) (heps : 0 ≤ eps) (hd : 0 ≤ delta)
    (klaw : HonestCall.Law K) (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed)
    (hC : CoinResample law slaw) (hPF : AspisRR.BlitzB3fix.Scrubbed.ReachablePatchFreshQ RP E ctx C law klaw scrub zero n eps delta)
    (hFwdNonneg : 0 ≤ epsFwd) (hFwd : AspisRR.BlitzB3fix.Forward.ForwardFreshBelow RP n slaw epsFwd)
    (hScrub : AspisRR.BlitzB3fix.Scrubbed.StoreScrubBelow RP E ctx C law klaw scrub zero n deltaScrub)
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RP E ctx C d)) ≤ n) :
    (∀ c : Coins, law.mass (fun d => HiddenPatchFailureC RP V RelS (AspisRR.BlitzBoundary.extPub toIn D c) (simJournal RP E ctx C d)) ≤
        n * (((Qh + S + I : Nat) : ℚ) * eps + delta + deltaScrub) + n * ((S : ℚ) * epsFwd)) ∧
      mean (fun c : Coins => law.mass (fun d =>
        HiddenPatchFailureC RP V RelS (AspisRR.BlitzBoundary.extPub toIn D c) (simJournal RP E ctx C d))) ≤
        n * (((Qh + S + I : Nat) : ℚ) * eps + delta + deltaScrub) + n * ((S : ℚ) * epsFwd) := by
  have hT : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RP E ctx C d)) ≤ n ∧
      nReads (entries (simJournal RP E ctx C d)) ≤ Qh + S + I ∧
      readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S := by
    intro d hd
    obtain ⟨b1, b2, b3, _⟩ := hb d hd d.oracle
    have c1 : readsFrom (entries (simJournal RP E ctx C d)) callerOrigin ≤ Qh := b1
    have c2 : readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S := b2
    have c3 : readsFrom (entries (simJournal RP E ctx C d)) verOrigin ≤ I := b3
    refine ⟨hn d hd, ?_, c2⟩
    rw [nReads_eq]
    omega
  have hc : ∀ c : Coins, law.mass (fun d => HiddenPatchFailureC RP V RelS (AspisRR.BlitzBoundary.extPub toIn D c) (simJournal RP E ctx C d)) ≤
      n * (((Qh + S + I : Nat) : ℚ) * eps + delta + deltaScrub) + n * ((S : ℚ) * epsFwd) :=
    fun c => le_trans (mass_mono law _ _ (fun d h => hiddenC_sub RP V RelS (AspisRR.BlitzBoundary.extPub toIn D c) _ h))
      (AspisRR.BlitzB3fix.W3Mass.hidden_read_le RP E ctx C law slaw klaw scrub zero n (Qh + S + I) S
        eps delta epsFwd deltaScrub hFwdNonneg hC hPF hFwd hScrub hT)
  refine ⟨hc, ?_⟩
  rw [← cmean_eq_mean]
  calc cmean (fun c : Coins => law.mass (fun d =>
        HiddenPatchFailureC RP V RelS (AspisRR.BlitzBoundary.extPub toIn D c) (simJournal RP E ctx C d)))
      ≤ cmean (fun _ : Coins => (n : ℚ) * (((Qh + S + I : Nat) : ℚ) * eps + delta + deltaScrub) + n * ((S : ℚ) * epsFwd)) := cmean_mono hc
    _ = n * (((Qh + S + I : Nat) : ℚ) * eps + delta + deltaScrub) + n * ((S : ℚ) * epsFwd) := cmean_const _


/-- General-law assembly combining the compiled glue derivations with hK_level.
Final product specialization removes hI, hGp and hC.
Only the Budgeted campaign work/submission counts and system read envelopes remain. -/
theorem rr_delivered_generic_level_clean_for_pub
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier K : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap eps deltaFresh epsFwd deltaScrub : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (cls : Classification Bytes) (pad : Input)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State)
    (klaw : HonestCall.Law K) (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := patchTargets RPL b.calls starts extra
    -- System description: verifier and publication projection.
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    -- Privacy lane: original simulator transport and auxiliary one-call swap.
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hSwapNonneg : 0 ≤ deltaSwap) (hSwap : AspisRR.BlitzB3fix.Swap.SimSwapCloseBelow RP RPL b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap)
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
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    -- General law owner; discharged by the product specialization.
    (hI : OracleResample law olaw) (hC : CoinResample law slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    -- Provider owner: classification and at most P programmed points per call.
    (hClassified : ProviderClassified cls RPL) (hPatchCap : ProviderPatchCap RPL P)
    -- Soundness lane: actual branch inclusions and Case R selector validity.
    (hValid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTranscript : TranscriptInclusion RPL E V ctx D toIn law C cls prog iv Nr tgt)
    (hHead : HeadInclusion RPL E V ctx D toIn law C cls prog iv Nr tgt)
    (hRoot : RootInclusion RPL E V ctx D toIn law C cls prog sel iv Nr tgt)
    -- Privacy lane: additive freshness given the literal raw visible tuple.
    (hEps : 0 ≤ eps) (hFreshNonneg : 0 ≤ deltaFresh)
    (hFresh : AspisRR.BlitzB3fix.Scrubbed.ReachablePatchFreshQ RPL E ctx C law klaw scrub zero b.calls eps deltaFresh)
    (hFwdNonneg : 0 ≤ epsFwd) (hFwd : AspisRR.BlitzB3fix.Forward.ForwardFreshBelow RPL b.calls slaw epsFwd)
    (hScrubNonneg : 0 ≤ deltaScrub)
    (hScrub : AspisRR.BlitzB3fix.Scrubbed.StoreScrubBelow RPL E ctx C law klaw scrub zero b.calls deltaScrub),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + 3 * kappa Nr + 3 * ((Nr : ℚ) * M / Fintype.card State)) +
      b.calls * (((b.work + S + I : Nat) : ℚ) * eps + deltaFresh + deltaScrub) + b.calls * ((S : ℚ) * epsFwd) + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads hAligned hLive
    hI hC hGp hClassified hPatchCap hValid hTranscript hHead hRoot hEps hFreshNonneg hFresh hFwdNonneg hFwd hScrubNonneg hScrub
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
    exact mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions toIn hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hTarget := targetHitBound_of_patchCap RPL law prog Nr P b.calls starts extra hPatchCap hcount
  have h2 := B2_reuse RPL E V ctx D toIn law C cls olaw prog sel iv Nr tgt _ hClassified hI hGp
    hcount hValid hTarget hTranscript hHead hRoot
  have hTransport' := AspisRR.BlitzB3fix.Swap.transport_swap RP RPL E ctx b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap hSwapNonneg hSwap law
    (swapResample_of law olaw slaw hI hC) C hCalls eps0 hTransport
  have hK := hK_level RPL E ctx D law olaw C b.work S N I b.submissions toIn hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 := (hidden_bound_scrubbed_pub RPL E V ctx D toIn law slaw C eps deltaFresh epsFwd deltaScrub b.work S I b.submissions b.calls
    hEps hFreshNonneg klaw scrub zero hC hFresh hFwdNonneg hFwd hScrub hb hn).2
  have h := rr_delivered_avg RPL E V ctx RelS law (extPub toIn D) x0 olaw C (eps0 + b.calls * deltaSwap) _ _ _
    hTransport' hAligned hI hK h2 h3
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d
    unfold realLog
    rw [hSwap.1]
  rw [e] at h
  rw [← cmean_eq_mean]
  linarith
set_option pp.maxSteps 20 in
#check @hidden_bound_scrubbed_pub
#print axioms hidden_bound_scrubbed_pub
end AspisRR.BlitzAll3
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll3.rr_delivered_generic_level_clean_for_pub
#print axioms AspisRR.BlitzAll3.rr_delivered_generic_level_clean_for_pub
end
