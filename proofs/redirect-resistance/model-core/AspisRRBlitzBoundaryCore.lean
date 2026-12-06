import AspisRRBlitzBoundaryBound
import AspisRRBlitzBoundaryReuse

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzBoundary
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

/-- General-law assembly combining the compiled glue derivations with hK_level.
Final product specialization removes hI, hGp and hC.
Only the Budgeted campaign work/submission counts and system read envelopes remain. -/
theorem rr_delivered_generic_level_clean_for_pub
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap eps deltaFresh : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (cls : Classification Bytes) (pad : Input)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := patchTargets RPL b.calls starts extra
    -- System description: verifier and publication projection.
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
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
    (hFresh : Hidden.PatchFresh RPL slaw eps deltaFresh),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + 3 * kappa Nr + 3 * ((Nr : ℚ) * M / Fintype.card State)) +
      b.calls * (((b.work + S + I : Nat) : ℚ) * eps + deltaFresh) + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads hAligned hLive
    hI hC hGp hClassified hPatchCap hValid hTranscript hHead hRoot hEps hFreshNonneg hFresh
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
  have hTransport' := transport_swap RP RPL E ctx (fun i => pairLaw olaw (slaw i)) deltaSwap hSwapNonneg hSwap law
    (swapResample_of law olaw slaw hI hC) b.calls C hCalls eps0 hTransport
  have hK := hK_level RPL E ctx D law olaw C b.work S N I b.submissions toIn hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 := (hidden_bound RPL E V ctx D toIn law slaw C eps deltaFresh b.work S I b.submissions b.calls
    hEps hFreshNonneg hC hFresh hb hn).2
  have h := rr_delivered_avg RPL E V ctx RelS law (extPub toIn D) x0 olaw C (eps0 + b.calls * deltaSwap) _ _ _
    hTransport' hAligned hI hK h2 h3
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d
    unfold realLog
    rw [hSwap.1]
  rw [e] at h
  exact h
end AspisRR.BlitzBoundary
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzBoundary.rr_delivered_generic_level_clean_for_pub
#print axioms AspisRR.BlitzBoundary.rr_delivered_generic_level_clean_for_pub
end
