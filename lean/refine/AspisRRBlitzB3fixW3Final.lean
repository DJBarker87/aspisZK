import AspisRRBlitzB3fixW3Mass
import AspisRRBlitzB3fixTarget

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB3fix.W3Final
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean)

/-- `h3`, for every extractor coin and hence averaged. -/
theorem h3_of_patchFresh
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier K : Type}
    (RP : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps delta epsFwd deltaScrub : ℚ) (Qh S I k n : Nat) (heps : 0 ≤ eps) (hd : 0 ≤ delta)
    (klaw : HonestCall.Law K) (scrub : Nat → K → SimStore → SimStore) (zero : Seed × Seed)
    (hC : CoinResample law slaw) (hPF : Scrubbed.ReachablePatchFreshQ RP E ctx C law klaw scrub zero n eps delta)
    (hFwdNonneg : 0 ≤ epsFwd) (hFwd : Forward.ForwardFreshBelow RP n slaw epsFwd)
    (hScrub : Scrubbed.StoreScrubBelow RP E ctx C law klaw scrub zero n deltaScrub)
    (hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C { d with oracle := H })) ≤ k)
    (hn : ∀ d ∈ law.weights.map Prod.fst, requestCount (entries (simJournal RP E ctx C d)) ≤ n) :
    (∀ c : Coins, law.mass (fun d => HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)) ≤
        n * (((Qh + S + I : Nat) : ℚ) * eps + delta + deltaScrub) + n * ((S : ℚ) * epsFwd)) ∧
      mean (fun c : Coins => law.mass (fun d =>
        HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d))) ≤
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
  have hc : ∀ c : Coins, law.mass (fun d => HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)) ≤
      n * (((Qh + S + I : Nat) : ℚ) * eps + delta + deltaScrub) + n * ((S : ℚ) * epsFwd) :=
    fun c => le_trans (mass_mono law _ _ (fun d h => hiddenC_sub RP V RelS (extF D c) _ h))
      (W3Mass.hidden_read_le RP E ctx C law slaw klaw scrub zero n (Qh + S + I) S
        eps delta epsFwd deltaScrub hFwdNonneg hC hPF hFwd hScrub hT)
  refine ⟨hc, ?_⟩
  rw [← cmean_eq_mean]
  calc cmean (fun c : Coins => law.mass (fun d =>
        HiddenPatchFailureC RP V RelS (extF D c) (simJournal RP E ctx C d)))
      ≤ cmean (fun _ : Coins => (n : ℚ) * (((Qh + S + I : Nat) : ℚ) * eps + delta + deltaScrub) + n * ((S : ℚ) * epsFwd)) := cmean_mono hc
    _ = n * (((Qh + S + I : Nat) : ℚ) * eps + delta + deltaScrub) + n * ((S : ℚ) * epsFwd) := cmean_const _

end AspisRR.BlitzB3fix.W3Final
#check @AspisRR.BlitzB3fix.W3Final.h3_of_patchFresh
#print axioms AspisRR.BlitzB3fix.W3Final.h3_of_patchFresh
end

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB3fix.W3Final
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

/-- General-law assembly combining the compiled glue derivations with hK_level.
Final product specialization removes hI, hGp and hC.
Only the Budgeted campaign work/submission counts and system read envelopes remain. -/
theorem rr_delivered_generic_level_clean_for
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
    -- General law owner; discharged by the product specialization.
    (hI : OracleResample law olaw) (hC : CoinResample law slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    -- Provider owner: classification and at most P programmed points per call.
    (hClassified : ProviderClassified cls RPL) (hPatchCap : ProviderPatchCap RPL P)
    -- Soundness lane: actual branch inclusions and Case R selector validity.
    (hValid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hTranscript : TranscriptInclusion RPL E V ctx D law C cls prog iv Nr tgt)
    (hHead : HeadInclusion RPL E V ctx D law C cls prog iv Nr tgt)
    (hRoot : RootInclusion RPL E V ctx D law C cls prog sel iv Nr tgt)
    -- Provider-local quotient, fixed-list forward and store-scrub premises.
    (hEps : 0 ≤ eps) (hFreshNonneg : 0 ≤ deltaFresh)
    (hFresh : Scrubbed.ReachablePatchFreshQ RPL E ctx C law klaw scrub zero b.calls eps deltaFresh)
    (hFwdNonneg : 0 ≤ epsFwd) (hFwd : Forward.ForwardFreshBelow RPL b.calls slaw epsFwd)
    (hScrubNonneg : 0 ≤ deltaScrub)
    (hScrub : Scrubbed.StoreScrubBelow RPL E ctx C law klaw scrub zero b.calls deltaScrub),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + 3 * kappa Nr + 3 * ((Nr : ℚ) * M / Fintype.card State)) +
      b.calls * (((b.work + S + I : Nat) : ℚ) * eps + deltaFresh + deltaScrub) +
      b.calls * ((S : ℚ) * epsFwd) + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  intro Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads hAligned hLive
    hI hC hGp hClassified hPatchCap hValid hTranscript hHead hRoot hEps hFreshNonneg hFresh
    hFwdNonneg hFwd hScrubNonneg hScrub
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
  have h2 := B2_reuse RPL E V ctx D law C cls olaw prog sel iv Nr tgt _ hClassified hI hGp
    hcount hValid hTarget hTranscript hHead hRoot
  have hTransport' := Swap.transport_swap RP RPL E ctx b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap hSwapNonneg hSwap law
    (swapResample_of law olaw slaw hI hC) C hCalls eps0 hTransport
  have hK := hK_level RPL E ctx D law olaw C b.work S N I b.submissions hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 := (h3_of_patchFresh RPL E V ctx D law slaw C eps deltaFresh epsFwd deltaScrub b.work S I b.submissions b.calls
    hEps hFreshNonneg klaw scrub zero hC hFresh hFwdNonneg hFwd hScrub hb hn).2
  have h := rr_delivered_avg RPL E V ctx RelS law (extF D) x0 olaw C (eps0 + b.calls * deltaSwap) _ _ _
    hTransport' hAligned hI hK h2 h3
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d
    rw [realLog_swap RP RPL hSwap.1 E ctx C d, hSwap.1]
  rw [e] at h
  simpa only [M, cmean_eq_mean, add_assoc] using h
end AspisRR.BlitzB3fix.W3Final
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzB3fix.W3Final.rr_delivered_generic_level_clean_for
#print axioms AspisRR.BlitzB3fix.W3Final.rr_delivered_generic_level_clean_for
end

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

/-- The fixed final conditional model theorem. Honest statements are chosen
by campaign requests. All three revised provider premises remain explicit;
no real RP_L instantiation or production-law identification is asserted. -/
theorem rr_delivered_generic_final_all_fixed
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
    (klaw : HonestCall.Law K) (scrub : Nat → K → SimStore → SimStore) :
    rr_delivered_generic_final_all_fixed_target RP RPL E V ctx D x0 base zero C
      eps0 deltaSwap eps deltaFresh epsFwd deltaScrub b S I N P pad raw data patches iv starts extra klaw scrub := by
  unfold rr_delivered_generic_final_all_fixed_target
  intro cls claw olaw law slaw Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads
    hAligned hLive hClassified hPatchCap hB2aReceipt hB2aCover hB2aResidual
    hRootChain hRootInventory hRootPrefix hEps hFreshNonneg hFresh
    hFwdNonneg hFwd hScrubNonneg hScrub
  have hI : OracleResample law olaw := prodLaw_resample claw olaw
  have hC : CoinResample law slaw := prodLaw_coin claw olaw slaw (independentCoins_resample base b.calls zero)
  have hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d) := by
    intro d hd
    obtain ⟨z, hz, H, rfl⟩ := mem_prodLaw claw olaw d hd
    apply realizesLazyFor_sub
    apply sub_carrierOf D pad b.submissions
    rw [coupledOf_oracle]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  have hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions hver
      (fun H => ⟨(hBudget d hd H).1, (hReads d hd H).1, (hReads d hd H).2⟩)
  have hTranscript := transcript_inclusion_of_obstruction RPL E V ctx D law C cls prog patches
    iv Nr tgt hB2aReceipt hB2aCover hB2aResidual
  have hHead := headInclusion_concrete RPL E V ctx D law C hver hClassified prog iv Nr tgt hTranscript
  have hRoot := rootInclusion_of_canonical RPL E V ctx D law C cls prog iv Nr tgt data raw
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H))
    hRootChain hRootInventory hRootPrefix
  exact W3Final.rr_delivered_generic_level_clean_for RP RPL E V ctx D x0 law olaw slaw C eps0 deltaSwap eps deltaFresh epsFwd deltaScrub
    b S I N P cls pad (fun d => checkedSelector (raw d)) iv starts extra klaw scrub zero
    hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hClassified hPatchCap (root_hvalid raw) hTranscript hHead hRoot
    hEps hFreshNonneg hFresh hFwdNonneg hFwd hScrubNonneg hScrub

end AspisRR.BlitzB3fix
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzB3fix.rr_delivered_generic_final_all_fixed
#print axioms AspisRR.BlitzB3fix.rr_delivered_generic_final_all_fixed
end
