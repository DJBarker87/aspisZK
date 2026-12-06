import AspisRRBlitzAll3EventCore

/-! Fourth integration, core.  (1) The hidden-point branch enters through ONE
named hypothesis `HiddenReadBound` (a plug, not a discharge).  (4) Two
parameters the privacy lane showed cannot be left free are explicit: the
exposure configuration `exposed0` and the source parser `Vsrc`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll4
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

/-- THE PLUG.  The mass, averaged over the extractor coins, of the hidden-read
event of the simulated run: `HiddenPatchFailureC`, the third branch of the
three-branch split (`split3C`; B3 in `rr_delivered_avg`).  OPEN: owner soundness
lane (branch aspis/blitz-b3fix-20261202).  A hypothesis, not a theorem. -/
def HiddenReadBound
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx)
    (ext : Coins → Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := Publication)
      (Q := Bytes) (A := State))
    (law : HonestCall.Law (Draw Secrets Bytes State Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx) (B3 : ℚ) : Prop :=
  mean (fun c : Coins => law.mass (fun d =>
    HiddenPatchFailureC RPL V RelS (ext c) (simJournal RPL E ctx C d))) ≤ B3

/-- The exposure configuration as an explicit function (privacy lane: conformance is
false for an arbitrary exposure, proved for the explicit decoder configuration). -/
def ExposedFrames40At (exposed0 : Input → List Bytes) (cls : Classification Bytes) : Prop :=
  ∀ pub q, q ∈ exposed0 pub → cls .transcript q → TranscriptFrame40 pub.statement q

theorem frames40_of_at
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (cls : Classification Bytes) (exposed0 : Input → List Bytes) (hExp : RPL.exposed = exposed0)
    (h : ExposedFrames40At exposed0 cls) : ExposedFrames40 RPL cls := by
  intro pub q hq hc
  have e := congrFun hExp pub
  rw [e] at hq
  exact h pub q hq hc

/-- The scrubbed hidden bound is one way to supply the plug (nothing is lost). -/
theorem hiddenReadBound_of_scrubbed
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
    HiddenReadBound RP E V ctx (extF D) law C
      (n * (((Qh + S + I : Nat) : ℚ) * eps + delta + deltaScrub) + n * ((S : ℚ) * epsFwd)) :=
  (AspisRR.BlitzB3fix.W3Final.h3_of_patchFresh RP E V ctx D law slaw C eps delta epsFwd deltaScrub Qh S I k n
    heps hd klaw scrub zero hC hPF hFwdNonneg hFwd hScrub hb hn).2

/-- Delivered-contact level theorem, hidden branch as the plug `hHidden`. -/
theorem rr_delivered_level_plug_input
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 deltaSwap B3 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (cls : Classification Bytes) (pad : Input)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (exposed0 : Input → List Bytes) (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RPL E ctx C d)) b.submissions [] []
    let tgt := patchTargets RPL b.calls starts extra
    ∀ (hver : E.verify = verifyI D) (hstmt : RPL.base.publicationStatement = Input.statement)
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hSwapNonneg : 0 ≤ deltaSwap) (hSwap : Swap.SimSwapCloseBelow RP RPL b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap)
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C {d with oracle := H})))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) verOrigin ≤ I)
    (hAligned : SimDeliveredAlignedFor RPL E V ctx law C)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (coupledOf RPL E ctx C d) N)
    (hI : OracleResample law olaw) (hC : CoinResample law slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hClassified : ProviderClassified cls RPL) (hPatchCap : ProviderPatchCap RPL P)
    (hValid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hExp : RPL.exposed = exposed0) (hVsrc : V = Vsrc)
    (parser : ParserByBytes Vsrc) (frames : ExposedFrames40At exposed0 cls)
    (cover : FixedShownTargetCover RPL E ctx law C cls tgt)
    (hHead : HeadInclusion RPL E V ctx D law C cls prog iv Nr tgt)
    (hRoot : RootInclusion RPL E V ctx D law C cls prog sel iv Nr tgt)
    (hHidden : HiddenReadBound RPL E V ctx (extF D) law C B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + 2 * kappa Nr + 3 * ((Nr : ℚ) * M / Fintype.card State)) +
      B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) := by
  intro Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads hAligned hLive
    hI hC hGp hClassified hPatchCap hValid hExp hVsrc parser frames cover hHead hRoot hHidden
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
  have frames' : ExposedFrames40 RPL cls := frames40_of_at RPL cls exposed0 hExp frames
  have hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) callerOrigin ≤ b.work ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ b.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReads d hd H).1, (hReads d hd H).2,
      budget_submissions b _ (hBudget d hd H)⟩
  have hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hTarget := targetHitBound_of_patchCap RPL law prog Nr P b.calls starts extra hPatchCap hcount
  have hTransport' := Swap.transport_swap RP RPL E ctx b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap hSwapNonneg hSwap law
    (swapResample_of law olaw slaw hI hC) C hCalls eps0 hTransport
  have hK := hK_level RPL E ctx D law olaw C b.work S N I b.submissions hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      HiddenPatchFailureC RPL V RelS (extF D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extF D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound RPL E V ctx D C cls hver hstmt parser' frames' hClassified law olaw
    tgt cover (fun _ => pad) b.submissions Nr (fun d hd H => (hb d hd H).2.2.2)
    sel iv _ _ _ hI hGp hcount hValid hTarget hHead hRoot hv h3
  have hc : ∀ c : Coins,
      law.mass (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extF D c) (simJournal RPL E ctx C d)) +
        (eps0 + b.calls * deltaSwap) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c)) := by
    intro c
    exact core_for RPL E V ctx RelS law (extF D c) C (eps0 + b.calls * deltaSwap)
      (fun d => cTbl (simJournal RPL E ctx C d))
      (witnessAdversaryC RPL E V ctx x0 C (extF D c)) hTransport' hAligned
      (fun d h => (winAnyC_reduction RPL E V ctx RelS d x0 C (extF D c)).mp h)
  have hm := cmean_mono hc
  simp only [cmean_add,cmean_const] at hm
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d
    rw [realLog_swap RP RPL hSwap.1 E ctx C d,hSwap.1]
  rw [e] at hm
  rw [← cmean_eq_mean]
  linarith

/-- Contract honest-contact level theorem, hidden branch as the plug `hHidden`. -/
theorem rr_contract_level_plug_input
    {Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Input Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Input Bytes State Ctx)
    (eps0 deltaSwap B3 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (cls : Classification Bytes) (pad : Input)
    (sel : Draw Secrets Bytes State Seed → List (Bytes × State) → Bytes → Option Req)
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (exposed0 : Input → List Bytes) (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (coupledOf RPL E ctx C d)) b.submissions [] []
    let tgt := patchTargets RPL b.calls starts extra
    ∀ (hver : E.verify = verifyI D) (hstmt : RPL.base.publicationStatement = Input.statement)
    (hTransport : FamilyVisibleTransportFor RP E ctx law C eps0)
    (hSwapNonneg : 0 ≤ deltaSwap) (hSwap : Swap.SimSwapCloseBelow RP RPL b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap)
    (hFamilySwap : FamilySimSwapFor RP RPL E ctx law C (b.calls * deltaSwap))
    (hRealAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RPL.base V (realLog RPL E ctx C d))
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C {d with oracle := H})))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) verOrigin ≤ I)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (coupledOf RPL E ctx C d) N)
    (hI : OracleResample law olaw) (hC : CoinResample law slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hClassified : ProviderClassified cls RPL) (hPatchCap : ProviderPatchCap RPL P)
    (hValid : ∀ d log a g, sel d log a = some g → ValidReq 264 log g)
    (hExp : RPL.exposed = exposed0) (hVsrc : V = Vsrc)
    (parser : ParserByBytes Vsrc) (frames : ExposedFrames40At exposed0 cls)
    (cover : FixedShownTargetCover RPL E ctx law C cls tgt)
    (hHead : HeadInclusion RPL E V ctx D law C cls prog iv Nr tgt)
    (hRoot : RootInclusion RPL E V ctx D law C cls prog sel iv Nr tgt)
    (hHidden : HiddenReadBound RPL E V ctx (extF D) law C B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + 2 * kappa Nr + 3 * ((Nr : ℚ) * M / Fintype.card State)) +
      B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extF D c))) +
      law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) := by
  intro Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hFamilySwap hRealAligned hCalls hBudget hReads hLive
    hI hC hGp hClassified hPatchCap hValid hExp hVsrc parser frames cover hHead hRoot hHidden
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
  have frames' : ExposedFrames40 RPL cls := frames40_of_at RPL cls exposed0 hExp frames
  have hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) callerOrigin ≤ b.work ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C {d with oracle := H})) ≤ b.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReads d hd H).1, (hReads d hd H).2,
      budget_submissions b _ (hBudget d hd H)⟩
  have hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hTarget := targetHitBound_of_patchCap RPL law prog Nr P b.calls starts extra hPatchCap hcount
  have hTransport' := family_transport_swap RP RPL E ctx law C eps0 (b.calls * deltaSwap)
    hSwap.1 hTransport hFamilySwap
  have hK := hK_level RPL E ctx D law olaw C b.work S N I b.submissions hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      HiddenPatchFailureC RPL V RelS (extF D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extF D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound RPL E V ctx D C cls hver hstmt parser' frames' hClassified law olaw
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

end AspisRR.BlitzAll4
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll4.hiddenReadBound_of_scrubbed
#print axioms AspisRR.BlitzAll4.hiddenReadBound_of_scrubbed
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll4.rr_delivered_level_plug_input
#print axioms AspisRR.BlitzAll4.rr_delivered_level_plug_input
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll4.rr_contract_level_plug_input
#print axioms AspisRR.BlitzAll4.rr_contract_level_plug_input
end
