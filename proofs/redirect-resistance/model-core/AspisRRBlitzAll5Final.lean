import AspisRRBlitzAll5Root
import AspisRRBlitzAll4Level

/-! Fifth integration (D): FINAL statements for an arbitrary publication type
with `source` and `raw` CONSTRUCTED, and ALL soundness-lane root/head premises
(`hHead`, `accept`, `queryReads`, `pathCheck`, `decode`) DISCHARGED.

Remaining soundness-lane obligation: `hHidden` (the plug, branch b3fix), plus
`hver`, `hstmt`, `parser`+`hVsrc`.  Remaining provider-owned root premises:
`hProv` (`ProviderRootData`, effective-oracle form + `LeafRecorded SaltedLeaf`)
and `hHist` (`ProviderHistoryInventoryOwned`, prefix-key inventory ownership).
Bound improved from `2 * kappa Nr + 3 * (Nr * M / |State|)` to
`kappa Nr + 2 * (Nr * M / |State|)`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzAll5
open AspisRR.BlitzEvent
open AspisRR.BlitzB3fix
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2
open AspisRR.BlitzBoundary (mapProg extPub targetHitBound_of_patchCap)
open AspisRR.BlitzB2aW2 (ParserByBytes)
open AspisRR.BlitzB2d (TranscriptShape BindingShape)
open AspisRR.BlitzAll4
open AspisRR.RoundKS14 (decision separatedNode)
open FS (emptyTable)
attribute [local instance] Classical.propDecidable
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

theorem rr_delivered_generic_final_all5_for
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap B3 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (exposed0 : Publication → List Bytes) (Vsrc : PublicParser Pub Statement Nullifier) :
    let cls := clsAll5
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := patchTargets RPL b.calls starts extra
    -- System description: verifier and publication projection.
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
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
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResample law slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    -- Provider owner: classification and at most P programmed points per call.
    (hClassified : ProviderClassified cls RPL) (hPatchCap : ProviderPatchCap RPL P)
    (hExp : RPL.exposed = exposed0) (hVsrc : V = Vsrc)
    (parser : ParserByBytes Vsrc)
    (frames : ExposedFrames40PubAt toIn exposed0 cls)
    (cover : FixedShownTargetCoverP RPL E ctx law C cls tgt)
    -- Provider owner: root-call data invariant (effective-oracle form + leaf receipts) and history ownership.
    (hProv : ProviderRootData RPL E ctx D toIn law C pad b.submissions tgt call)
    (hHist : ProviderHistoryInventoryOwned RPL E V ctx D toIn law C pad b.submissions iv Nr tgt call)
    -- THE PLUG: the whole hidden-point branch, owner soundness lane.
    (hHidden : HiddenReadBound RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + kappa Nr + 2 * ((Nr : ℚ) * M / Fintype.card State)) +
      B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro cls Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hClassified hPatchCap hExp hVsrc parser frames cover hProv hHist hHidden
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
  have frames' : ExposedFrames40Pub RPL toIn clsAll5 := frames40_of_at_pub RPL toIn clsAll5 exposed0 hExp frames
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
    exact AspisRR.BlitzBoundary.mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions toIn hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hRt := rootInclusionNH_constructed RPL E V ctx D toIn law C pad b.submissions iv Nr tgt
    hver hstmt parser' frames' hClassified (fun d hd H => (hb d hd H).2.2.2) cover
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H)) call hProv hHist
  have hTarget := targetHitBound_of_patchCap RPL law prog Nr P b.calls starts extra hPatchCap hcount
  have hTransport' := Swap.transport_swap RP RPL E ctx b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap hSwapNonneg hSwap law
    (swapResample_of law olaw slaw hI hC) C hCalls eps0 hTransport
  have hK := AspisRR.BlitzBoundary.hK_level RPL E ctx D law olaw C b.work S N I b.submissions toIn hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      HiddenPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extPub toIn D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound_all5 RPL E V ctx D toIn C hver hstmt parser' frames' hClassified law olaw
    tgt cover (fun _ => pad) b.submissions Nr (fun d hd H => (hb d hd H).2.2.2)
    (fun d => checkedSelector (rawDecoder RPL E V ctx D toIn law C pad b.submissions iv Nr tgt call d))
    iv _ _ _ hI hGp hcount (root_hvalid _) hTarget hRt hv h3
  have hc : ∀ c : Coins,
      law.mass (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) +
        (eps0 + b.calls * deltaSwap) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) := by
    intro c
    exact core_for RPL E V ctx RelS law (extPub toIn D c) C (eps0 + b.calls * deltaSwap)
      (fun d => cTbl (simJournal RPL E ctx C d))
      (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) hTransport' hAligned
      (fun d h => (winAnyC_reduction RPL E V ctx RelS d x0 C (extPub toIn D c)).mp h)
  have hm := cmean_mono hc
  simp only [cmean_add, cmean_const] at hm
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d
    unfold realLog
    rw [hSwap.1]
  rw [e] at hm
  rw [← cmean_eq_mean]
  linarith

theorem rr_delivered_generic_final_all5
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    [Fintype Seed] [Nonempty Seed]
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (base : HonestCall.Law (Draw Secrets Bytes State Seed)) (zero : Seed × Seed)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap B3 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (exposed0 : Publication → List Bytes) (Vsrc : PublicParser Pub Statement Nullifier) :
    let cls := clsAll5
    let claw := independentCoins base b.calls zero
    let olaw := carrierLaw (carrierOf D pad b.submissions (claw.weights.map fun z => mapProg toIn (coupledOf RPL E ctx C z.1)))
    let law := prodLaw claw olaw
    let slaw := coinMarginal b.calls zero
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let tgt := patchTargets RPL b.calls starts extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hSwapNonneg : 0 ≤ deltaSwap) (hSwap : Swap.SimSwapCloseBelow RP RPL b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap)
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C {d with oracle := H})))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C {d with oracle := H})) verOrigin ≤ I)
    (hAligned : SimDeliveredAlignedFor RPL E V ctx law C)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hClassified : ProviderClassified cls RPL) (hPatchCap : ProviderPatchCap RPL P)
    (hExp : RPL.exposed = exposed0) (hVsrc : V = Vsrc)
    (parser : ParserByBytes Vsrc)
    (frames : ExposedFrames40PubAt toIn exposed0 cls)
    (cover : FixedShownTargetCoverP RPL E ctx law C cls tgt)
    (hProv : ProviderRootData RPL E ctx D toIn law C pad b.submissions tgt call)
    (hHist : ProviderHistoryInventoryOwned RPL E V ctx D toIn law C pad b.submissions iv Nr tgt call)
    (hHidden : HiddenReadBound RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + kappa Nr + 2 * ((Nr : ℚ) * M / Fintype.card State)) +
      B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro cls claw olaw law slaw Nr M tgt hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads
    hAligned hLive hClassified hPatchCap hExp hVsrc parser frames cover hProv hHist hHidden
  have hI : OracleResample law olaw := prodLaw_resample claw olaw
  have hC : CoinResample law slaw := prodLaw_coin claw olaw slaw (independentCoins_resample base b.calls zero)
  have hGp : ∀ d ∈ law.weights.map Prod.fst,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []) := by
    intro d hd
    obtain ⟨z, hz, H, rfl⟩ := mem_prodLaw claw olaw d hd
    apply realizesLazyFor_sub
    apply sub_carrierOf D pad b.submissions
    rw [coupledOf_oracle]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  exact rr_delivered_generic_final_all5_for RP RPL E V ctx D toIn x0 law olaw slaw C
    eps0 deltaSwap B3 b S I N P pad call iv starts extra exposed0 Vsrc
    hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads hAligned hLive hI hC hGp
    hClassified hPatchCap hExp hVsrc parser frames cover hProv hHist hHidden

theorem rr_contract_generic_final_all5_for
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap B3 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (exposed0 : Publication → List Bytes) (Vsrc : PublicParser Pub Statement Nullifier) :
    let cls := clsAll5
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := patchTargets RPL b.calls starts extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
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
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResample law slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hClassified : ProviderClassified cls RPL) (hPatchCap : ProviderPatchCap RPL P)
    (hExp : RPL.exposed = exposed0) (hVsrc : V = Vsrc)
    (parser : ParserByBytes Vsrc)
    (frames : ExposedFrames40PubAt toIn exposed0 cls)
    (cover : FixedShownTargetCoverP RPL E ctx law C cls tgt)
    (hProv : ProviderRootData RPL E ctx D toIn law C pad b.submissions tgt call)
    (hHist : ProviderHistoryInventoryOwned RPL E V ctx D toIn law C pad b.submissions iv Nr tgt call)
    (hHidden : HiddenReadBound RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + kappa Nr + 2 * ((Nr : ℚ) * M / Fintype.card State)) +
      B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) := by
  intro cls Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hFamilySwap hRealAligned hCalls hBudget hReads
    hLive hI hC hGp hClassified hPatchCap hExp hVsrc parser frames cover hProv hHist hHidden
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
  have frames' : ExposedFrames40Pub RPL toIn clsAll5 := frames40_of_at_pub RPL toIn clsAll5 exposed0 hExp frames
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
    exact AspisRR.BlitzBoundary.mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions toIn hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hRt := rootInclusionNH_constructed RPL E V ctx D toIn law C pad b.submissions iv Nr tgt
    hver hstmt parser' frames' hClassified (fun d hd H => (hb d hd H).2.2.2) cover
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H)) call hProv hHist
  have hTarget := targetHitBound_of_patchCap RPL law prog Nr P b.calls starts extra hPatchCap hcount
  have hTransport' := family_transport_swap RP RPL E ctx law C eps0 (b.calls * deltaSwap)
    hSwap.1 hTransport hFamilySwap
  have hK := AspisRR.BlitzBoundary.hK_level RPL E ctx D law olaw C b.work S N I b.submissions toIn hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      HiddenPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extPub toIn D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound_all5 RPL E V ctx D toIn C hver hstmt parser' frames' hClassified law olaw
    tgt cover (fun _ => pad) b.submissions Nr (fun d hd H => (hb d hd H).2.2.2)
    (fun d => checkedSelector (rawDecoder RPL E V ctx D toIn law C pad b.submissions iv Nr tgt call d))
    iv _ _ _ hI hGp hcount (root_hvalid _) hTarget hRt hv h3
  have hc : ∀ c : Coins,
      law.mass (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) +
        (eps0 + b.calls * deltaSwap) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) +
        law.mass (fun d => RedirectOwn RPL.base V (realLog RPL E ctx C d)) := by
    intro c
    exact contract_real_bound_family RPL E ctx law C V RelS x0 (extPub toIn D c)
      (eps0 + b.calls * deltaSwap) hTransport' hRealAligned
  have hm := cmean_mono hc
  simp only [cmean_add, cmean_const] at hm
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

theorem rr_contract_generic_final_all5
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    [Fintype Seed] [Nonempty Seed]
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (base : HonestCall.Law (Draw Secrets Bytes State Seed)) (zero : Seed × Seed)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap B3 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (exposed0 : Publication → List Bytes) (Vsrc : PublicParser Pub Statement Nullifier) :
    let cls := clsAll5
    let claw := independentCoins base b.calls zero
    let olaw := carrierLaw (carrierOf D pad b.submissions (claw.weights.map fun z => mapProg toIn (coupledOf RPL E ctx C z.1)))
    let law := prodLaw claw olaw
    let slaw := coinMarginal b.calls zero
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let tgt := patchTargets RPL b.calls starts extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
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
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hClassified : ProviderClassified cls RPL) (hPatchCap : ProviderPatchCap RPL P)
    (hExp : RPL.exposed = exposed0) (hVsrc : V = Vsrc)
    (parser : ParserByBytes Vsrc)
    (frames : ExposedFrames40PubAt toIn exposed0 cls)
    (cover : FixedShownTargetCoverP RPL E ctx law C cls tgt)
    (hProv : ProviderRootData RPL E ctx D toIn law C pad b.submissions tgt call)
    (hHist : ProviderHistoryInventoryOwned RPL E V ctx D toIn law C pad b.submissions iv Nr tgt call)
    (hHidden : HiddenReadBound RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      ((Nr : ℚ) * kernelC 264 + kappa Nr + 2 * ((Nr : ℚ) * M / Fintype.card State)) +
      B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) := by
  intro cls claw olaw law slaw Nr M tgt hver hstmt hTransport hSwapNonneg hSwap hFamilySwap hRealAligned hCalls hBudget hReads
    hLive hClassified hPatchCap hExp hVsrc parser frames cover hProv hHist hHidden
  have hI : OracleResample law olaw := prodLaw_resample claw olaw
  have hC : CoinResample law slaw := prodLaw_coin claw olaw slaw (independentCoins_resample base b.calls zero)
  have hGp : ∀ d ∈ law.weights.map Prod.fst,
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []) := by
    intro d hd
    obtain ⟨z, hz, H, rfl⟩ := mem_prodLaw claw olaw d hd
    apply realizesLazyFor_sub
    apply sub_carrierOf D pad b.submissions
    rw [coupledOf_oracle]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  exact rr_contract_generic_final_all5_for RP RPL E V ctx D toIn x0 law olaw slaw C
    eps0 deltaSwap B3 b S I N P pad call iv starts extra exposed0 Vsrc
    hver hstmt hTransport hSwapNonneg hSwap hFamilySwap hRealAligned hCalls hBudget hReads hLive hI hC hGp
    hClassified hPatchCap hExp hVsrc parser frames cover hProv hHist hHidden

end AspisRR.BlitzAll5
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.rr_delivered_generic_final_all5_for
#print axioms AspisRR.BlitzAll5.rr_delivered_generic_final_all5_for
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.rr_delivered_generic_final_all5
#print axioms AspisRR.BlitzAll5.rr_delivered_generic_final_all5
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.rr_contract_generic_final_all5_for
#print axioms AspisRR.BlitzAll5.rr_contract_generic_final_all5_for
set_option pp.maxSteps 20 in
#check @AspisRR.BlitzAll5.rr_contract_generic_final_all5
#print axioms AspisRR.BlitzAll5.rr_contract_generic_final_all5
end
