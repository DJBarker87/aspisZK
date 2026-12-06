import AspisRRMergeARoot
import AspisRRBlitzAll4Level
import AspisRRBlitzAll6OwnProof
import AspisRRBlitzAll5Final

/-! Unified redirect-resistance theorems (`mergeA`), combining:
(1) Delivery-only classification (`AspisRRSplitA`): `ShownByD` + `InstalledBy`,
    `DeliveredPatchGrammar`, `FixedDeliveredTargetCoverP`, `PrecommitPrefixHit`
    (`Nr * 65536 / |State|`), single-pass `TargetHit` (`Nr * M / |State|`), and
    `HiddenReadBoundW` / verifier-free `WithheldPointRead` (`B3`).
(2) Repaired root lane (`AspisRRBlitzAll7` ported to delivery classification in
    `AspisRRMergeARoot`): `ProviderRootDataCleanD` (conjunct 4 guarded by
    `NoEarlierBelowRootPatch`), explicit `EarlierBelowRootPatchBoundD` (`B4`),
    call-keyed decoder `(owner : Fin b.calls, k : Fin 3)` with pure provider-only
    `ProviderCallInventoryD` (no `ProviderHistoryInventoryOwned*`), and root kernel
    term `(b.calls * 3) * (Nr * kernelC 264)`.
(3) Own-proof bound (`AspisRRBlitzAll6OwnProof`): literal-contract theorems with
    `OwnProveAligned` replacing the own-proof term by `ownWitnessAdversary`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.MergeA
open AspisRR.SplitA AspisRR.BlitzAll5 AspisRR.BlitzAll6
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

theorem rr_delivered_generic_final_mergeA_for
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (Vsrc : PublicParser Pub Statement Nullifier) :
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
    -- Law resampling and lazy realization.
    (hI : OracleResample law olaw) (hC : CoinResample law slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    -- Provider owner: patch cap, parser agreement, delivery patch grammar, and transcript target cover.
    (hPatchCap : ProviderPatchCap RPL P)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammar RPL toIn)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    -- Provider / privacy lane: repaired delivery-keyed root-call invariant, earlier-patch bound, and per-call inventory.
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryD RPL E ctx law C b.calls call invOf)
    -- THE PLUG (delivery classification): withheld/failed calls only.
    (hHidden : HiddenReadBoundW RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC 264) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 65536 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro Nr M prog tgt hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hPatchCap hVsrc parser hGram cover hProv hEarlier hInv hHidden
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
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
  have hRt := rootInclusionNHD7_constructed RPL E V ctx D toIn law C pad b.submissions iv Nr tgt
    hver hstmt parser' hGram b.calls hCalls (fun d hd H => (hb d hd H).2.2.2) cover
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H)) call invOf hProv hInv
  have hTarget := targetHitBound_of_patchCap RPL law prog Nr P b.calls starts extra hPatchCap hcount
  have hTransport' := Swap.transport_swap RP RPL E ctx b.calls (fun i => pairLaw olaw (slaw i)) deltaSwap hSwapNonneg hSwap law
    (swapResample_of law olaw slaw hI hC) C hCalls eps0 hTransport
  have hK := AspisRR.BlitzBoundary.hK_level RPL E ctx D law olaw C b.work S N I b.submissions toIn hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extPub toIn D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound_mergeA RPL E V ctx D toIn law C pad b.submissions iv Nr tgt
    hver hstmt parser' hGram olaw cover b.calls (fun d hd H => (hb d hd H).2.2.2)
    call (fun d owner k => checkedSelector (rawDecoderAtD RPL E V ctx D toIn law C pad b.submissions iv Nr tgt b.calls call invOf d owner k))
    _ _ _ _ hI hGp hcount
    (fun d owner k log a g h => root_hvalid (fun _ => rawDecoderAtD RPL E V ctx D toIn law C pad b.submissions iv Nr tgt b.calls call invOf d owner k) d log a g h)
    hTarget hRt hEarlier hv h3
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

/-- Corollary of `rr_delivered_generic_final_mergeA_for` taking the privacy lane's
verifier-free `WithheldPointRead` bound directly. -/
theorem rr_delivered_generic_final_mergeA_of_withheld
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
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
    (hI : OracleResample law olaw) (hC : CoinResample law slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hPatchCap : ProviderPatchCap RPL P)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammar RPL toIn)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryD RPL E ctx law C b.calls call invOf)
    (hWithheld : law.mass (fun d => WithheldPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC 264) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 65536 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) :=
  fun hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads hAligned hLive hI hC hGp
    hPatchCap hVsrc parser hGram cover hProv hEarlier hInv hWithheld =>
  rr_delivered_generic_final_mergeA_for RP RPL E V ctx D toIn x0 law olaw slaw C eps0 deltaSwap B3 B4 b S I N P
    pad call invOf iv starts extra Vsrc hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads hAligned
    hLive hI hC hGp hPatchCap hVsrc parser hGram cover hProv hEarlier hInv
    (hiddenReadBoundW_of_withheldPointRead RPL E V ctx (extPub toIn D) law C B3 hWithheld)

/-- Product-law specialization of `rr_delivered_generic_final_mergeA_of_withheld`. -/
theorem rr_delivered_generic_final_mergeA
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    [Fintype Seed] [Nonempty Seed]
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (base : HonestCall.Law (Draw Secrets Bytes State Seed)) (zero : Seed × Seed)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (Vsrc : PublicParser Pub Statement Nullifier) :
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
    (hPatchCap : ProviderPatchCap RPL P)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammar RPL toIn)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryD RPL E ctx law C b.calls call invOf)
    (hWithheld : law.mass (fun d => WithheldPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC 264) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 65536 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro claw olaw law slaw Nr M tgt hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads hAligned hLive
    hPatchCap hVsrc parser hGram cover hProv hEarlier hInv hWithheld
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
  exact rr_delivered_generic_final_mergeA_of_withheld RP RPL E V ctx D toIn x0 law olaw slaw C
    eps0 deltaSwap B3 B4 b S I N P pad call invOf iv starts extra Vsrc
    hver hstmt hTransport hSwapNonneg hSwap hCalls hBudget hReads hAligned hLive hI hC hGp
    hPatchCap hVsrc parser hGram cover hProv hEarlier hInv hWithheld

theorem rr_contract_generic_final_mergeA_for
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := patchTargets RPL b.calls starts extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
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
    (hPatchCap : ProviderPatchCap RPL P)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammar RPL toIn)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryD RPL E ctx law C b.calls call invOf)
    (hHidden : HiddenReadBoundW RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC 264) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 65536 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro Nr M prog tgt hver hstmt hOwnAligned hTransport _hSwapNonneg hSwap hFamilySwap hRealAligned hCalls
    hBudget hReads hLive hI _hC hGp hPatchCap hVsrc parser hGram cover hProv hEarlier hInv hHidden
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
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
  have hRt := rootInclusionNHD7_constructed RPL E V ctx D toIn law C pad b.submissions iv Nr tgt
    hver hstmt parser' hGram b.calls hCalls (fun d hd H => (hb d hd H).2.2.2) cover
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H)) call invOf hProv hInv
  have hTarget := targetHitBound_of_patchCap RPL law prog Nr P b.calls starts extra hPatchCap hcount
  have hTransport' := family_transport_swap RP RPL E ctx law C eps0 (b.calls * deltaSwap)
    hSwap.1 hTransport hFamilySwap
  have hK := AspisRR.BlitzBoundary.hK_level RPL E ctx D law olaw C b.work S N I b.submissions toIn hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extPub toIn D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound_mergeA RPL E V ctx D toIn law C pad b.submissions iv Nr tgt
    hver hstmt parser' hGram olaw cover b.calls (fun d hd H => (hb d hd H).2.2.2)
    call (fun d owner k => checkedSelector (rawDecoderAtD RPL E V ctx D toIn law C pad b.submissions iv Nr tgt b.calls call invOf d owner k))
    _ _ _ _ hI hGp hcount
    (fun d owner k log a g h => root_hvalid (fun _ => rawDecoderAtD RPL E V ctx D toIn law C pad b.submissions iv Nr tgt b.calls call invOf d owner k) d log a g h)
    hTarget hRt hEarlier hv h3
  have hc : ∀ c : Coins,
      law.mass (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) +
        (eps0 + b.calls * deltaSwap) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) +
        witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
    intro c
    exact contract_real_bound_own_family RPL E V RelS ctx x0 law C (extPub toIn D c)
      (eps0 + b.calls * deltaSwap) hOwnAligned hTransport' hRealAligned
  have hm := cmean_mono hc
  simp only [cmean_add, cmean_const] at hm
  have e : (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) =
      (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) := by
    funext d
    unfold realLog
    rw [hSwap.1]
  rw [e] at hm
  rw [← cmean_eq_mean]
  linarith

/-- Corollary of `rr_contract_generic_final_mergeA_for` taking the privacy lane's
verifier-free `WithheldPointRead` bound directly. -/
theorem rr_contract_generic_final_mergeA_of_withheld
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := patchTargets RPL b.calls starts extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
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
    (hPatchCap : ProviderPatchCap RPL P)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammar RPL toIn)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryD RPL E ctx law C b.calls call invOf)
    (hWithheld : law.mass (fun d => WithheldPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC 264) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 65536 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) :=
  fun hver hstmt hOwnAligned hTransport hSwapNonneg hSwap hFamilySwap hRealAligned hCalls hBudget hReads
    hLive hI hC hGp hPatchCap hVsrc parser hGram cover hProv hEarlier hInv hWithheld =>
  rr_contract_generic_final_mergeA_for RP RPL E V ctx D toIn x0 law olaw slaw C eps0 deltaSwap B3 B4 b S I N P
    pad call invOf iv starts extra Vsrc hver hstmt hOwnAligned hTransport hSwapNonneg hSwap hFamilySwap hRealAligned
    hCalls hBudget hReads hLive hI hC hGp hPatchCap hVsrc parser hGram cover hProv hEarlier hInv
    (hiddenReadBoundW_of_withheldPointRead RPL E V ctx (extPub toIn D) law C B3 hWithheld)

/-- Product-law specialization of `rr_contract_generic_final_mergeA_of_withheld`. -/
theorem rr_contract_generic_final_mergeA
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    [Fintype Seed] [Nonempty Seed]
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (base : HonestCall.Law (Draw Secrets Bytes State Seed)) (zero : Seed × Seed)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 deltaSwap B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P : Nat)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (starts : Draw Secrets Bytes State Seed → Fin b.calls → CallStart Pub Request Bytes State Ctx SimStore Seed)
    (extra : List State) (Vsrc : PublicParser Pub Statement Nullifier) :
    let claw := independentCoins base b.calls zero
    let olaw := carrierLaw (carrierOf D pad b.submissions (claw.weights.map fun z => mapProg toIn (coupledOf RPL E ctx C z.1)))
    let law := prodLaw claw olaw
    let slaw := coinMarginal b.calls zero
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let tgt := patchTargets RPL b.calls starts extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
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
    (hPatchCap : ProviderPatchCap RPL P)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammar RPL toIn)
    (cover : FixedDeliveredTargetCoverP RPL E ctx law C tgt)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryD RPL E ctx law C b.calls call invOf)
    (hWithheld : law.mass (fun d => WithheldPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC 264) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 65536 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * deltaSwap) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro claw olaw law slaw Nr M tgt hver hstmt hOwnAligned hTransport hSwapNonneg hSwap hFamilySwap hRealAligned
    hCalls hBudget hReads hLive hPatchCap hVsrc parser hGram cover hProv hEarlier hInv hWithheld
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
  exact rr_contract_generic_final_mergeA_of_withheld RP RPL E V ctx D toIn x0 law olaw slaw C
    eps0 deltaSwap B3 B4 b S I N P pad call invOf iv starts extra Vsrc
    hver hstmt hOwnAligned hTransport hSwapNonneg hSwap hFamilySwap hRealAligned
    hCalls hBudget hReads hLive hI hC hGp hPatchCap hVsrc parser hGram cover hProv hEarlier hInv hWithheld

end AspisRR.MergeA

set_option pp.maxSteps 20 in
#check @AspisRR.MergeA.rr_delivered_generic_final_mergeA_for
#print axioms AspisRR.MergeA.rr_delivered_generic_final_mergeA_for
set_option pp.maxSteps 20 in
#check @AspisRR.MergeA.rr_delivered_generic_final_mergeA_of_withheld
#print axioms AspisRR.MergeA.rr_delivered_generic_final_mergeA_of_withheld
set_option pp.maxSteps 20 in
#check @AspisRR.MergeA.rr_delivered_generic_final_mergeA
#print axioms AspisRR.MergeA.rr_delivered_generic_final_mergeA
set_option pp.maxSteps 20 in
#check @AspisRR.MergeA.rr_contract_generic_final_mergeA_for
#print axioms AspisRR.MergeA.rr_contract_generic_final_mergeA_for
set_option pp.maxSteps 20 in
#check @AspisRR.MergeA.rr_contract_generic_final_mergeA_of_withheld
#print axioms AspisRR.MergeA.rr_contract_generic_final_mergeA_of_withheld
set_option pp.maxSteps 20 in
#check @AspisRR.MergeA.rr_contract_generic_final_mergeA
#print axioms AspisRR.MergeA.rr_contract_generic_final_mergeA
end
