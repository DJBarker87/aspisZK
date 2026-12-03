import AspisRRFixCFinal
import AspisRRFixERoot

/-! Final FixE composed redirect-resistance theorems:
Identical to FixD (`AspisRRFixDFinal`) except `ProviderCallInventoryDK` is replaced by the
row-indexed `ProviderCallInventoryDKT` (parameter `m : Nat`, root term `((b.calls * m * 3 : Nat) : ℚ) * (Nr * kernelC K)`):
- `rr_delivered_generic_final_fixE_for` / `_of_withheld`
- `rr_contract_generic_final_fixE_for` / `_of_withheld`
- Exact `m = 1` reduction to FixD: `fixE_delivered_bound_eq_fixD`, `fixE_contract_bound_eq_fixD`,
  `rr_delivered_generic_final_fixD_of_fixE`, `rr_contract_generic_final_fixD_of_fixE`. -/

set_option autoImplicit false
noncomputable section
namespace AspisRR.FixE
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7
open AspisRR.BlitzEvent
open AspisRR.BlitzB3fix
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzBoundary (mapProg extPub)
open AspisRR.BlitzB2aW2 (ParserByBytes)
open AspisRR.BlitzB2d (TranscriptShape BindingShape)
open AspisRR.BlitzAll4
open AspisRR.RoundKS14 (decision separatedNode)
open FS (emptyTable)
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
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
attribute [local instance] Classical.propDecidable

/-! ### 1. Delivered final theorems (FixE) -/

/-- Delivered generic final theorem (FixE): identical to `fixD` except `ProviderCallInventoryDK`
is replaced by row-indexed `ProviderCallInventoryDKT` with parameter `m`. -/
theorem rr_delivered_generic_final_fixE_for
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P m K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin m → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hAligned : SimDeliveredAlignedFor RPL E V ctx law C)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDKT RPL E ctx law C b.calls m K call invOf)
    (hHidden : HiddenReadBoundW RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * m * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro Nr M prog tgt hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hHidden
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
  have hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) callerOrigin ≤ b.work ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ b.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReads d hd H).1, (hReads d hd H).2,
      budget_submissions b _ (hBudget d hd H)⟩
  have hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Nr := by
    intro d hd H
    have h1 := readsFrom_all_le_split (entries (simJournal RPL E ctx C { d with oracle := H }))
    exact Nat.le_trans h1 (Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (hBudget d hd H).1 (hReads d hd H).1) (hReads d hd H).2)
      (Nat.le_add_right _ _))
  have hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact AspisRR.BlitzBoundary.mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions toIn hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hRt := rootInclusion_fixE RPL E V ctx D toIn law C pad b.submissions iv Nr
    StmtOK b.calls m P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred
    (fun d hd H => (hb d hd H).2.2.2)
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H))
    call invOf hProv hInv
  have hTarget := targetHitBound_of_coinOnly law prog Nr b.calls P labels hCoin.1 extra hcount
  have hTransport' := transport_swap_RP RP RPL E ctx b.calls Nr P (fun i => pairLaw olaw (slaw i))
    epsRead delta0 hEpsRead hDelta0 hSwap hPatchCap law
    (swapResampleBelow_of law olaw b.calls slaw hI hC) C hCalls hQ eps0 hTransport
  have hK := AspisRR.BlitzBoundary.hK_level RPL E ctx D law olaw C b.work S N I b.submissions toIn hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extPub toIn D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound_fixE RPL E V ctx D toIn law C pad b.submissions iv Nr
    StmtOK b.calls m P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred olaw
    (fun d hd H => (hb d hd H).2.2.2)
    call (fun d owner row k => checkedSelectorK K (rawDecoderAtFixE RPL E V ctx D toIn law C pad b.submissions iv Nr
      tgt b.calls m call invOf d owner row k))
    _ _ _ _ hI hGp hcount
    (fun d owner row k log a g h => checkedSelectorK_valid K _ log a g h)
    hTarget hRt hEarlier hv h3
  have hc : ∀ c : Coins,
      law.mass (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) +
        (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) := by
    intro c
    exact core_for RPL E V ctx RelS law (extPub toIn D c) C
      (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0))
      (fun d => cTbl (simJournal RPL E ctx C d))
      (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) hTransport' hAligned
      (fun d h => (winAnyC_reduction RPL E V ctx RelS d x0 C (extPub toIn D c)).mp h)
  have hm := cmean_mono hc
  simp only [cmean_add, cmean_const] at hm
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d; unfold realLog; rw [hSwap.1]
  rw [e] at hm
  rw [← cmean_eq_mean]
  linarith

/-- Delivered generic final theorem (FixE) taking the shrunken `WithheldOnlyPointRead` bound. -/
theorem rr_delivered_generic_final_fixE_of_withheld
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P m K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin m → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hAligned : SimDeliveredAlignedFor RPL E V ctx law C)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDKT RPL E ctx law C b.calls m K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * m * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) :=
  fun hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads hAligned hLive hI hC hGp
    hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld =>
  rr_delivered_generic_final_fixE_for RP RPL E V ctx D toIn x0 law olaw slaw C eps0 epsRead delta0 B3 B4 b S I N P m K
    StmtOK labels extra pad call invOf iv Vsrc hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv
    (hiddenReadBoundW_of_withheldOnly RPL E V ctx toIn StmtOK b.calls P labels extra (extPub toIn D) law C
      hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld)

/-! ### 2. Contract final theorems (FixE) -/

/-- Contract generic final theorem (FixE): identical to `fixD` except `ProviderCallInventoryDK`
is replaced by row-indexed `ProviderCallInventoryDKT` with parameter `m`. -/
theorem rr_contract_generic_final_fixE_for
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P m K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin m → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
    (hTransport : FamilyVisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hRealAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RPL.base V (realLog RPL E ctx C d))
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDKT RPL E ctx law C b.calls m K call invOf)
    (hHidden : HiddenReadBoundW RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * m * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro Nr M prog tgt hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls
    hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hHidden
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
  have hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) callerOrigin ≤ b.work ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ b.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReads d hd H).1, (hReads d hd H).2,
      budget_submissions b _ (hBudget d hd H)⟩
  have hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Nr := by
    intro d hd H
    have h1 := readsFrom_all_le_split (entries (simJournal RPL E ctx C { d with oracle := H }))
    exact Nat.le_trans h1 (Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (hBudget d hd H).1 (hReads d hd H).1) (hReads d hd H).2)
      (Nat.le_add_right _ _))
  have hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact AspisRR.BlitzBoundary.mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions toIn hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hRt := rootInclusion_fixE RPL E V ctx D toIn law C pad b.submissions iv Nr
    StmtOK b.calls m P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred
    (fun d hd H => (hb d hd H).2.2.2)
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H))
    call invOf hProv hInv
  have hTarget := targetHitBound_of_coinOnly law prog Nr b.calls P labels hCoin.1 extra hcount
  have hTransport' := family_transport_swap_RP RP RPL E ctx b.calls Nr P (fun i => pairLaw olaw (slaw i))
    epsRead delta0 hEpsRead hDelta0 hSwap hPatchCap law
    (swapResampleBelow_of law olaw b.calls slaw hI hC) C hCalls hQ eps0 hTransport
  have hK := AspisRR.BlitzBoundary.hK_level RPL E ctx D law olaw C b.work S N I b.submissions toIn hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extPub toIn D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound_fixE RPL E V ctx D toIn law C pad b.submissions iv Nr
    StmtOK b.calls m P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred olaw
    (fun d hd H => (hb d hd H).2.2.2)
    call (fun d owner row k => checkedSelectorK K (rawDecoderAtFixE RPL E V ctx D toIn law C pad b.submissions iv Nr
      tgt b.calls m call invOf d owner row k))
    _ _ _ _ hI hGp hcount
    (fun d owner row k log a g h => checkedSelectorK_valid K _ log a g h)
    hTarget hRt hEarlier hv h3
  have hc : ∀ c : Coins,
      law.mass (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) +
        (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) +
        witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
    intro c
    exact contract_real_bound_own_family RPL E V RelS ctx x0 law C (extPub toIn D c)
      (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) hOwnAligned hTransport' hRealAligned
  have hm := cmean_mono hc
  simp only [cmean_add, cmean_const] at hm
  have e : (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) =
      (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) := by
    funext d; unfold realLog; rw [hSwap.1]
  rw [e] at hm
  rw [← cmean_eq_mean]
  linarith

/-- Contract generic final theorem (FixE) taking the shrunken `WithheldOnlyPointRead` bound. -/
theorem rr_contract_generic_final_fixE_of_withheld
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P m K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin m → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
    (hTransport : FamilyVisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hRealAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RPL.base V (realLog RPL E ctx C d))
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDKT RPL E ctx law C b.calls m K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * m * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) :=
  fun hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls hBudget hReads
    hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld =>
  rr_contract_generic_final_fixE_for RP RPL E V ctx D toIn x0 law olaw slaw C eps0 epsRead delta0 B3 B4 b S I N P m K
    StmtOK labels extra pad call invOf iv Vsrc hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned
    hCalls hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv
    (hiddenReadBoundW_of_withheldOnly RPL E V ctx toIn StmtOK b.calls P labels extra (extPub toIn D) law C
      hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld)

/-! ### 3. Exact `m = 1` equivalence with FixD -/

/-- At `m = 1`, the FixE delivered bound is identically the FixD delivered bound. -/
theorem fixE_delivered_bound_eq_fixD
    (b : HonestCall.Budget) (S I N P K : Nat) (extra : List State)
    (eps0 epsRead delta0 B3 B4 wit : ℚ) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 1 * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) + wit =
    Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) + wit := by
  simp only [Nat.mul_one]

/-- At `m = 1`, the FixE contract bound is identically the FixD contract bound. -/
theorem fixE_contract_bound_eq_fixD
    (b : HonestCall.Budget) (S I N P K : Nat) (extra : List State)
    (eps0 epsRead delta0 B3 B4 wit ownWit : ℚ) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 1 * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) + wit + ownWit =
    Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) + wit + ownWit := by
  simp only [Nat.mul_one]

/-- Recovery of the FixD delivered-of-withheld theorem from FixE at `m = 1`. -/
theorem rr_delivered_generic_final_fixD_of_fixE
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hAligned : SimDeliveredAlignedFor RPL E V ctx law C)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDK RPL E ctx law C b.calls K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro Nr M prog tgt hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld
  have h := rr_delivered_generic_final_fixE_of_withheld RP RPL E V ctx D toIn x0 law olaw slaw C
    eps0 epsRead delta0 B3 B4 b S I N P 1 K StmtOK labels extra pad call
    (fun d owner _ k => invOf d owner k) iv Vsrc
    hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads hAligned hLive hI hC hGp
    hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier
    (providerCallInventoryDKT_of_DK RPL E ctx law C b.calls K call invOf hInv) hWithheld
  simpa only [Nat.mul_one] using h

/-- Recovery of the FixD contract-of-withheld theorem from FixE at `m = 1`. -/
theorem rr_contract_generic_final_fixD_of_fixE
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
    (hTransport : FamilyVisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hRealAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RPL.base V (realLog RPL E ctx C d))
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanS RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDK RPL E ctx law C b.calls K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro Nr M prog tgt hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls
    hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld
  have h := rr_contract_generic_final_fixE_of_withheld RP RPL E V ctx D toIn x0 law olaw slaw C
    eps0 epsRead delta0 B3 B4 b S I N P 1 K StmtOK labels extra pad call
    (fun d owner _ k => invOf d owner k) iv Vsrc
    hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls hBudget hReads hLive hI hC hGp
    hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier
    (providerCallInventoryDKT_of_DK RPL E ctx law C b.calls K call invOf hInv) hWithheld
  simpa only [Nat.mul_one] using h

end AspisRR.FixE

#check @AspisRR.FixE.rr_delivered_generic_final_fixE_for
#check @AspisRR.FixE.rr_delivered_generic_final_fixE_of_withheld
#check @AspisRR.FixE.rr_contract_generic_final_fixE_for
#check @AspisRR.FixE.rr_contract_generic_final_fixE_of_withheld
#check @AspisRR.FixE.fixE_delivered_bound_eq_fixD
#check @AspisRR.FixE.fixE_contract_bound_eq_fixD
#check @AspisRR.FixE.rr_delivered_generic_final_fixD_of_fixE
#check @AspisRR.FixE.rr_contract_generic_final_fixD_of_fixE
#print axioms AspisRR.FixE.rr_delivered_generic_final_fixE_for
#print axioms AspisRR.FixE.rr_delivered_generic_final_fixE_of_withheld
#print axioms AspisRR.FixE.rr_contract_generic_final_fixE_for
#print axioms AspisRR.FixE.rr_contract_generic_final_fixE_of_withheld
#print axioms AspisRR.FixE.fixE_delivered_bound_eq_fixD
#print axioms AspisRR.FixE.fixE_contract_bound_eq_fixD
#print axioms AspisRR.FixE.rr_delivered_generic_final_fixD_of_fixE
#print axioms AspisRR.FixE.rr_contract_generic_final_fixD_of_fixE
