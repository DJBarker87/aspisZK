import AspisRRAvgDomSplit
import AspisWXChain

/-! Step (2) of job fd3: The FixE redirect chain with a randomised extractor
`X' : Coins' → Extractor` satisfying `AvgDominates toIn D X' δ`.
Deterministic `Dominates` is recovered as a corollary via `Coins' = Unit`, `δ = 0`. -/

namespace AspisRRAvgDom

open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7 AspisRR.FixE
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
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.RealReuseKS AspisRR.BlitzB2a
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisV8R19.OracleResampling (mean)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow hK_split)
open AspisRR.RealCaseR (Req ValidReq kernelC)
open AspisR1.BinCombinedMerkleCollision (kappa)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
open AspisR1
open AspisWX (Dominates candidatesFirst witnessAdversaryFirst winAnyFirst_reduction)

section Coverage

variable {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier Coins' : Type}
variable [Fintype Coins'] [Nonempty Coins']
variable (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed)
variable (V : PublicParser Pub Statement Nullifier) (ctx : Ctx)
variable (law : HonestCall.Law (Draw Secrets Bytes State Seed))

theorem honest_contact_sim_boundFirst_avg
    (toIn : Publication → Input) (D : Decoder)
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (x0 : Pub) (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (X' : Coins' → Extractor (Witness := SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates toIn D X' δ) :
    law.mass (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d)) ≤
      law.mass (fun d => ∀ c : Coins, FreshExtractionFailureG RP.base V RelS (extPub toIn D c)
        (simLog RP E ctx C d) (cTbl (simJournal RP E ctx C d))) +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RP.base V RelS law (witnessAdversaryFirst RP E V ctx x0 C (X' c'))) +
      δ := by
  have hle := law_mass_le_avg_add_add law
    (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d))
    (fun d => ∀ c : Coins, FreshExtractionFailureG RP.base V RelS (extPub toIn D c)
      (simLog RP E ctx C d) (cTbl (simJournal RP E ctx C d)))
    (fun c' d => WitnessGameAnyX RP.base V RelS (witnessAdversaryFirst RP E V ctx x0 C (X' c')) d)
    δ
    (fun d => by
      have hs := honest_contact_splitFirst_avg RP.base V toIn D hstmt X' δ hδ hDom
        (simLog RP E ctx C d) (cTbl (simJournal RP E ctx C d))
      have hcongr :
          mean (fun c' : Coins' =>
            ind (WitnessWinAnyX V RelS (honestStatements (simLog RP E ctx C d))
              (candidatesFirst RP.base V (X' c') (simLog RP E ctx C d)
                (cTbl (simJournal RP E ctx C d))))) =
          mean (fun c' : Coins' =>
            ind (WitnessGameAnyX RP.base V RelS (witnessAdversaryFirst RP E V ctx x0 C (X' c')) d)) := by
        rw [← cmean_eq_mean, ← cmean_eq_mean]
        refine cmean_congr (fun c' => ?_)
        rw [propext (winAnyFirst_reduction RP E V ctx RelS d x0 C (X' c'))]
      rw [hcongr] at hs
      exact hs)
  have hadv :
      mean (fun c' : Coins' =>
        law.mass (fun d => WitnessGameAnyX RP.base V RelS (witnessAdversaryFirst RP E V ctx x0 C (X' c')) d)) =
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RP.base V RelS law (witnessAdversaryFirst RP E V ctx x0 C (X' c'))) := rfl
  rw [hadv] at hle
  linarith

/-- Combined contract bound under family-dependent privacy with `witnessAdversaryFirst`
and a randomised extractor `X' : Coins' → Extractor` satisfying `AvgDominates toIn D X' δ`. -/
theorem contract_real_bound_own_familyFirst_avg
    (toIn : Publication → Input) (D : Decoder)
    (hstmt : ∀ p, RP.base.publicationStatement p = (toIn p).statement)
    (x0 : Pub) (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (X' : Coins' → Extractor (Witness := SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates toIn D X' δ)
    (eps : ℚ) (hAl : OwnProveAligned RP.base E)
    (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps)
    (hAligned : ∀ d, d ∈ law.weights.map Prod.fst →
      DeliveredAligned RP.base V (realLog RP E ctx C d)) :
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => ∀ c : Coins, FreshExtractionFailureG RP.base V RelS (extPub toIn D c)
        (simLog RP E ctx C d) (cTbl (simJournal RP E ctx C d))) + eps +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RP.base V RelS law (witnessAdversaryFirst RP E V ctx x0 C (X' c'))) +
      δ +
      witnessAdvantageAnyX RP.base V RP.base.relation law (ownWitnessAdversary RP E ctx x0 C) := by
  have hT := reference_transport_of_family RP E ctx law C eps hPrivacy
  have hpart : law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => RedirectHonestContact RP.base V (realLog RP E ctx C d) ∨
        RedirectOwn RP.base V (realLog RP E ctx C d)) :=
    mass_mono_support law _ _ (fun d hd => contract_honest_or_own RP.base V _ (hAligned d hd))
  have ht := hT (fun z =>
    (∃ k pub s, z.2[k]? = some (.verdict pub true) ∧
      V.parse (RP.base.publicationStatement pub) = some s ∧
      s ∉ deliveredBook RP.base V z.2 ∧ s ∉ seenOwnBook RP.base V (z.2.take k) ∧
      ∃ u ∈ z.1.filterMap V.parse, shares V s u) ∨
    (∃ k pub s, (z.2[k]? = some (.verdict pub true) ∧
      V.parse (RP.base.publicationStatement pub) = some s ∧
      s ∉ z.1.filterMap V.parse ∧
      ∃ u ∈ z.1.filterMap V.parse, shares V s u) ∧
      s ∈ seenOwnBook RP.base V (z.2.take k)))
  change law.mass (fun d => RedirectHonestContact RP.base V (realLog RP E ctx C d) ∨
      RedirectOwn RP.base V (realLog RP E ctx C d)) ≤
    law.mass (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d) ∨
      RedirectOwn RP.base V (simLog RP E ctx C d)) + eps at ht
  have hsplit := mass_or_le law
    (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d))
    (fun d => RedirectOwn RP.base V (simLog RP E ctx C d))
  have hhc := honest_contact_sim_boundFirst_avg RP E V ctx law toIn D hstmt x0 C X' δ hδ hDom
  have hown := redirect_own_sim_bound_anyX RP E V ctx x0 law C hAl
  linarith

end Coverage

/-! ## FixE generic contract theorem with ONE extraction and averaged dominating `X'` -/

theorem rr_contract_generic_final_fixE_for_first_avg
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier Coins' : Type}
    [Fintype Coins'] [Nonempty Coins']
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates toIn D X' δ)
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
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryFirst RPL E V ctx x0 C (X' c'))) +
      δ +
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
  have hc := contract_real_bound_own_familyFirst_avg RPL E V ctx law toIn D hstmt x0 C X' δ hδ hDom
    (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0))
    hOwnAligned hTransport' hRealAligned
  have hdomMass : ∀ c : Coins,
      law.mass (fun d => ∀ c0 : Coins,
        FreshFailureC RPL V RelS (extPub toIn D c0) (simJournal RPL E ctx C d)) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) :=
    fun c => mass_mono law _ _ (fun d hd => hd c)
  have hmean := cmean_mono hdomMass
  rw [cmean_const] at hmean
  change law.mass (fun d => ∀ c0 : Coins,
      FreshExtractionFailureG RPL.base V RelS (extPub toIn D c0)
        (simLog RPL E ctx C d) (cTbl (simJournal RPL E ctx C d))) ≤ _ at hmean
  have e : (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) =
      (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) := by
    funext d; unfold realLog; rw [hSwap.1]
  rw [e] at hc
  linarith

theorem rr_contract_generic_final_fixE_of_withheld_first_avg
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier Coins' : Type}
    [Fintype Coins'] [Nonempty Coins']
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates toIn D X' δ)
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
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryFirst RPL E V ctx x0 C (X' c'))) +
      δ +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) :=
  fun hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls hBudget hReads
    hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld =>
  rr_contract_generic_final_fixE_for_first_avg RP RPL E V ctx D toIn x0 X' δ hδ hDom law olaw slaw C
    eps0 epsRead delta0 B3 B4 b S I N P m K StmtOK labels extra pad call invOf iv Vsrc
    hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls hBudget hReads hLive
    hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv
    (hiddenReadBoundW_of_withheldOnly RPL E V ctx toIn StmtOK b.calls P labels extra (extPub toIn D) law C
      hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld)

/-- Corollary: deterministic `Dominates` is the one-point (`Unit`) case with `δ = 0`. -/
theorem rr_contract_generic_final_fixE_of_withheld_first_of_dom_cor
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (hDom : Dominates toIn D X')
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
      witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryFirst RPL E V ctx x0 C X') +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro Nr M prog tgt hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls
    hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld
  have h := rr_contract_generic_final_fixE_of_withheld_first_avg
    RP RPL E V ctx D toIn x0 (fun (_ : Unit) => X') 0 le_rfl (avgDominates_of_dominates toIn D X' hDom)
    law olaw slaw C eps0 epsRead delta0 B3 B4 b S I N P m K StmtOK labels extra pad call invOf iv Vsrc
    hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls hBudget hReads hLive
    hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld
  rw [← cmean_eq_mean, cmean_const, add_zero] at h
  exact h

#check @contract_real_bound_own_familyFirst_avg
#check @rr_contract_generic_final_fixE_for_first_avg
#check @rr_contract_generic_final_fixE_of_withheld_first_avg
#check @rr_contract_generic_final_fixE_of_withheld_first_of_dom_cor
#print axioms contract_real_bound_own_familyFirst_avg
#print axioms rr_contract_generic_final_fixE_for_first_avg
#print axioms rr_contract_generic_final_fixE_of_withheld_first_avg
#print axioms rr_contract_generic_final_fixE_of_withheld_first_of_dom_cor

end AspisRRAvgDom
