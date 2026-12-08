import AspisRRPageOut2Obstruction

/-!
# AspisRRPageOut2Parse — Generic Delivered-vs-Submitted Parser Bridge for `AspisRRAvgDomChain`

Proves the separate-parser variant `rr_contract_generic_final_fixE_of_withheld_first_avg_sepParser`,
generic `withPostProcess` lifting lemmas, `toInput_ne_of_proofBytes_ne`, and the `RedirectContract`
lemmas for rejected replies.
-/

set_option autoImplicit false
noncomputable section

namespace AspisRRPageOut2Parse

section GenericAvgDom

open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7 AspisRR.FixE
open AspisRR.BlitzEvent
open AspisRR.BlitzB3fix
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzBoundary (mapProg extPub)
open AspisRR.BlitzB2aW2 (ParserByBytes)
open AspisRR.BlitzB2d (TranscriptShape BindingShape)
open AspisRR.BlitzAll4
open AspisRR.RoundKS14 (decision separatedNode)
open AspisRR.BlitzGlue
open AspisRR.BlitzLevelBridge (Klevel)
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
open AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealAssemble AspisRR.RealAssembleFinal AspisRR.RealSwap AspisRR.RealKSBridge
open AspisRR.RealReuse AspisRR.RealReuseKS AspisRR.BlitzB2a
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.OracleResampling (mean)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow hK_split)
open AspisRR.RealCaseR (Req ValidReq kernelC)
open AspisR1.BinCombinedMerkleCollision (kappa)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
open AspisR1
open AspisWX (Dominates candidatesFirst witnessAdversaryFirst winAnyFirst_reduction)
open AspisRRAvgDom (AvgDominates rr_contract_generic_final_fixE_of_withheld_first_avg)

local notation "Pub" => AspisRR.Public

/-! ## 1. Statement-Congruence and Separate-Parser Variant of `AspisRRAvgDomChain` -/

private theorem allOutLog_mono {Q A R : Type} {P₁ P₂ : List (Q × A) → R → Prop}
    (h : ∀ acc r, P₁ acc r → P₂ acc r) :
    ∀ (p : HonestCall.Program Q A R) (acc : List (Q × A)),
      AllOutLog P₁ p acc → AllOutLog P₂ p acc
  | .done r, acc, hp => h acc r hp
  | .ask _ next, _, hp => fun a => allOutLog_mono h (next a) _ (hp a)

/-- `DeliveredPatchGrammarOK` depends on `toIn` ONLY through `(toIn pub).statement`. -/
theorem deliveredPatchGrammarOK_congr_stmt
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (toIn₁ toIn₂ : Publication → Input) (StmtOK : Pub → Prop) (n : Nat)
    (hstmt : ∀ p, (toIn₁ p).statement = (toIn₂ p).statement) :
    DeliveredPatchGrammarOK RP toIn₁ StmtOK n ↔
      DeliveredPatchGrammarOK RP toIn₂ StmtOK n := by
  have dir : ∀ (f g : Publication → Input), (∀ p, (f p).statement = (g p).statement) →
      DeliveredPatchGrammarOK RP f StmtOK n → DeliveredPatchGrammarOK RP g StmtOK n := by
    intro f g hfg hG i hi c r x hx m ss cc
    refine allOut_mono _ _ ?_ _ (hG i hi c r x hx m ss cc)
    intro w hw
    cases hrep : w.1.1 with
    | none => trivial
    | some pub =>
      rw [hrep] at hw
      intro qa hqa
      simpa only [hfg pub] using hw qa hqa
  exact ⟨dir toIn₁ toIn₂ hstmt, dir toIn₂ toIn₁ (fun p => (hstmt p).symm)⟩

/-- `DeliveredTranscriptPred` depends on `toIn` ONLY through `(toIn pub).statement`. -/
theorem deliveredTranscriptPred_congr_stmt
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (toIn₁ toIn₂ : Publication → Input) (StmtOK : Pub → Prop) (n : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (hstmt : ∀ p, (toIn₁ p).statement = (toIn₂ p).statement) :
    DeliveredTranscriptPred RP toIn₁ StmtOK n labels extra ↔
      DeliveredTranscriptPred RP toIn₂ StmtOK n labels extra := by
  have dir : ∀ (f g : Publication → Input), (∀ p, (f p).statement = (g p).statement) →
      DeliveredTranscriptPred RP f StmtOK n labels extra →
      DeliveredTranscriptPred RP g StmtOK n labels extra := by
    intro f g hfg hP i hi c r x hx ss sc cc
    refine allOutLog_mono ?_ _ [] (hP i hi c r x hx ss sc cc)
    intro acc1 sm hsm
    refine allOutLog_mono ?_ _ acc1 hsm
    intro acc2 w hw
    cases hrep : w.1.1 with
    | none => trivial
    | some pub =>
      rw [hrep] at hw
      intro qa hqa htf hnh hns s hdp
      simpa only [hfg pub] using
        hw qa hqa (by simpa only [hfg pub] using htf) hnh (by simpa only [hfg pub] using hns) s hdp
  exact ⟨dir toIn₁ toIn₂ hstmt, dir toIn₂ toIn₁ (fun p => (hstmt p).symm)⟩

/-- Separate-parser variant of `AspisRRAvgDomChain.rr_contract_generic_final_fixE_of_withheld_first_avg`:
`toInSub` parses submitted proofs (`hver`, `hstmt`, `hDom`, `mapProg`, `SimLiveBelow`,
`ProviderRootDataCleanS`, `extPub`), while `toInDel` parses delivered honest-call replies
(`DeliveredPatchGrammarOK`, `DeliveredTranscriptPred`). Proved directly from the existing
compiled theorem with no edits to any compiled module; only `(toInDel p).statement = (toInSub p).statement`
is needed. -/
theorem rr_contract_generic_final_fixE_of_withheld_first_avg_sepParser
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier Coins' : Type}
    [Fintype Coins'] [Nonempty Coins']
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder)
    (toInSub toInDel : Publication → Input)
    (hDelStmt : ∀ p, (toInDel p).statement = (toInSub p).statement)
    (x0 : Pub)
    (X' : Coins' → Extractor (Witness := AspisR1.SpendRelation.Wspend)
      (Publication := Publication) (Q := Bytes) (A := State))
    (δ : ℚ) (hδ : 0 ≤ δ) (hDom : AvgDominates toInSub D X' δ)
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
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toInSub (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toInSub p))
    (hstmt : ∀ p, RPL.base.publicationStatement p = (toInSub p).statement)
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
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toInSub (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toInDel StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toInDel StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanS RPL E ctx D toInSub law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDKT RPL E ctx law C b.calls m K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * m * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c' : Coins' =>
        witnessAdvantageAnyX RPL.base V RelS law
          (witnessAdversaryFirst RPL E V ctx x0 C (X' c'))) +
      δ +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) :=
  fun hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls hBudget hReads
    hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld =>
  rr_contract_generic_final_fixE_of_withheld_first_avg
    RP RPL E V ctx D toInSub x0 X' δ hδ hDom law olaw slaw C
    eps0 epsRead delta0 B3 B4 b S I N P m K StmtOK labels extra pad call invOf iv Vsrc
    hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls hBudget hReads
    hLive hI hC hGp hStmtOK hVsrc parser
    ((deliveredPatchGrammarOK_congr_stmt RPL toInDel toInSub StmtOK b.calls hDelStmt).mp hGram)
    hNoFail hPatchCap hCoin
    ((deliveredTranscriptPred_congr_stmt RPL toInDel toInSub StmtOK b.calls labels extra hDelStmt).mp hPred)
    hProv hEarlier hInv hWithheld

/-! ## 2. Lifting Provider-Local Delivered-Reply Predicates Across Post-Processing -/

private theorem allOut_bind {Q A R S : Type} {φ : R → Prop} {ψ : S → Prop}
    (p : HonestCall.Program Q A R) (f : R → HonestCall.Program Q A S)
    (hp : AllOut φ p) (hf : ∀ r, φ r → AllOut ψ (f r)) :
    AllOut ψ (p.bind f) := by
  induction p with
  | done r => exact hf r hp
  | ask _ next ih => intro a; exact ih a (hp a)

private theorem allOutLog_bind {Q A R S : Type}
    {P₁ : List (Q × A) → R → Prop} {P₂ : List (Q × A) → S → Prop}
    (p : HonestCall.Program Q A R) (f : R → HonestCall.Program Q A S)
    (acc : List (Q × A))
    (hp : AllOutLog P₁ p acc)
    (hf : ∀ acc' r, P₁ acc' r → AllOutLog P₂ (f r) acc') :
    AllOutLog P₂ (p.bind f) acc := by
  induction p generalizing acc with
  | done r => exact hf acc r hp
  | ask q next ih => intro a; exact ih a ((q, a) :: acc) (hp a)

private theorem allOutLog_of_allOut_subset {Q A R : Type}
    {φ : R → Prop} {P : List (Q × A) → R → Prop}
    (p : HonestCall.Program Q A R) (acc₀ : List (Q × A))
    (hp : AllOut φ p)
    (h : ∀ acc r, (∀ e ∈ acc₀, e ∈ acc) → φ r → P acc r) :
    AllOutLog P p acc₀ := by
  suffices ∀ (p : HonestCall.Program Q A R) (acc : List (Q × A)),
      (∀ e ∈ acc₀, e ∈ acc) → AllOut φ p → AllOutLog P p acc from
    this p acc₀ (fun _ he => he) hp
  intro p
  induction p with
  | done r => intro acc hsub hr; exact h acc r hsub hr
  | ask q next ih =>
    intro acc hsub hp a
    exact ih a ((q, a) :: acc) (fun e he => List.mem_cons_of_mem _ (hsub e he)) (hp a)

/-- Wrap a simulator `code` program with a deterministic post-processing program `post`
on successful replies. When `post` rejects (`none`), the patch is cleared to `[]`
so that `NoPatchOnFailure` is preserved. -/
def postProcessCode {Publication SimStore : Type}
    (code : HonestCall.Program Bytes State ((HonestCall.Reply Publication × Patch Bytes State) × SimStore))
    (post : Publication → HonestCall.Program Bytes State (HonestCall.Reply Publication)) :
    HonestCall.Program Bytes State ((HonestCall.Reply Publication × Patch Bytes State) × SimStore) :=
  code.bind fun w =>
    match w.1.1 with
    | none => .done ((none, []), w.2)
    | some pub =>
      (post pub).bind fun rep =>
        match rep with
        | none => .done ((none, []), w.2)
        | some pub' => .done ((some pub', w.1.2), w.2)

/-- Lift a `ProgProvider` by post-processing every simulated call's reply with `post`. -/
def withPostProcess
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (post : Request → Publication → HonestCall.Program Bytes State (HonestCall.Reply Publication)) :
    ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample :=
  { base := RP.base
    simulateP :=
      { sampler := RP.simulateP.sampler
        code := fun i c r x m ss cc => postProcessCode (RP.simulateP.code i c r x m ss cc) (post r) }
    exposed := RP.exposed }

theorem withPostProcess_deliveredPatchGrammarOK
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (post : Request → Publication → HonestCall.Program Bytes State (HonestCall.Reply Publication))
    (toInCore toInDel : Publication → Input) (StmtOK : Pub → Prop) (n : Nat)
    (hGram : DeliveredPatchGrammarOK RP toInCore StmtOK n)
    (hPost : ∀ r pub, AllOut (fun rep => ∀ pub', rep = some pub' →
      (toInDel pub').statement = (toInCore pub).statement) (post r pub)) :
    DeliveredPatchGrammarOK (withPostProcess RP post) toInDel StmtOK n := by
  intro i hi c r x hx m ss cc
  unfold withPostProcess postProcessCode
  dsimp only
  refine allOut_bind _ _ (hGram i hi c r x hx m ss cc) ?_
  intro w hw
  cases hrep : w.1.1 with
  | none => trivial
  | some pub =>
    rw [hrep] at hw
    refine allOut_bind _ _ (hPost r pub) ?_
    intro rep hrep'
    cases rep with
    | none => trivial
    | some pub' =>
      intro qa hqa
      simpa only [hrep' pub' rfl] using hw qa hqa

theorem withPostProcess_deliveredTranscriptPred
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (post : Request → Publication → HonestCall.Program Bytes State (HonestCall.Reply Publication))
    (toInCore toInDel : Publication → Input) (StmtOK : Pub → Prop) (n : Nat)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (hPred : DeliveredTranscriptPred RP toInCore StmtOK n labels extra)
    (hPost : ∀ r pub, AllOut (fun rep => ∀ pub', rep = some pub' →
      (toInDel pub').statement = (toInCore pub).statement) (post r pub)) :
    DeliveredTranscriptPred (withPostProcess RP post) toInDel StmtOK n labels extra := by
  intro i hi c r x hx ss sc cc
  unfold withPostProcess
  dsimp only
  refine allOutLog_mono ?_ _ [] (hPred i hi c r x hx ss sc cc)
  intro acc1 sm hsm
  unfold postProcessCode
  refine allOutLog_bind _ _ acc1 hsm ?_
  intro acc2 w hw
  cases hrep : w.1.1 with
  | none => trivial
  | some pub =>
    rw [hrep] at hw
    refine allOutLog_bind _ _ acc2
      (allOutLog_of_allOut_subset
        (P := fun acc rep => (∀ e ∈ acc2, e ∈ acc) ∧
          (∀ pub', rep = some pub' → (toInDel pub').statement = (toInCore pub).statement))
        (post r pub) acc2 (hPost r pub) (fun _ _ hsub hst => ⟨hsub, hst⟩)) ?_
    intro acc3 rep ⟨hsub, hst⟩
    cases rep with
    | none => trivial
    | some pub' =>
      intro qa hqa htf hnh hns s hdp
      have hstEq : (toInDel pub').statement = (toInCore pub).statement := hst pub' rfl
      have hcore := hw qa hqa (by simpa only [hstEq] using htf) hnh
        (by simpa only [hstEq] using hns) s hdp
      rcases hcore with hmem | ⟨root, hacc⟩
      · exact Or.inl hmem
      · exact Or.inr ⟨root, hsub _ (by simpa only [hstEq] using hacc)⟩

theorem withPostProcess_noPatchOnFailure
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (post : Request → Publication → HonestCall.Program Bytes State (HonestCall.Reply Publication))
    (StmtOK : Pub → Prop) (n : Nat) :
    NoPatchOnFailure (withPostProcess RP post) StmtOK n := by
  intro i hi c r x _ m ss cc
  unfold withPostProcess postProcessCode
  dsimp only
  have htriv : AllOut (fun _ => True) (RP.simulateP.code i c r x m ss cc) := by
    have aux : ∀ {O : Type} (p : HonestCall.Program Bytes State O), AllOut (fun _ => True) p := by
      intro O p
      induction p with
      | done _ => trivial
      | ask _ next ih => intro a; exact ih a
    exact aux _
  refine allOut_bind _ _ htriv ?_
  intro w _
  cases w.1.1 with
  | none => intro _; rfl
  | some pub =>
    have htriv2 : AllOut (fun _ => True) (post r pub) := by
      have aux : ∀ {O : Type} (p : HonestCall.Program Bytes State O), AllOut (fun _ => True) p := by
        intro O p
        induction p with
        | done _ => trivial
        | ask _ next ih => intro a; exact ih a
      exact aux _
    refine allOut_bind _ _ htriv2 ?_
    intro rep _
    cases rep with
    | none => intro _; rfl
    | some _ => intro h; cases h

theorem withPostProcess_patchAnswersCoinOnly
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (post : Request → Publication → HonestCall.Program Bytes State (HonestCall.Reply Publication))
    (n P : Nat) (labels : Nat → Seed → Seed → List State)
    (hCoin : PatchAnswersCoinOnly RP n P labels) :
    PatchAnswersCoinOnly (withPostProcess RP post) n P labels := by
  refine ⟨hCoin.1, fun i hi c r x ss sc cc => ?_⟩
  unfold withPostProcess
  dsimp only
  refine allOut_mono _ _ ?_ _ (hCoin.2 i hi c r x ss sc cc)
  intro sm hsm
  unfold postProcessCode
  refine allOut_bind _ _ hsm ?_
  intro w hw
  cases w.1.1 with
  | none => intro qa hqa; cases hqa
  | some pub =>
    have htriv : AllOut (fun _ => True) (post r pub) := by
      have aux : ∀ {O : Type} (p : HonestCall.Program Bytes State O), AllOut (fun _ => True) p := by
        intro O p
        induction p with
        | done _ => trivial
        | ask _ next ih => intro a; exact ih a
      exact aux _
    refine allOut_bind _ _ htriv ?_
    intro rep _
    cases rep with
    | none => intro qa hqa; cases hqa
    | some _ => exact hw

end GenericAvgDom


theorem toInput_ne_of_proofBytes_ne
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (p₁ p₂ : ManySpend2.AspisPublication.Publication)
    (hne : p₁.proofBytes ≠ p₂.proofBytes) :
    ManySpend.RplPrem.toInput parse p₁ ≠ ManySpend.RplPrem.toInput parse p₂ := by
  intro heq
  apply hne
  exact congrArg (fun i => i.stored) heq


section RedirectBehavior

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisRR.RealStatement (PublicParser shares honestBook)
open AspisRR.RealDelivered (deliveredBook)
open AspisRR.BlitzEvent (RedirectContract)
open AspisRR.FixB (NoPatchOnFailure)

local notation "Pub" => AspisRR.Public

/-- How `RedirectContract` treats a frame-rejected honest call (`reply = none`):
1. The allowed call's checked statement `x` (`V.parse x = some u`) STILL enters `honestBook V L`,
   so an accepted forged submission contacting `u` STILL triggers `RedirectContract P V L`.
2. A delivered `none` reply adds NOTHING to `deliveredBook P V vis`.
3. If `deliver = true`, the call is an `ObservedCallContact`, so if no other call published a
   contacting reply, the win is `RedirectUnpublished` (delivered-bottom), NOT withheld-only. -/
theorem honestBook_mem_of_checked
    {Public Request Publication Q A Ctx Statement Nullifier : Type}
    (V : PublicParser Public Statement Nullifier)
    (L : List (Entry Public Request Publication Q A Ctx))
    (i : Nat) (x : Public) (u : Statement)
    (hchk : Entry.event (.checked i x true) ∈ L)
    (hparse : V.parse x = some u) :
    u ∈ honestBook V L := by
  unfold honestBook honestStatements
  rw [List.mem_filterMap]
  refine ⟨x, ?_, hparse⟩
  rw [List.mem_filterMap]
  exact ⟨.event (.checked i x true), hchk, rfl⟩

theorem deliveredBook_cons_reply_none
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (vis : List (Seen Public Request Publication Q A Ctx)) :
    deliveredBook P V (.reply none :: vis) = deliveredBook P V vis := rfl

theorem redirectContract_of_rejected_reply
    {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
      Statement Nullifier : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier)
    (L : List (Entry Public Request Publication Q A Ctx))
    (i k : Nat) (x : Public) (pub : Publication) (s u : Statement)
    (hchk : Entry.event (.checked i x true) ∈ L)
    (hparseX : V.parse x = some u)
    (hver : (visible L)[k]? = some (.verdict pub true))
    (hparseP : V.parse (P.publicationStatement pub) = some s)
    (hfresh : s ∉ honestBook V L)
    (hsh : shares V s u) :
    RedirectContract P V L :=
  ⟨k, pub, s, hver, hparseP, hfresh, u, honestBook_mem_of_checked V L i x u hchk hparseX, hsh⟩

/-- Why `postProcessCode` MUST clear the patch on rejection: if a naive wrapper preserves a
non-empty core patch `patch ≠ []` when `post` rejects `some pub` to `none`, then
`NoPatchOnFailure` is false for that provider. -/
theorem naive_postProcess_violates_noPatchOnFailure
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (StmtOK : Pub → Prop) (n : Nat)
    (i : Nat) (hi : i < n) (c : Ctx) (r : Request) (x : Pub) (hx : StmtOK x)
    (m : SimSample) (ss : SimStore) (cc : Seed)
    (patch : Patch Bytes State) (ss' : SimStore)
    (hne : patch ≠ [])
    (hcode : RP.simulateP.code i c r x m ss cc = .done ((none, patch), ss')) :
    ¬ NoPatchOnFailure RP StmtOK n := by
  intro hnf
  have h := hnf i hi c r x hx m ss cc
  rw [hcode] at h
  exact hne (h rfl)

end RedirectBehavior

end AspisRRPageOut2Parse


#check @AspisRRPageOut2Parse.deliveredPatchGrammarOK_congr_stmt
#check @AspisRRPageOut2Parse.deliveredTranscriptPred_congr_stmt
#check @AspisRRPageOut2Parse.rr_contract_generic_final_fixE_of_withheld_first_avg_sepParser
#check @AspisRRPageOut2Parse.withPostProcess_deliveredPatchGrammarOK
#check @AspisRRPageOut2Parse.withPostProcess_deliveredTranscriptPred
#check @AspisRRPageOut2Parse.withPostProcess_noPatchOnFailure
#check @AspisRRPageOut2Parse.withPostProcess_patchAnswersCoinOnly
#check @AspisRRPageOut2Parse.toInput_ne_of_proofBytes_ne
#check @AspisRRPageOut2Parse.redirectContract_of_rejected_reply
#check @AspisRRPageOut2Parse.naive_postProcess_violates_noPatchOnFailure

#print axioms AspisRRPageOut2Parse.deliveredPatchGrammarOK_congr_stmt
#print axioms AspisRRPageOut2Parse.deliveredTranscriptPred_congr_stmt
#print axioms AspisRRPageOut2Parse.rr_contract_generic_final_fixE_of_withheld_first_avg_sepParser
#print axioms AspisRRPageOut2Parse.withPostProcess_deliveredPatchGrammarOK
#print axioms AspisRRPageOut2Parse.withPostProcess_deliveredTranscriptPred
#print axioms AspisRRPageOut2Parse.withPostProcess_noPatchOnFailure
#print axioms AspisRRPageOut2Parse.withPostProcess_patchAnswersCoinOnly
#print axioms AspisRRPageOut2Parse.toInput_ne_of_proofBytes_ne
#print axioms AspisRRPageOut2Parse.redirectContract_of_rejected_reply
#print axioms AspisRRPageOut2Parse.naive_postProcess_violates_noPatchOnFailure
