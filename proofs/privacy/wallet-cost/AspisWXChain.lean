import AspisWXDominates
import AspisRRFixEFinal

/-! Restatement of the redirect-resistance chain for the one-extraction first-position
adversary `witnessAdversaryFirst` and an arbitrary dominating extractor `X'`:
1. `honest_contact_sim_boundFirst`, `honest_contact_real_boundFirst`, `contract_real_boundFirst`
   (replacing `AspisRRBlitzEventCoverage`).
2. `contract_real_bound_familyFirst`, `withheld_only_real_bound_familyFirst`
   (replacing `AspisRRBlitzEventFamilyCoverage`).
3. `contract_real_bound_own_familyFirst` (replacing `AspisRRBlitzAll6OwnProof.contract_real_bound_own_family`).
4. `rr_contract_generic_final_fixE_for_first`, `rr_contract_generic_final_fixE_of_withheld_first`
   (replacing `AspisRRFixEFinal`, eliminating the mean over extractor coins: ONE adversary,
   at most ONE extraction). -/

set_option autoImplicit false
noncomputable section

namespace AspisWX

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
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealSwap
  AspisRR.RealSwapFinal AspisRR.RealReuse AspisRR.RealReuseKS
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisV8R19.OracleResampling (mean)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow hK_split)
open AspisRR.RealCaseR (Req ValidReq kernelC)
open AspisR1.BinCombinedMerkleCollision (kappa)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap AspisRR.FixD
attribute [local instance] Classical.propDecidable

abbrev Pub := AspisR1.RawCutProverCompiler.Public

/-! ## 1. Event coverage & family coverage with `witnessAdversaryFirst` -/

section Coverage

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable [DecidableEq Q]
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable (V : PublicParser Public Statement Nullifier) (ctx : Ctx) (Rel : Public → W' → Prop)
variable (law : HonestCall.Law (Draw Secrets Q A Seed))

theorem honest_contact_sim_boundFirst (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    law.mass (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryFirst RP E V ctx x0 C extract) := by
  refine le_trans (mass_mono law _
    (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
      (cTbl (simJournal RP E ctx C d)) ∨
      WitnessGameAnyX RP.base V Rel (witnessAdversaryFirst RP E V ctx x0 C extract) d) ?_)
    (mass_or_le law _ _)
  intro d hd
  rcases honest_contact_splitFirst RP.base V Rel extract (simLog RP E ctx C d)
    (cTbl (simJournal RP E ctx C d)) hd with hf | hw
  · exact Or.inl hf
  · exact Or.inr ((winAnyFirst_reduction RP E V ctx Rel d x0 C extract).mp hw)

theorem honest_contact_real_boundFirst (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (eps : ℚ) (hT : ReferenceTransportFor RP E ctx law C eps) :
    law.mass (fun d => RedirectHonestContact RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) + eps +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryFirst RP E V ctx x0 C extract) := by
  have ht := hT (fun z => ∃ k pub s, z.2[k]? = some (.verdict pub true) ∧
    V.parse (RP.base.publicationStatement pub) = some s ∧
    s ∉ deliveredBook RP.base V z.2 ∧ s ∉ seenOwnBook RP.base V (z.2.take k) ∧
    ∃ u ∈ z.1.filterMap V.parse, shares V s u)
  change law.mass (fun d => RedirectHonestContact RP.base V (realLog RP E ctx C d)) ≤
    law.mass (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d)) + eps at ht
  have hs := honest_contact_sim_boundFirst RP E V ctx Rel law x0 C extract
  linarith

theorem contract_real_boundFirst (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (eps : ℚ) (hT : ReferenceTransportFor RP E ctx law C eps)
    (hA : ∀ d, d ∈ law.weights.map Prod.fst → DeliveredAligned RP.base V (realLog RP E ctx C d)) :
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) + eps +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryFirst RP E V ctx x0 C extract) +
      law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) := by
  have hu := le_trans (mass_mono_support law
    (fun d => RedirectContract RP.base V (realLog RP E ctx C d))
    (fun d => RedirectHonestContact RP.base V (realLog RP E ctx C d) ∨
      RedirectOwn RP.base V (realLog RP E ctx C d))
    (fun d hd => contract_honest_or_own RP.base V _ (hA d hd))) (mass_or_le law _ _)
  have ht := honest_contact_real_boundFirst RP E V ctx Rel law x0 C extract eps hT
  linarith

theorem contract_real_bound_familyFirst (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (eps : ℚ) (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps)
    (hAligned : ∀ d, d ∈ law.weights.map Prod.fst →
      DeliveredAligned RP.base V (realLog RP E ctx C d)) :
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) + eps +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryFirst RP E V ctx x0 C extract) +
      law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) :=
  contract_real_boundFirst RP E V ctx Rel law x0 C extract eps
    (reference_transport_of_family RP E ctx law C eps hPrivacy) hAligned

theorem withheld_only_real_bound_familyFirst (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (eps : ℚ) (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps)
    (hAligned : ∀ d, d ∈ law.weights.map Prod.fst →
      DeliveredAligned RP.base V (realLog RP E ctx C d)) :
    law.mass (fun d => RedirectWithheldOnly RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) + eps +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryFirst RP E V ctx x0 C extract) +
      law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) := by
  apply le_trans (mass_mono law _ _ ?_)
    (contract_real_bound_familyFirst RP E V ctx Rel law x0 C extract eps hPrivacy hAligned)
  rintro d ⟨k, pub, s, h, _⟩
  exact ⟨k, pub, s, h⟩

/-- Combined contract bound under family-dependent privacy with `witnessAdversaryFirst`,
transporting `RedirectHonestContact ∨ RedirectOwn` in ONE step (paying `eps` only once). -/
theorem contract_real_bound_own_familyFirst (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (eps : ℚ) (hAl : OwnProveAligned RP.base E)
    (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps)
    (hAligned : ∀ d, d ∈ law.weights.map Prod.fst →
      DeliveredAligned RP.base V (realLog RP E ctx C d)) :
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) + eps +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryFirst RP E V ctx x0 C extract) +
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
  have hhc := honest_contact_sim_boundFirst RP E V ctx Rel law x0 C extract
  have hown := redirect_own_sim_bound_anyX RP E V ctx x0 law C hAl
  linarith

end Coverage

/-! ## 2. FixE generic contract theorem with ONE extraction and arbitrary dominating `X'` -/

theorem rr_contract_generic_final_fixE_for_first
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State))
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
    (hHidden : HiddenReadBoundW RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * m * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryFirst RPL E V ctx x0 C X') +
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
  have hc := contract_real_bound_own_familyFirst RPL E V ctx RelS law x0 C X'
    (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0))
    hOwnAligned hTransport' hRealAligned
  have hdomMass : ∀ c : Coins,
      law.mass (fun d => FreshFailureC RPL V RelS X' (simJournal RPL E ctx C d)) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) := by
    intro c
    exact mass_mono law _ _ (fun d hd => freshFailureC_of_dominates RPL V toIn D hstmt X' hDom _ c hd)
  have hmean := cmean_mono hdomMass
  rw [cmean_const] at hmean
  change law.mass (fun d => FreshExtractionFailureG RPL.base V RelS X' (simLog RPL E ctx C d)
      (cTbl (simJournal RPL E ctx C d))) ≤ _ at hmean
  have e : (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) =
      (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) := by
    funext d; unfold realLog; rw [hSwap.1]
  rw [e] at hc
  linarith

theorem rr_contract_generic_final_fixE_of_withheld_first
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (X' : Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := Publication) (Q := Bytes) (A := State))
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
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) :=
  fun hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls hBudget hReads
    hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld =>
  rr_contract_generic_final_fixE_for_first RP RPL E V ctx D toIn x0 X' hDom law olaw slaw C eps0 epsRead delta0 B3 B4 b S I N P m K
    StmtOK labels extra pad call invOf iv Vsrc hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned
    hCalls hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv
    (hiddenReadBoundW_of_withheldOnly RPL E V ctx toIn StmtOK b.calls P labels extra (extPub toIn D) law C
      hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld)

#check @contract_real_bound_familyFirst
#check @withheld_only_real_bound_familyFirst
#check @contract_real_bound_own_familyFirst
#check @rr_contract_generic_final_fixE_for_first
#check @rr_contract_generic_final_fixE_of_withheld_first
#print axioms contract_real_bound_familyFirst
#print axioms withheld_only_real_bound_familyFirst
#print axioms contract_real_bound_own_familyFirst
#print axioms rr_contract_generic_final_fixE_for_first
#print axioms rr_contract_generic_final_fixE_of_withheld_first

end AspisWX
end
