import AspisRREnvCore
import RplSeparateResample
import RplSwapBoundFinal
import AspisRRRealAssembleFinal

/-! Soundness-lane lazy-sampling guard (`hGp`) at the real instance `ManySpend.Rpl.provider`
and decoupled law `ManySpend.PublicCampaign.lawInd` / `oracleLawInd`:

1. `oracleLawInd_mass_eq_carrierLaw_mass`: for any program `p` with `addrs p ⊆ dom`,
   the privacy lane's `oracleLawInd ... dom rest` (uniform on `↥dom → State`, fixed `rest.outside`
   outside `dom`) assigns the exact same event probability to `eval H p` as the soundness lane's
   `carrierLaw dom` (uniform on `↥dom → State`, zero outside `dom`).
2. `oracleLawInd_realizesLazyFor`: hence `addrs p ⊆ dom → RealizesLazyFor (oracleLawInd ... dom rest) p`
   directly via `AspisRR.RealAssembleFinal.realizesLazyFor_sub`.
3. Non-circularity of `dom`: every draw in the support of `lawInd ... dom b.calls rest wallet`
   is `drawOfInd ... dom b.calls rest table real sim` where `sim` ranges over the finite support
   of `tapeLaw (seedLaw ... wallet) b.calls` (independent of `dom`), and `coupledOf` depends only
   on `(family, simSamplerCoins, simCodeCoins, ownCoins)`, none of which depends on `dom`, `table`,
   or `real`. Thus `campaignCarrier ...` is a finite `Finset Bytes` independent of `dom` that covers
   `addrs (camp ... (coupledOf ... d))` for every support draw `d` of `lawInd ... dom b.calls rest wallet`.
4. `rpl_hGp_of_cover`: any `dom ⊇ campaignCarrier ...` discharges `hGp` at the exact type of
   `ManySpend.RplInst.rr_delivered_rpl_instance`.
5. `rpl_dom_exists` / `rpl_dom_exists_for_modelEnv`: for any finite set `S0 : Finset Bytes` (and in
   particular `S0 := ManySpend.Rpl.attemptAddressCarrier ...`), taking `dom := S0 ∪ campaignCarrier ...`
   jointly satisfies `S0 ⊆ dom` (hence `cover`) and `hGp` without circularity. -/

set_option autoImplicit false
noncomputable section

namespace AspisRREnv

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealStatement AspisRR.RealCoupling AspisRR.RealKSBridge
open AspisRR.RealAssembleFinal (carrierOf sub_carrierOf realizesLazyFor_sub)
open AspisRR.BlitzBoundary (mapProg)

/-! ## 1. Evaluation locality and support lemmas for `FiniteLaw.bind` / `push` -/

theorem eval_eq_of_eq_on_addrs {O : Type} (p : LProgram Bytes State O)
    (H₁ H₂ : Bytes → State) (heq : ∀ q ∈ addrs p, H₁ q = H₂ q) :
    eval H₁ p = eval H₂ p := by
  induction p with
  | done o => rfl
  | ask q next ih =>
    have hq : H₁ q = H₂ q := heq q (by
      rw [addrs_ask q next, Finset.mem_insert]
      exact Or.inl rfl)
    have hnext : eval H₁ (next (H₂ q)) = eval H₂ (next (H₂ q)) :=
      ih (H₂ q) (fun r hr => heq r (by
        rw [addrs_ask q next, Finset.mem_insert]
        right
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨H₂ q, hr⟩))
    simp only [eval, hq, hnext]

theorem mem_bind_support {T Z : Type} (L : HonestCall.Law T) (f : T → HonestCall.Law Z)
    {z : Z} (hz : z ∈ (ManySpend.FiniteLaw.bind L f).weights.map Prod.fst) :
    ∃ t ∈ L.weights.map Prod.fst, z ∈ (f t).weights.map Prod.fst := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  change p ∈ ManySpend.FiniteLaw.bindWeights L.weights (fun t => (f t).weights) at hp
  unfold ManySpend.FiniteLaw.bindWeights at hp
  obtain ⟨w, hw, hp'⟩ := List.mem_flatMap.mp hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp'
  exact ⟨w.1, List.mem_map.mpr ⟨w, hw, rfl⟩, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

theorem mem_push_support {T Z : Type} (L : HonestCall.Law T) (f : T → Z)
    {z : Z} (hz : z ∈ (ManySpend.FiniteLaw.push L f).weights.map Prod.fst) :
    ∃ t ∈ L.weights.map Prod.fst, z = f t := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  change p ∈ L.weights.map (fun w => (f w.1, w.2)) at hp
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
  exact ⟨w.1, List.mem_map.mpr ⟨w, hw, rfl⟩, rfl⟩

/-! ## 2. Relating `oracleLawInd` to `carrierLaw` and `RealizesLazyFor` -/

section GuardInstance
open Classical
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign ManySpend.PublicSampler ManySpend.FiniteLaw

private abbrev RplWire := ManySpend2.AspisPublication.Publication

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)

theorem oracleLawInd_mass_eq_mean
    (dom : Finset Bytes)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (ev : (Bytes → State) → Prop) :
    (ManySpend.PublicCampaign.oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint
      dom rest).mass ev =
    AspisV8R19.OracleResampling.mean (fun table : ↥dom → State =>
      AspisV8R19.CausalFirstHitUnionBound.indicator
        (ev (fun q => if h : q ∈ dom then table ⟨q, h⟩ else rest.outside q))) := by
  unfold HonestCall.Law.mass ManySpend.PublicCampaign.oracleLawInd
    ManySpend.FiniteLaw.push ManySpend.FiniteLaw.uniformLaw ManySpend.FiniteLaw.ofWeights
    PTOP.PrivacyGame.uniform AspisV8R19.OracleResampling.mean
    AspisV8R19.CausalFirstHitUnionBound.indicator
  rw [List.map_map, List.map_map, Finset.sum_map_toList, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro table _
  simp only [Function.comp_apply]
  by_cases h : ev (fun q => if h : q ∈ dom then table ⟨q, h⟩ else rest.outside q)
  · simp [h]
  · simp [h]

theorem oracleLawInd_mass_eq_carrierLaw_mass
    (dom : Finset Bytes)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    {O : Type} (p : LProgram Bytes State O) (hsub : addrs p ⊆ dom)
    (ev : LView Bytes State O → Prop) :
    (ManySpend.PublicCampaign.oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint
      dom rest).mass (fun H => ev (eval H p)) =
    (carrierLaw dom).mass (fun H => ev (eval H p)) := by
  rw [oracleLawInd_mass_eq_mean, carrier_mass]
  congr 1
  funext table
  have heval : eval (fun q => if h : q ∈ dom then table ⟨q, h⟩ else rest.outside q) p =
      eval (extC dom table) p := by
    apply eval_eq_of_eq_on_addrs
    intro q hq
    have hdom : q ∈ dom := hsub hq
    simp [extC, hdom]
  rw [heval]

theorem oracleLawInd_realizesLazyFor
    (dom : Finset Bytes)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    {O : Type} (p : LProgram Bytes State O) (hsub : addrs p ⊆ dom) :
    RealizesLazyFor
      (ManySpend.PublicCampaign.oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint
        dom rest)
      p := by
  intro ev
  rw [oracleLawInd_mass_eq_carrierLaw_mass pivot g base words layout tower ext terminal queryPoint foldPoint
    dom rest p hsub ev]
  exact realizesLazyFor_sub dom p hsub ev

/-! ## 3. Non-circularity of `dom`: support of `lawInd` and `dom`-independent `campaignCarrier` -/

theorem mem_lawInd_support
    (dom : Finset Bytes) (n : Nat)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    {d : Draw Unit Bytes State (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint)}
    (hd : d ∈ (ManySpend.PublicCampaign.lawInd pivot g base words layout tower ext terminal queryPoint foldPoint
      dom n rest wallet).weights.map Prod.fst) :
    ∃ (table : ↥dom → State)
      (real sim : Fin n → ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint),
      sim ∈ (tapeLaw
        (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
        n).weights.map Prod.fst ∧
      d = ManySpend.PublicCampaign.drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
        dom n rest table real sim := by
  obtain ⟨table, _, h1⟩ := mem_bind_support _ _ hd
  obtain ⟨real, _, h2⟩ := mem_bind_support _ _ h1
  obtain ⟨sim, hsim, rfl⟩ := mem_push_support _ _ h2
  exact ⟨table, real, sim, hsim, rfl⟩

/-- Canonical `dom`-independent representative draw carrying only `rest` and the simulator
record tape `sim` (empty carrier `∅`, `real := sim`). -/
def simOnlyDraw (n : Nat)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (sim : Fin n → ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    Draw Unit Bytes State (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint) :=
  ManySpend.PublicCampaign.drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
    ∅ n rest (fun x => nomatch x.2) sim sim

/-- `coupledOf` at any `drawOfInd` depends only on `sim` and `rest` — never on `dom`,
`table`, or `real`. -/
theorem coupledOf_drawOfInd_eq
    {Witness Request Publication Ctx Store SimStore Sample SimSample : Type}
    (RP : ProgProvider Unit AspisRR.Public Witness Request Publication Bytes State Ctx Store SimStore
      (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint)
      Sample SimSample)
    (Env : Environment AspisRR.Public Witness Publication Bytes State Ctx
      (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (ctx : Ctx)
    (C : Campaign AspisRR.Public Witness Request Publication Bytes State Ctx)
    (dom : Finset Bytes) (n : Nat)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥dom → State)
    (real sim : Fin n → ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    coupledOf RP Env ctx C
      (ManySpend.PublicCampaign.drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
        dom n rest table real sim) =
    coupledOf RP Env ctx C
      (simOnlyDraw pivot g base words layout tower ext terminal queryPoint foldPoint n rest sim) :=
  coupledOf_congr RP Env ctx C _ _ rfl rfl rfl rfl

/-- Finite address carrier of a campaign's coupled lane-campaign programs across all simulator
coin tapes in `tapeLaw (seedLaw wallet) b.calls`. Completely independent of `dom`. -/
def campaignCarrier
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → ManySpend.Witness F) (policy : ManySpend.Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit
      (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit) :
    Finset Bytes :=
  carrierOf D pad b.submissions
    (((tapeLaw
        (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
        b.calls).weights.map Prod.fst).map fun sim =>
      mapProg (ManySpend.RplPrem.toInput parse)
        (coupledOf
          (ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
            family policy familyTyped familyValid allocation initial simInitial cost charges exposed)
          Env () C
          (simOnlyDraw pivot g base words layout tower ext terminal queryPoint foldPoint b.calls rest sim)))

/-- Discharges `hGp` in `ManySpend.RplInst.rr_delivered_rpl_instance` for any `dom`
covering `campaignCarrier`. -/
theorem rpl_hGp_of_cover
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → ManySpend.Witness F) (policy : ManySpend.Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit
      (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (dom : Finset Bytes)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hcov : campaignCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env rest wallet D parse pad b C ⊆ dom) :
    ∀ d ∈ (ManySpend.PublicCampaign.lawInd pivot g base words layout tower ext terminal queryPoint foldPoint
        dom b.calls rest wallet).weights.map Prod.fst,
      RealizesLazyFor
        (ManySpend.PublicCampaign.oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint
          dom rest)
        (AspisRR.RoundKS2.camp D dsep
          (advOf pad (mapProg (ManySpend.RplPrem.toInput parse)
            (coupledOf
              (ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
                earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
                family policy familyTyped familyValid allocation initial simInitial cost charges exposed)
              Env () C d)))
          b.submissions [] []) := by
  intro d hd
  obtain ⟨table, real, sim, hsim, rfl⟩ :=
    mem_lawInd_support pivot g base words layout tower ext terminal queryPoint foldPoint
      dom b.calls rest wallet hd
  apply oracleLawInd_realizesLazyFor pivot g base words layout tower ext terminal queryPoint foldPoint
    dom rest
  rw [coupledOf_drawOfInd_eq]
  exact Finset.Subset.trans
    (sub_carrierOf D pad b.submissions _ _ (List.mem_map.mpr ⟨sim, hsim, rfl⟩))
    hcov

/-- Non-circularity / existence: for any given finite set `S0 : Finset Bytes`, there exists
a finite carrier `dom` containing `S0` and satisfying `hGp` at `lawInd ... dom b.calls rest wallet`. -/
theorem rpl_dom_exists
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → ManySpend.Witness F) (policy : ManySpend.Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit
      (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (S0 : Finset Bytes) :
    ∃ dom : Finset Bytes,
      S0 ⊆ dom ∧
      ∀ d ∈ (ManySpend.PublicCampaign.lawInd pivot g base words layout tower ext terminal queryPoint foldPoint
          dom b.calls rest wallet).weights.map Prod.fst,
        RealizesLazyFor
          (ManySpend.PublicCampaign.oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint
            dom rest)
          (AspisRR.RoundKS2.camp D dsep
            (advOf pad (mapProg (ManySpend.RplPrem.toInput parse)
              (coupledOf
                (ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
                  earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
                  family policy familyTyped familyValid allocation initial simInitial cost charges exposed)
                Env () C d)))
            b.submissions [] []) :=
  ⟨S0 ∪ campaignCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env rest wallet D parse pad b C,
    Finset.subset_union_left,
    rpl_hGp_of_cover pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env _ rest wallet D parse pad b C Finset.subset_union_right⟩

/-- Joint satisfaction of `cover : attemptAddressCarrier ⊆ dom` and `hGp` for `modelEnv`. -/
theorem rpl_dom_exists_for_modelEnv
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → ManySpend.Witness F) (policy : ManySpend.Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit) :
    ∃ dom : Finset Bytes,
      ManySpend.Rpl.attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ dom ∧
      ∀ d ∈ (ManySpend.PublicCampaign.lawInd pivot g base words layout tower ext terminal queryPoint foldPoint
          dom b.calls rest wallet).weights.map Prod.fst,
        RealizesLazyFor
          (ManySpend.PublicCampaign.oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint
            dom rest)
          (AspisRR.RoundKS2.camp D dsep
            (advOf pad (mapProg (ManySpend.RplPrem.toInput parse)
              (coupledOf
                (ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
                  earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
                  family policy familyTyped familyValid allocation initial simInitial cost charges exposed)
                (modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse)
                () C d)))
            b.submissions [] []) :=
  rpl_dom_exists pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed
    (modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse)
    rest wallet D parse pad b C
    (ManySpend.Rpl.attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint)

end GuardInstance
end AspisRREnv
end

#check @AspisRREnv.oracleLawInd_mass_eq_carrierLaw_mass
#check @AspisRREnv.oracleLawInd_realizesLazyFor
#check @AspisRREnv.campaignCarrier
#check @AspisRREnv.rpl_hGp_of_cover
#check @AspisRREnv.rpl_dom_exists
#check @AspisRREnv.rpl_dom_exists_for_modelEnv
#print axioms AspisRREnv.oracleLawInd_realizesLazyFor
#print axioms AspisRREnv.rpl_hGp_of_cover
#print axioms AspisRREnv.rpl_dom_exists_for_modelEnv
