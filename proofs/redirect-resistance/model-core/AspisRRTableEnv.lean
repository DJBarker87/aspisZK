import AspisRREnvCore
import AspisRREnvGuard

/-! Soundness-lane environment (`modelEnvT`) and abstract lazy-sampling guard (`hGp`)
for an arbitrary table provider `T` with abstract seed type `TSeed`, sample type
`Sample`, and simulator-sample type `TSim`.

No `MultiRpl`, `MultiProvider`, or `MultiRplLaw` imports: the table law is
specified abstractly via `TableLawSpec TSeed` (which `ManySpend.MultiRpl.lawInd`
/ `oracleLawInd` satisfy via `TableLawSpec.ofUniformAndSimSupport` and
`uniformTableOracleLaw_realizesLazyFor`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace AspisRR.TableEnv

open Classical
open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealStatement AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.RealSwap
open AspisRR.RealAssembleFinal (carrierOf sub_carrierOf realizesLazyFor_sub)
open AspisRR.BlitzBoundary (mapProg)
open AspisRR.BlitzAll6 (OwnProveAligned)
open ManySpend ManySpend.PublicProvider
open AspisRREnv (InClass inClass_callsBelow inClass_budgeted_sim
  simJournal_verOrigin_le_of_budgeted eval_eq_of_eq_on_addrs)

abbrev RplWire := ManySpend2.AspisPublication.Publication

/-! ## 1. Model environment `modelEnvT` and basic soundness-lane environment facts -/

section ModelEnvT

variable {F Sample TSim : Type}

/-- Model environment parameterized by an arbitrary seed type `TSeed`:
- `verify p := verifyI D (toInput parse p)`, so `hver` holds by `rfl`;
- `ownProve _ _ _ _ := .done none`, matching `InClass b` (no `.prove` steps);
- `contextStep _ _ := ()`. -/
def modelEnvT (TSeed : Type) (D : Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser) :
    Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit TSeed where
  verify p := verifyI D (ManySpend.RplPrem.toInput parse p)
  ownProve _ _ _ _ := .done none
  contextStep _ _ := ()

theorem modelEnvT_hver (TSeed : Type) (D : Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser) :
    ∀ p, (modelEnvT (F := F) TSeed D parse).verify p =
      verifyI D (ManySpend.RplPrem.toInput parse p) :=
  fun _ => rfl

theorem modelEnvT_ownProveAligned (TSeed : Type)
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) :
    OwnProveAligned T.base (modelEnvT (F := F) TSeed D parse) :=
  fun _ _ _ _ _ _ h => nomatch h

theorem table_hCalls
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C) :
    CallsBelow b.calls C :=
  inClass_callsBelow b C hC

theorem table_hBudget (TSeed : Type)
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (lawB : HonestCall.Law (Draw Unit Bytes State TSeed))
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C) :
    ∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal T (modelEnvT (F := F) TSeed D parse) () C { d with oracle := H })) :=
  fun d _ H => inClass_budgeted_sim T (modelEnvT (F := F) TSeed D parse) () b C hC d H

theorem table_hVerifierReads (TSeed : Type)
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (lawB : HonestCall.Law (Draw Unit Bytes State TSeed))
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C) :
    ∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal T (modelEnvT (F := F) TSeed D parse) () C { d with oracle := H }))
        verOrigin ≤ 1111 * b.submissions :=
  fun d hd H =>
    simJournal_verOrigin_le_of_budgeted T (modelEnvT (F := F) TSeed D parse)
      D (ManySpend.RplPrem.toInput parse) (modelEnvT_hver (F := F) TSeed D parse)
      () C b d H (table_hBudget TSeed T lawB D parse b C hC d hd H)

end ModelEnvT

/-! ## 2. Abstract lazy-sampling guard (`hGp`) and uniform-table oracle law -/

section LazyGuard

/-- Generic uniform-on-`dom` oracle law with fixed fallback `outside` off `dom`.
Definitionally equal (`rfl`) to `ManySpend.MultiRpl.oracleLawInd P dom rest`
at `outside := rest.outside`. -/
def uniformTableOracleLaw (dom : Finset Bytes) (outside : Bytes → State) :
    HonestCall.Law (Bytes → State) :=
  ManySpend.FiniteLaw.push (ManySpend.FiniteLaw.uniformLaw (↥dom → State))
    (fun table q => if h : q ∈ dom then table ⟨q, h⟩ else outside q)

theorem uniformTableOracleLaw_mass_eq_mean
    (dom : Finset Bytes) (outside : Bytes → State) (ev : (Bytes → State) → Prop) :
    (uniformTableOracleLaw dom outside).mass ev =
      AspisV8R19.OracleResampling.mean (fun table : ↥dom → State =>
        AspisV8R19.CausalFirstHitUnionBound.indicator
          (ev (fun q => if h : q ∈ dom then table ⟨q, h⟩ else outside q))) := by
  unfold HonestCall.Law.mass uniformTableOracleLaw
    ManySpend.FiniteLaw.push ManySpend.FiniteLaw.uniformLaw ManySpend.FiniteLaw.ofWeights
    PTOP.PrivacyGame.uniform AspisV8R19.OracleResampling.mean
    AspisV8R19.CausalFirstHitUnionBound.indicator
  rw [List.map_map, List.map_map, Finset.sum_map_toList, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro table _
  simp only [Function.comp_apply]
  by_cases h : ev (fun q => if h : q ∈ dom then table ⟨q, h⟩ else outside q)
  · simp [h]
  · simp [h]

theorem uniformTableOracleLaw_mass_eq_carrierLaw_mass
    (dom : Finset Bytes) (outside : Bytes → State)
    {O : Type} (p : LProgram Bytes State O) (hsub : addrs p ⊆ dom)
    (ev : LView Bytes State O → Prop) :
    (uniformTableOracleLaw dom outside).mass (fun H => ev (eval H p)) =
      (carrierLaw dom).mass (fun H => ev (eval H p)) := by
  rw [uniformTableOracleLaw_mass_eq_mean, carrier_mass]
  congr 1
  funext table
  have heval : eval (fun q => if h : q ∈ dom then table ⟨q, h⟩ else outside q) p =
      eval (extC dom table) p := by
    apply eval_eq_of_eq_on_addrs
    intro q hq
    have hdom : q ∈ dom := hsub hq
    simp [extC, hdom]
  rw [heval]

theorem uniformTableOracleLaw_realizesLazyFor
    (dom : Finset Bytes) (outside : Bytes → State)
    {O : Type} (p : LProgram Bytes State O) (hsub : addrs p ⊆ dom) :
    RealizesLazyFor (uniformTableOracleLaw dom outside) p := by
  intro ev
  rw [uniformTableOracleLaw_mass_eq_carrierLaw_mass dom outside p hsub ev]
  exact realizesLazyFor_sub dom p hsub ev

/-- Abstract data and properties of a decoupled campaign law family `(lawB dom, olaw dom)`
over `TSeed` needed to discharge the lazy-sampling guard `hGp` without circularity in `dom`:
1. `olaw_realizesLazy`: `olaw dom` realizes lazy sampling for every program whose address set
   lies in `dom`.
2. `simReps` / `support_covered`: there is a finite `dom`-independent list `simReps` of draws
   covering the `(simSamplerCoins, simCodeCoins, ownCoins)` coordinates of every draw in the
   support of `lawB dom`. -/
structure TableLawSpec (TSeed : Type) where
  lawB : Finset Bytes → HonestCall.Law (Draw Unit Bytes State TSeed)
  olaw : Finset Bytes → HonestCall.Law (Bytes → State)
  olaw_realizesLazy :
    ∀ (dom : Finset Bytes) {O : Type} (p : LProgram Bytes State O),
      addrs p ⊆ dom → RealizesLazyFor (olaw dom) p
  simReps : List (Draw Unit Bytes State TSeed)
  support_covered :
    ∀ (dom : Finset Bytes) (d : Draw Unit Bytes State TSeed),
      d ∈ (lawB dom).weights.map Prod.fst →
      ∃ d₀ ∈ simReps,
        d.simSamplerCoins = d₀.simSamplerCoins ∧
        d.simCodeCoins = d₀.simCodeCoins ∧
        d.ownCoins = d₀.ownCoins

/-- Direct constructor for `TableLawSpec TSeed` when `olaw dom = uniformTableOracleLaw dom outside`
(holds by `rfl` for `ManySpend.MultiRpl.oracleLawInd P dom rest`) and every support draw of
`lawB dom` has its simulator-coin tape in a finite `dom`-independent list `simSupport` and fixed
`ownCoins` (holds for `ManySpend.MultiRpl.lawInd` via `mem_bind_support` / `mem_push_support`). -/
def TableLawSpec.ofUniformAndSimSupport {TSeed : Type}
    (outside : Bytes → State)
    (simSupport : List (Nat → TSeed))
    (ownCoins : Nat → TSeed)
    (lawB : Finset Bytes → HonestCall.Law (Draw Unit Bytes State TSeed))
    (olaw : Finset Bytes → HonestCall.Law (Bytes → State))
    (holaw : ∀ dom, olaw dom = uniformTableOracleLaw dom outside)
    (hsupp : ∀ dom d, d ∈ (lawB dom).weights.map Prod.fst →
      ∃ s ∈ simSupport,
        d.simSamplerCoins = s ∧ d.simCodeCoins = s ∧ d.ownCoins = ownCoins) :
    TableLawSpec TSeed where
  lawB := lawB
  olaw := olaw
  olaw_realizesLazy := fun dom _ p hsub =>
    (holaw dom) ▸ uniformTableOracleLaw_realizesLazyFor dom outside p hsub
  simReps := simSupport.map fun s =>
    { family := ()
      oracle := outside
      samplerCoins := s
      codeCoins := s
      simSamplerCoins := s
      simCodeCoins := s
      ownCoins := ownCoins }
  support_covered := fun dom d hd => by
    obtain ⟨s, hs, h1, h2, h3⟩ := hsupp dom d hd
    exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, h1, h2, h3⟩

variable {F Sample TSim : Type}

/-- Finite `dom`-independent address carrier covering the coupled campaign program across
every representative draw in `L.simReps`. -/
def tableCampaignCarrier (TSeed : Type)
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit TSeed)
    (L : TableLawSpec TSeed)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit) :
    Finset Bytes :=
  carrierOf D pad b.submissions
    (L.simReps.map fun d₀ =>
      mapProg (ManySpend.RplPrem.toInput parse) (coupledOf T Env () C d₀))

/-- Analogue of `AspisRREnv.rpl_hGp_of_cover`: for any `dom` covering `tableCampaignCarrier`,
the lazy-sampling guard `hGp` holds at `L.lawB dom` and `L.olaw dom`. -/
theorem table_hGp_of_cover (TSeed : Type)
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit TSeed)
    (L : TableLawSpec TSeed) (dom : Finset Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hcov : tableCampaignCarrier TSeed T Env L D parse pad b C ⊆ dom) :
    ∀ d ∈ (L.lawB dom).weights.map Prod.fst,
      RealizesLazyFor (L.olaw dom)
        (AspisRR.RoundKS2.camp D dsep
          (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf T Env () C d)))
          b.submissions [] []) := by
  intro d hd
  obtain ⟨d₀, hd₀, hs1, hs2, hown⟩ := L.support_covered dom d hd
  apply L.olaw_realizesLazy dom
  have hc : coupledOf T Env () C d = coupledOf T Env () C d₀ :=
    coupledOf_congr T Env () C d d₀ (Subsingleton.elim _ _) hs1 hs2 hown
  rw [hc]
  exact Finset.Subset.trans
    (sub_carrierOf D pad b.submissions _ _ (List.mem_map.mpr ⟨d₀, hd₀, rfl⟩))
    hcov

/-- Existence of a finite carrier `dom ⊇ S0` satisfying `hGp`, for any `Env` and any finite `S0`. -/
theorem table_dom_exists (TSeed : Type)
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit TSeed)
    (L : TableLawSpec TSeed)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (S0 : Finset Bytes) :
    ∃ dom : Finset Bytes,
      S0 ⊆ dom ∧
      ∀ d ∈ (L.lawB dom).weights.map Prod.fst,
        RealizesLazyFor (L.olaw dom)
          (AspisRR.RoundKS2.camp D dsep
            (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf T Env () C d)))
            b.submissions [] []) :=
  ⟨S0 ∪ tableCampaignCarrier TSeed T Env L D parse pad b C,
   Finset.subset_union_left,
   table_hGp_of_cover TSeed T Env L _ D parse pad b C Finset.subset_union_right⟩

/-- Analogue of `AspisRREnv.rpl_dom_exists_for_modelEnv`: joint satisfaction of `S0 ⊆ dom`
and `hGp` at `modelEnvT TSeed D parse`. -/
theorem table_dom_exists_for_modelEnv (TSeed : Type)
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (L : TableLawSpec TSeed)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (S0 : Finset Bytes) :
    ∃ dom : Finset Bytes,
      S0 ⊆ dom ∧
      ∀ d ∈ (L.lawB dom).weights.map Prod.fst,
        RealizesLazyFor (L.olaw dom)
          (AspisRR.RoundKS2.camp D dsep
            (advOf pad (mapProg (ManySpend.RplPrem.toInput parse)
              (coupledOf T (modelEnvT (F := F) TSeed D parse) () C d)))
            b.submissions [] []) :=
  table_dom_exists TSeed T (modelEnvT (F := F) TSeed D parse) L D parse pad b C S0

end LazyGuard

end AspisRR.TableEnv
end

#check @AspisRR.TableEnv.modelEnvT_hver
#check @AspisRR.TableEnv.modelEnvT_ownProveAligned
#check @AspisRR.TableEnv.table_hCalls
#check @AspisRR.TableEnv.table_hBudget
#check @AspisRR.TableEnv.table_hVerifierReads
#check @AspisRR.TableEnv.uniformTableOracleLaw_realizesLazyFor
#check @AspisRR.TableEnv.table_hGp_of_cover
#check @AspisRR.TableEnv.table_dom_exists
#check @AspisRR.TableEnv.table_dom_exists_for_modelEnv
#print axioms AspisRR.TableEnv.modelEnvT_hver
#print axioms AspisRR.TableEnv.modelEnvT_ownProveAligned
#print axioms AspisRR.TableEnv.table_hCalls
#print axioms AspisRR.TableEnv.table_hBudget
#print axioms AspisRR.TableEnv.table_hVerifierReads
#print axioms AspisRR.TableEnv.uniformTableOracleLaw_realizesLazyFor
#print axioms AspisRR.TableEnv.table_hGp_of_cover
#print axioms AspisRR.TableEnv.table_dom_exists_for_modelEnv
