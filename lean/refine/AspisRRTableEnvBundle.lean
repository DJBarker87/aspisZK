import AspisRRTableEnv
import AspisRREnvParser

/-! Final soundness-lane premise bundle (`AspisRRTableEnvBundle`):
packages items (1)–(5) from `AspisRRTableEnv` and `AspisRREnvParser` into
`table_soundness_premises_bundle` and `table_soundness_premises_bundle_with_dom`
for an arbitrary table provider `T` and abstract table law `L : TableLawSpec TSeed`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace AspisRR.TableEnv

open Classical
open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealStatement AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.RealSwap
open AspisRR.BlitzBoundary (mapProg)
open AspisRR.BlitzB2aW2 (ParserByBytes)
open AspisRR.BlitzAll6 (OwnProveAligned)
open ManySpend
open AspisRREnv (InClass RealStatementTy realSourceParser realSourceParser_hVsrc
  realSourceParser_byBytes realSourceParser_singleInput realSourceParser_parses_accepted)

section FinalBundle

variable {F Sample TSim : Type}

/-- Analogue of `AspisRREnv.soundness_premises_bundle` for an arbitrary table provider `T`
and abstract table law `L : TableLawSpec TSeed`, with `Env := modelEnvT TSeed D parse` and
the same source parser `realSourceParser`. -/
theorem table_soundness_premises_bundle (TSeed : Type)
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (L : TableLawSpec TSeed)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (hcov : tableCampaignCarrier TSeed T (modelEnvT (F := F) TSeed D parse) L D parse pad b C ⊆ dom) :
    let Env := modelEnvT (F := F) TSeed D parse
    -- (1) Model environment: `hver` and `OwnProveAligned`
    (∀ p, Env.verify p = verifyI D (ManySpend.RplPrem.toInput parse p)) ∧
    OwnProveAligned T.base Env ∧
    -- (2) Verifier read envelope `I := 1111 * b.submissions`
    (∀ d ∈ (L.lawB dom).weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal T Env () C { d with oracle := H })) verOrigin ≤ 1111 * b.submissions) ∧
    -- (3) Source parser: `hVsrc`, `ParserByBytes`, `SingleInputParser`, and acceptance non-vacuity
    (realSourceParser = realSourceParser) ∧
    ParserByBytes realSourceParser ∧
    AspisRR.BlitzEvent.SingleInputParser realSourceParser ∧
    (∀ (K : Bytes → State) (p : RplWire),
      (progRun K (Env.verify p)).1 = true →
      ∃ s : RealStatementTy,
        realSourceParser.parse p.statement = some s ∧
        realSourceParser.nullifiers s = [s.nullifier] ∧
        realSourceParser.nullifiers s ≠ []) ∧
    -- (4) Lazy-sampling guard `hGp` at `L.olaw dom`
    (∀ d ∈ (L.lawB dom).weights.map Prod.fst,
      RealizesLazyFor (L.olaw dom)
        (AspisRR.RoundKS2.camp D dsep
          (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf T Env () C d)))
          b.submissions [] [])) ∧
    -- (5) Campaign class bounds: `hCalls` and `hBudget`
    CallsBelow b.calls C ∧
    (∀ d ∈ (L.lawB dom).weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal T Env () C { d with oracle := H }))) :=
  ⟨modelEnvT_hver (F := F) TSeed D parse,
   modelEnvT_ownProveAligned TSeed T D parse,
   table_hVerifierReads TSeed T (L.lawB dom) D parse b C hC,
   realSourceParser_hVsrc,
   realSourceParser_byBytes,
   realSourceParser_singleInput,
   fun K p hacc => realSourceParser_parses_accepted D parse K p hacc,
   table_hGp_of_cover TSeed T (modelEnvT (F := F) TSeed D parse) L dom D parse pad b C hcov,
   table_hCalls b C hC,
   table_hBudget TSeed T (L.lawB dom) D parse b C hC⟩

/-- Existential bundle: for any finite carrier `S0` (e.g. the table's union of row attempt
address carriers), produces `dom ⊇ S0` jointly discharging `S0 ⊆ dom` and all soundness-lane
premises (1)–(5). -/
theorem table_soundness_premises_bundle_with_dom (TSeed : Type)
    (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
      Unit WalletStore WalletStore TSeed Sample TSim)
    (L : TableLawSpec TSeed)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (S0 : Finset Bytes) :
    ∃ dom : Finset Bytes,
      S0 ⊆ dom ∧
      let Env := modelEnvT (F := F) TSeed D parse
      (∀ p, Env.verify p = verifyI D (ManySpend.RplPrem.toInput parse p)) ∧
      OwnProveAligned T.base Env ∧
      (∀ d ∈ (L.lawB dom).weights.map Prod.fst, ∀ H : Bytes → State,
        readsFrom (entries (simJournal T Env () C { d with oracle := H })) verOrigin ≤ 1111 * b.submissions) ∧
      (realSourceParser = realSourceParser) ∧
      ParserByBytes realSourceParser ∧
      AspisRR.BlitzEvent.SingleInputParser realSourceParser ∧
      (∀ (K : Bytes → State) (p : RplWire),
        (progRun K (Env.verify p)).1 = true →
        ∃ s : RealStatementTy,
          realSourceParser.parse p.statement = some s ∧
          realSourceParser.nullifiers s = [s.nullifier] ∧
          realSourceParser.nullifiers s ≠ []) ∧
      (∀ d ∈ (L.lawB dom).weights.map Prod.fst,
        RealizesLazyFor (L.olaw dom)
          (AspisRR.RoundKS2.camp D dsep
            (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf T Env () C d)))
            b.submissions [] [])) ∧
      CallsBelow b.calls C ∧
      (∀ d ∈ (L.lawB dom).weights.map Prod.fst, ∀ H : Bytes → State,
        Budgeted b (entries (simJournal T Env () C { d with oracle := H }))) :=
  ⟨S0 ∪ tableCampaignCarrier TSeed T (modelEnvT (F := F) TSeed D parse) L D parse pad b C,
   Finset.subset_union_left,
   table_soundness_premises_bundle TSeed T L D parse pad b _ C hC Finset.subset_union_right⟩

end FinalBundle

end AspisRR.TableEnv
end

#check @AspisRR.TableEnv.table_soundness_premises_bundle
#check @AspisRR.TableEnv.table_soundness_premises_bundle_with_dom
#print axioms AspisRR.TableEnv.table_soundness_premises_bundle
#print axioms AspisRR.TableEnv.table_soundness_premises_bundle_with_dom
