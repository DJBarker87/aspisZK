import AspisRREnvCore
import AspisRREnvParser
import AspisRREnvGuard

/-! Final soundness-lane bundle (`AspisRREnvFinal`): packages items (1)–(5) into
hypotheses-free facts at the exact types of `ManySpend.RplInst.rr_delivered_rpl_instance`,
parameterized only by `D`, `parse`, `pad`, `b`, `dom` (with its covering condition
`campaignCarrier ⊆ dom`), and `C` in the budgeted campaign class `InClass b`.

Also provides `soundness_premises_bundle_with_dom`, eliminating `dom` via the explicit
non-circular witness `dom := attemptAddressCarrier ∪ campaignCarrier`, which simultaneously
discharges the privacy lane's `cover` premise and all soundness-lane premises (1)–(5). -/

set_option autoImplicit false
noncomputable section

namespace AspisRREnv

open Classical
open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealStatement AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.RealSwap
open AspisRR.BlitzBoundary (mapProg)
open AspisRR.BlitzB2aW2 (ParserByBytes)
open AspisRR.BlitzAll6 (OwnProveAligned)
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
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section FinalBundle
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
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

/-- Complete soundness-lane premise bundle for `ManySpend.RplInst.rr_delivered_rpl_instance`
at `Env := modelEnv ... D parse`, `V := Vsrc := realSourceParser`, `I := 1111 * b.submissions`,
for any campaign `C` in `InClass b` and any finite carrier `dom` covering `campaignCarrier`. -/
theorem soundness_premises_bundle
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (hcov : campaignCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      (modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse)
      rest wallet D parse pad b C ⊆ dom) :
    let RPL := ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
    let Env := modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse
    let lawB := ManySpend.PublicCampaign.lawInd pivot g base words layout tower ext terminal queryPoint foldPoint
      dom b.calls rest wallet
    let olaw := ManySpend.PublicCampaign.oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint
      dom rest
    -- (1) Model environment: `hver` and `OwnProveAligned`
    (∀ p, Env.verify p = verifyI D (ManySpend.RplPrem.toInput parse p)) ∧
    OwnProveAligned RPL.base Env ∧
    -- (2) Verifier read envelope `I := 1111 * b.submissions`
    (∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) verOrigin ≤ 1111 * b.submissions) ∧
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
    -- (4) Lazy-sampling guard `hGp` at `oracleLawInd`
    (∀ d ∈ lawB.weights.map Prod.fst,
      RealizesLazyFor olaw
        (AspisRR.RoundKS2.camp D dsep
          (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () C d)))
          b.submissions [] [])) ∧
    -- (5) Campaign class bounds: `hCalls` and `hBudget`
    CallsBelow b.calls C ∧
    (∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL Env () C { d with oracle := H }))) :=
  ⟨modelEnv_hver pivot g base words layout tower ext terminal queryPoint foldPoint D parse,
   modelEnv_ownProveAligned pivot g base words layout tower ext terminal queryPoint foldPoint
     earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
     family policy familyTyped familyValid allocation initial simInitial cost charges exposed D parse,
   rpl_hVerifierReads pivot g base words layout tower ext terminal queryPoint foldPoint
     earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
     family policy familyTyped familyValid allocation initial simInitial cost charges exposed
     dom rest wallet D parse b C hC,
   realSourceParser_hVsrc,
   realSourceParser_byBytes,
   realSourceParser_singleInput,
   fun K p hacc => realSourceParser_parses_accepted D parse K p hacc,
   rpl_hGp_of_cover pivot g base words layout tower ext terminal queryPoint foldPoint
     earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
     family policy familyTyped familyValid allocation initial simInitial cost charges exposed
     (modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse)
     dom rest wallet D parse pad b C hcov,
   rpl_hCalls b C hC,
   rpl_hBudget pivot g base words layout tower ext terminal queryPoint foldPoint
     earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
     family policy familyTyped familyValid allocation initial simInitial cost charges exposed
     dom rest wallet D parse b C hC⟩

/-- Existential bundle: for any `D`, `parse`, `pad`, `b`, and campaign `C` in `InClass b`,
there exists a finite carrier `dom` simultaneously satisfying the privacy lane's
`cover : attemptAddressCarrier ⊆ dom` and every soundness-lane premise (1)–(5). -/
theorem soundness_premises_bundle_with_dom
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C) :
    ∃ dom : Finset Bytes,
      ManySpend.Rpl.attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ dom ∧
      let RPL := ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      let Env := modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse
      let lawB := ManySpend.PublicCampaign.lawInd pivot g base words layout tower ext terminal queryPoint foldPoint
        dom b.calls rest wallet
      let olaw := ManySpend.PublicCampaign.oracleLawInd pivot g base words layout tower ext terminal queryPoint foldPoint
        dom rest
      (∀ p, Env.verify p = verifyI D (ManySpend.RplPrem.toInput parse p)) ∧
      OwnProveAligned RPL.base Env ∧
      (∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
        readsFrom (entries (simJournal RPL Env () C { d with oracle := H })) verOrigin ≤ 1111 * b.submissions) ∧
      (realSourceParser = realSourceParser) ∧
      ParserByBytes realSourceParser ∧
      AspisRR.BlitzEvent.SingleInputParser realSourceParser ∧
      (∀ (K : Bytes → State) (p : RplWire),
        (progRun K (Env.verify p)).1 = true →
        ∃ s : RealStatementTy,
          realSourceParser.parse p.statement = some s ∧
          realSourceParser.nullifiers s = [s.nullifier] ∧
          realSourceParser.nullifiers s ≠ []) ∧
      (∀ d ∈ lawB.weights.map Prod.fst,
        RealizesLazyFor olaw
          (AspisRR.RoundKS2.camp D dsep
            (advOf pad (mapProg (ManySpend.RplPrem.toInput parse) (coupledOf RPL Env () C d)))
            b.submissions [] [])) ∧
      CallsBelow b.calls C ∧
      (∀ d ∈ lawB.weights.map Prod.fst, ∀ H : Bytes → State,
        Budgeted b (entries (simJournal RPL Env () C { d with oracle := H }))) :=
  ⟨ManySpend.Rpl.attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ∪
      campaignCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        (modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse)
        rest wallet D parse pad b C,
    Finset.subset_union_left,
    soundness_premises_bundle pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      rest wallet D parse pad b _ C hC Finset.subset_union_right⟩

end FinalBundle
end AspisRREnv
end

#check @AspisRREnv.soundness_premises_bundle
#check @AspisRREnv.soundness_premises_bundle_with_dom
#print axioms AspisRREnv.soundness_premises_bundle
#print axioms AspisRREnv.soundness_premises_bundle_with_dom
