import AspisRREnvFinal
import AspisRRSeam3ProviderA

/-! Unified finite carrier (`AspisRRSeamCarrier`) combining:
- `ManySpend.Rpl.attemptAddressCarrier` (privacy-lane attempt carrier)
- `AspisRREnv.campaignCarrier` (soundness-lane lazy-sampling carrier)
- `AspisRR.Seam3.Provider.allNodeAddrs` (all `2^512` internal Merkle node addresses).

For every `dom : Finset Bytes` covering `fullCarrier ... C ⊆ dom`, discharges:
(1) `attemptAddressCarrier ⊆ dom`;
(2) every premise of `AspisRREnv.soundness_premises_bundle`;
(3) `hD_nodes` (`∀ l r, node l r ∈ dom`);
(4) `hD_leaves` under the named `Prop` `LeafAddrsInAttemptCarrier` (missing privacy-lane lemma
    stating that salted-leaf addresses of a published call's openings lie in `attemptAddressCarrier`);
(5) `Nr + calls * P < dom.card` for `Nr + calls * P < 2 ^ 512`, by injectivity of `node`
    (`card_allNodeAddrs`) without `decide` or unfolding. -/

set_option autoImplicit false
noncomputable section

namespace AspisRR.SeamCarrier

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
open PVSim PVSim.Causal PVSim.Prelude
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.PublicCampaign
open ManySpend.Rpl ManySpend.Rpl.B2c
open AspisRREnv

private abbrev RplWire := ManySpend2.AspisPublication.Publication

section Carrier

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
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

/-- Unified finite carrier combining `attemptAddressCarrier`, `campaignCarrier`, and
`allNodeAddrs`. -/
def fullCarrier
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit) :
    Finset Bytes :=
  ManySpend.Rpl.attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ∪
  AspisRREnv.campaignCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed
    (modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse)
    rest wallet D parse pad b C ∪
  AspisRR.Seam3.Provider.allNodeAddrs

/-- (1) `attemptAddressCarrier ⊆ dom` for every `dom` covering `fullCarrier`. -/
theorem attemptAddressCarrier_subset_of_fullCarrier
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hdom : fullCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      rest wallet D parse pad b C ⊆ dom) :
    ManySpend.Rpl.attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ dom :=
  Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) hdom

/-- (2) Every premise of `AspisRREnv.soundness_premises_bundle` for every `dom` covering
`fullCarrier` and every `C ∈ InClass b`. -/
theorem soundness_premises_bundle_of_fullCarrier
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C)
    (hdom : fullCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      rest wallet D parse pad b C ⊆ dom) :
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
  soundness_premises_bundle pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed
    rest wallet D parse pad b dom C hC
    (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hdom)

/-- (3) `hD_nodes` (as in `rpl_hHitCover2_guarded`) for every `dom` covering `fullCarrier`. -/
theorem hD_nodes_of_fullCarrier
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hdom : fullCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      rest wallet D parse pad b C ⊆ dom) :
    ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ dom := by
  unfold fullCarrier at hdom
  have hsub : AspisRR.Seam3.Provider.allNodeAddrs ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_right hdom
  intro l r
  apply hsub
  simp only [AspisRR.Seam3.Provider.allNodeAddrs, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨(l, r), rfl⟩

/-- (4) Named `Prop` for the missing privacy-lane lemma: every salted-leaf address of a
published call's openings belongs to `ManySpend.Rpl.attemptAddressCarrier`. -/
def LeafAddrsInAttemptCarrier : Prop :=
  ∀ v pc dig tape j pub replay,
    callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)) →
    ∀ q ∈ pub.openings, ∀ t : Fin 3,
      AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
        (opening q t).leaf.payload (opening q t).leaf.salt ∈
        ManySpend.Rpl.attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint

/-- (4) `hD_leaves` (as in `rpl_hHitCover2_guarded`) for every `dom` covering `fullCarrier`,
assuming `LeafAddrsInAttemptCarrier`. -/
theorem hD_leaves_of_fullCarrier
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hdom : fullCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      rest wallet D parse pad b C ⊆ dom)
    (hLeaves : LeafAddrsInAttemptCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4) :
    ∀ v pc dig tape j pub replay,
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)) →
      ∀ q ∈ pub.openings, ∀ t : Fin 3,
        AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
          (opening q t).leaf.payload (opening q t).leaf.salt ∈ dom :=
  fun v pc dig tape j pub replay hcd q hq t =>
    attemptAddressCarrier_subset_of_fullCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      rest wallet D parse pad b dom C hdom
      (hLeaves v pc dig tape j pub replay hcd q hq t)

/-- (5) Cardinality condition `Nr + calls * P < dom.card` for `Nr + calls * P < 2 ^ 512`,
from `allNodeAddrs.card = 2 ^ 512` (via injectivity of `node`, without `decide` or unfolding). -/
theorem card_lt_dom_of_fullCarrier
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (hCardState : Fintype.card State = 2 ^ 256)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) (pad : Input)
    (b : HonestCall.Budget) (dom : Finset Bytes)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hdom : fullCarrier pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      rest wallet D parse pad b C ⊆ dom)
    (Nr calls P : Nat) (hlt : Nr + calls * P < 2 ^ 512) :
    Nr + calls * P < dom.card := by
  have hsub : AspisRR.Seam3.Provider.allNodeAddrs ⊆ dom :=
    Finset.Subset.trans Finset.subset_union_right hdom
  have hcard : AspisRR.Seam3.Provider.allNodeAddrs.card = 2 ^ 512 := by
    rw [AspisRR.Seam3.Provider.card_allNodeAddrs hBytesInj, hCardState, ← Nat.pow_add]
  exact lt_of_lt_of_le (hcard ▸ hlt) (Finset.card_le_card hsub)

end Carrier
end AspisRR.SeamCarrier

#check @AspisRR.SeamCarrier.fullCarrier
#check @AspisRR.SeamCarrier.attemptAddressCarrier_subset_of_fullCarrier
#check @AspisRR.SeamCarrier.soundness_premises_bundle_of_fullCarrier
#check @AspisRR.SeamCarrier.hD_nodes_of_fullCarrier
#check @AspisRR.SeamCarrier.LeafAddrsInAttemptCarrier
#check @AspisRR.SeamCarrier.hD_leaves_of_fullCarrier
#check @AspisRR.SeamCarrier.card_lt_dom_of_fullCarrier
#print axioms AspisRR.SeamCarrier.attemptAddressCarrier_subset_of_fullCarrier
#print axioms AspisRR.SeamCarrier.soundness_premises_bundle_of_fullCarrier
#print axioms AspisRR.SeamCarrier.hD_nodes_of_fullCarrier
#print axioms AspisRR.SeamCarrier.hD_leaves_of_fullCarrier
#print axioms AspisRR.SeamCarrier.card_lt_dom_of_fullCarrier
