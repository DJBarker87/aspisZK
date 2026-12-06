import AspisCarrierInvariance
import PublicCampaignCommonCarrier

/-! Carrier locality on the finite seed support. The campaign carrier stores
base-oracle queries of the folded run; patched reads need no base-oracle
coordinate. Complete scheduled receipts are preserved, including patches. -/
noncomputable section
open Classical
namespace ManySpend.PublicCampaign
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
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw
open ManySpend.FiniteTree

open HonestCall HonestCall.Rev2 HonestCall.RevPublic
open ManySpend.PublicProvider ManySpend.FiniteLaw ManySpend.CampaignSplice
open scoped BigOperators
open PTOP.AspisPrivacyCertificate62

local notation "Wire" => ManySpend2.AspisPublication.Publication

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)

theorem law_carrier_invariant_support (smallC bigC : Finset Bytes) (sub : smallC ⊆ bigC) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
    (event : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop)
    (local_ : ∀ seeds ∈ support (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n),
      ∀ H H' : Bytes → State, (∀ q ∈ smallC, H q = H' q) →
      (event (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H) ↔
       event (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H'))) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint smallC n rest wallet).mass event =
    (law pivot g base words layout tower ext terminal queryPoint foldPoint bigC n rest wallet).mass event := by
  rw [law_mass, law_mass]
  simp only [drawOf_oracle, ← expectation_tapeLaw]
  rw [← expectation_average, ← expectation_average]
  apply expectation_congr_support
  intro seeds hs
  have key := average_extend_split bigC smallC sub rest.outside
    (fun H => indicator (event (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H)))
  have hloc : ∀ (out : Outside bigC smallC → State) (inside : ↥smallC → State),
      event (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds
        (extendTable smallC (outsideTable bigC smallC rest.outside out) inside)) ↔
      event (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds
        (extendTable smallC rest.outside inside)) := by
    intro out inside
    exact local_ seeds hs _ _ (by intro q hq; simp only [extendTable, dif_pos hq])
  simp only [hloc, average_const] at key
  convert key.symm using 3

variable
    (RP : ProgProvider Unit AspisRR.Public (Witness F) Request Wire Bytes State Unit
      WalletStore WalletStore (S pivot g base words layout tower ext terminal queryPoint foldPoint) PC50
      (SS pivot g base words layout tower ext terminal queryPoint foldPoint))
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (n : Nat) (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50)
    (U : Fin (n+1) → (Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) → Finset Bytes)
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)

set_option hygiene false in
local notation "D" => commonCarrier pivot g base words layout tower ext terminal queryPoint foldPoint RP env n rest wallet U C

/-- The campaign's own carrier determines its complete receipt at every
included hybrid schedule, for every oracle and every supported seed vector. -/
theorem common_scheduled_congr
    (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (hs : seeds ∈ support (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n))
    (j : Fin (n+1)) (H H' : Bytes → State) (agree : ∀ q ∈ D, H q = H' q) :
    pscheduledExecution RP env (cutoff j.val) () C
      (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H) =
    pscheduledExecution RP env (cutoff j.val) () C
      (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H') := by
  have h := CampaignCarrier.hybrid_receipt_restrict RP env
    (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
    U (fun j => cutoff j.val)
    (fun other => drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest other rest.outside)
    C () seeds hs j rest.outside H
  have h' := CampaignCarrier.hybrid_receipt_restrict RP env
    (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
    U (fun j => cutoff j.val)
    (fun other => drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest other rest.outside)
    C () seeds hs j rest.outside H'
  have tables : (fun q : ↥D => H q.val) = (fun q : ↥D => H' q.val) := by
    funext q
    exact agree q.val q.property
  unfold commonCarrier at tables
  dsimp only at h h'
  rw [tables] at h
  have result := h.symm.trans h'
  simp only [pscheduledExecution, drawOracle] at result ⊢
  convert result using 4 <;> first | rfl | exact Subsingleton.elim _ _

/-- Invariance of arbitrary receipt events under enlargement of the campaign's
own carrier. No extra canonical-read coverage premise is needed. -/
theorem law_common_scheduled (bigC : Finset Bytes) (sub : D ⊆ bigC) (j : Fin (n+1))
    (test : PRun AspisRR.Public Request Wire Bytes State Unit (Bool × WalletStore × WalletStore) → Prop) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () C d)) =
    (law pivot g base words layout tower ext terminal queryPoint foldPoint bigC n rest wallet).mass
      (fun d => test (pscheduledExecution RP env (cutoff j.val) () C d)) := by
  apply law_carrier_invariant_support pivot g base words layout tower ext terminal queryPoint foldPoint D bigC sub n rest wallet
  intro seeds hs H H' agree
  rw [common_scheduled_congr pivot g base words layout tower ext terminal queryPoint foldPoint RP env n rest wallet U C seeds hs j H H' agree]

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.law_carrier_invariant_support
#print axioms ManySpend.PublicCampaign.common_scheduled_congr
#print axioms ManySpend.PublicCampaign.law_common_scheduled
