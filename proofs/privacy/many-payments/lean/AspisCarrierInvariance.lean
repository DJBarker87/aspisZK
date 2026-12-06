import CarrierRunCongr
import PublicCampaignOracleSplit
import ProgrammedCoalesceTransport

/-! Item C: carrier invariance of the per-campaign law. For carriers A ⊆ B, the
mass of any event that depends on the oracle only at points of A is the same
under the law built on A and under the law built on B. For execution events
this holds as soon as A contains every point the canonical execution reads, on
every answer path (every oracle). One carrier B serves a finite set of
families (or of any other parameters): take B the union of their carriers. -/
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

theorem law_carrier_invariant (smallC bigC : Finset Bytes) (sub : smallC ⊆ bigC) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
    (event : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop)
    (local_ : ∀ (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) (H H' : Bytes → State), (∀ q ∈ smallC, H q = H' q) →
      (event (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H) ↔ event (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H'))) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint smallC n rest wallet).mass event = (law pivot g base words layout tower ext terminal queryPoint foldPoint bigC n rest wallet).mass event := by
  rw [law_mass, law_mass]
  simp only [drawOf_oracle]
  have key := average_extend_split bigC smallC sub rest.outside (fun H => tapeExpect (expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)) n
      (fun seeds => indicator (event (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H))))
  beta_reduce at key
  have hloc : ∀ (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) (out : Outside bigC smallC → State) (inside : ↥smallC → State),
      event (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds (extendTable smallC (outsideTable bigC smallC rest.outside out) inside)) ↔
        event (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds (extendTable smallC rest.outside inside)) := by
    intro seeds out inside
    exact local_ seeds _ _ (by
      intro q hq
      simp only [extendTable, dif_pos hq])
  simp only [hloc, average_const] at key
  convert key.symm using 3

/-- One carrier for a finite set of parameters (families): every member's
event mass is the same under its own carrier and under the union carrier. -/
theorem law_union_carrier {ι : Type} [DecidableEq Bytes] (I : Finset ι) (U : ι → Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
    (event : ι → Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Prop)
    (local_ : ∀ i ∈ I, ∀ (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) (H H' : Bytes → State), (∀ q ∈ U i, H q = H' q) →
      (event i (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H) ↔ event i (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H'))) :
    ∀ i ∈ I, (law pivot g base words layout tower ext terminal queryPoint foldPoint (U i) n rest wallet).mass (event i) =
      (law pivot g base words layout tower ext terminal queryPoint foldPoint (I.biUnion U) n rest wallet).mass (event i) := by
  intro i hi
  exact law_carrier_invariant pivot g base words layout tower ext terminal queryPoint foldPoint (U i) (I.biUnion U) (Finset.subset_biUnion_of_mem U hi) n rest wallet
    (event i) (local_ i hi)

/-- Execution events: it suffices that the small carrier contains every point
read by the canonical execution, for every seed vector and every oracle. -/
theorem law_execution_carrier
    (RP : ProgProvider Unit AspisRR.Public (Witness F) Request ManySpend2.AspisPublication.Publication Bytes State Unit
      WalletStore WalletStore (S pivot g base words layout tower ext terminal queryPoint foldPoint) PC50 (SS pivot g base words layout tower ext terminal queryPoint foldPoint))
    (env : Environment AspisRR.Public (Witness F) ManySpend2.AspisPublication.Publication Bytes State Unit (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend2.AspisPublication.Publication Bytes State Unit)
    (mode : Nat → World) (smallC bigC : Finset Bytes) (sub : smallC ⊆ bigC) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
    (cover : ∀ (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) (H : Bytes → State) o q a,
      Entry.read o q a ∈ entries (canonicalExecution RP env mode () C (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H)).journal →
        q ∈ smallC)
    (Φ : PRun AspisRR.Public Request ManySpend2.AspisPublication.Publication Bytes State Unit (Bool × WalletStore × WalletStore) → Prop) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint smallC n rest wallet).mass (fun d => Φ (canonicalExecution RP env mode () C d)) =
      (law pivot g base words layout tower ext terminal queryPoint foldPoint bigC n rest wallet).mass (fun d => Φ (canonicalExecution RP env mode () C d)) := by
  apply law_carrier_invariant pivot g base words layout tower ext terminal queryPoint foldPoint smallC bigC sub n rest wallet
  intro seeds H H' agree
  rw [ManySpend.Carrier.canonical_carrier_congr RP env (· ∈ smallC) mode () C
    (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H) (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H') rfl rfl rfl rfl rfl rfl agree
    (cover seeds H)]

/-- The final theorem's own events (every test on pobservation of pexecution). -/
theorem law_observation_carrier
    (RP : ProgProvider Unit AspisRR.Public (Witness F) Request ManySpend2.AspisPublication.Publication Bytes State Unit
      WalletStore WalletStore (S pivot g base words layout tower ext terminal queryPoint foldPoint) PC50 (SS pivot g base words layout tower ext terminal queryPoint foldPoint))
    (env : Environment AspisRR.Public (Witness F) ManySpend2.AspisPublication.Publication Bytes State Unit (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request ManySpend2.AspisPublication.Publication Bytes State Unit)
    (world : World) (smallC bigC : Finset Bytes) (sub : smallC ⊆ bigC) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
    (cover : ∀ (seeds : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) (H : Bytes → State) o q a,
      Entry.read o q a ∈ entries (canonicalExecution RP env (fun _ => world) () C (drawOracle pivot g base words layout tower ext terminal queryPoint foldPoint n rest seeds H)).journal →
        q ∈ smallC)
    (test : Bool × List (Seen AspisRR.Public Request ManySpend2.AspisPublication.Publication Bytes State Unit) → Prop) :
    (law pivot g base words layout tower ext terminal queryPoint foldPoint smallC n rest wallet).mass (fun d => test (pobservation (pexecution RP env world () C d))) =
      (law pivot g base words layout tower ext terminal queryPoint foldPoint bigC n rest wallet).mass (fun d => test (pobservation (pexecution RP env world () C d))) := by
  have h := law_execution_carrier pivot g base words layout tower ext terminal queryPoint foldPoint RP env C (fun _ => world) smallC bigC sub n rest wallet cover
    (fun z => test (pobservation z))
  simpa only [canonical_observation, pexecution] using h

end Simulator
end ManySpend.PublicCampaign
end
#print axioms ManySpend.PublicCampaign.law_carrier_invariant
#print axioms ManySpend.PublicCampaign.law_union_carrier
#print axioms ManySpend.PublicCampaign.law_execution_carrier
#print axioms ManySpend.PublicCampaign.law_observation_carrier
