import RplPremTypes
import RplPremCampaignReads
import RplPremFresh

/-! Native-publication form for the proposed verifier-map route (b).
This does not assert the soundness lane has generalized its Input-only theorem. -/
noncomputable section
open Classical HonestCall
namespace ManySpend.RplPrem
private theorem law_mass_nonneg {T : Type} (law : Law T) (event : T → Prop) : 0 ≤ law.mass event := by
  unfold Law.mass
  apply List.sum_nonneg
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  split
  · exact law.nonnegative a ha
  · exact le_rfl
end ManySpend.RplPrem
end

noncomputable section
open Classical
namespace ManySpend.RplPrem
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

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate62

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


open ManySpend.Rpl


open CampaignReads

theorem hstmt_mapped (exposed : Wire → List Bytes) (parse : ManySpend2.AspisPublication.FullProofParser) :
    (RP exposed).base.publicationStatement =
      AspisR1.OraclePortStoredExperimentC4.Input.statement ∘ toInput parse := rfl

/-- The first 115 entries of every published auxiliary patch are precisely
this transcript log; multiplicity and order are retained. -/
theorem patched_transcript_prefix (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (tc : Reader40) (tr : TreeReader) (variant : Fin 256) (dig nonce : State) :
    (transcriptLogX x (replacePublication tr pub) tc ++
      headReadsX x variant dig nonce tr ++ topPatches tr).take 115 =
        transcriptReads10 x ⟨pub, transcriptAnswersX tc⟩ := by
  rw [List.append_assoc, ← transcriptLogX_length x (replacePublication tr pub) tc,
    List.take_left]
  rfl

def simJournal (exposed : Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (d : Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :=
  (pexecution (RP exposed) env .simulated () C d).journal

/-- Exact whole-campaign hReads conjunction, native publication, S=1252*n.
The independent verifier envelope remains named; arbitrary env.verify has no
provider-derived read cap. Support/all replacement-oracle quantifiers retained. -/
theorem hReads (exposed : Wire → List Bytes)
    (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (law : Law (Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)))
    (n I : Nat) (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (hCalls : CallsBelow n C)
    (hVerifierReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (pexecution (RP exposed) env .simulated () C {d with oracle := H}).journal) verOrigin ≤ I) :
    ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (pexecution (RP exposed) env .simulated () C {d with oracle := H}).journal) simSide ≤ 1252*n ∧
      readsFrom (entries (pexecution (RP exposed) env .simulated () C {d with oracle := H}).journal) verOrigin ≤ I := by
  intro d hd H
  exact ⟨hReads_campaign_sim pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed env n C hCalls
      {d with oracle := H}, hVerifierReads d hd H⟩
/-- The exact additive premise itself forces a nonnegative additive charge.
This adds no new hypothesis beyond that premise and an arbitrary request. -/
theorem hFreshNonneg (exposed : Wire → List Bytes)
    (slaw : Nat → Law ((S pivot g base words layout tower ext terminal queryPoint foldPoint) ×
      (S pivot g base words layout tower ext terminal queryPoint foldPoint)))
    (deltaFresh : ℚ) (r : Request)
    (hPF : Hidden.PatchFresh (RP exposed) slaw eps deltaFresh) : 0 ≤ deltaFresh := by
  have h := hPF 0 () r r.publicInput simInitial (fun _ => fun _ => 0)
    OracleState.empty false 0 (fun _ => []) (fun _ => Nat.le_refl 0)
  have hn := law_mass_nonneg (slaw 0)
    (Hidden.hidHit (RP exposed) 0 () r r.publicInput simInitial (fun _ => fun _ => 0)
      OracleState.empty false (fun _ => []))
  have hbound : (slaw 0).mass (Hidden.hidHit (RP exposed) 0 () r r.publicInput simInitial
      (fun _ => fun _ => 0) OracleState.empty false (fun _ => [])) ≤ deltaFresh := by simpa using h
  exact hn.trans hbound

end Simulator
end ManySpend.RplPrem
end
#print axioms ManySpend.RplPrem.hstmt_mapped
#print axioms ManySpend.RplPrem.patched_transcript_prefix
#print axioms ManySpend.RplPrem.hReads

#print axioms ManySpend.RplPrem.hFreshNonneg
