import RplHiddenWStoreScrub
import RplLawInd

/-! Final withheld-call hidden-read bound for `ManySpend.Rpl.provider` (JOB gm-hidden2):
Defines the explicit closed-form bound `B3w b S_reads I_reads` and proves
`hiddenReadWithheld_bound : HiddenReadWithheldTarget ... hN cover B3w`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplHiddenW
open Classical
open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.FiniteLaw ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.LocalReservation ManySpend.SimFresh ManySpend.RplProduct

section FinalBound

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
    (family : Nat → Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : Wire → List Bytes)
    (dom : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)

set_option hygiene false in
local notation "RPL_inst" =>
  ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant
    (fun x _ => ready x) family policy familyTyped familyValid allocation initial simInitial cost charges exposed

theorem keyClash_lawInd_expectation_le
    (hN : NonceAtom wallet)
    (b_calls : Nat) (hb : b_calls ≤ n) (kn : Fin n) (hkn : kn.val < b_calls) :
    expectation (ManySpend.PublicCampaign.lawInd pivot g base words layout tower ext terminal queryPoint foldPoint dom n rest wallet)
      (fun d => indicator (∃ m : Fin n, m.val < b_calls ∧ m ≠ kn ∧
        ∃ w, SelectedKeys (d.simSamplerCoins kn.val).simCoins w ∧ SelectedKeys (d.simSamplerCoins m.val).simCoins w)) ≤
      (((b_calls - 1 : Nat) : ℚ) * 64) / (2 : ℚ)^190 := by
  rw [lawInd_expectation]
  apply expectation_le_const; intro table
  apply expectation_le_const; intro real
  have hkc := keyClashWith_bound pivot g base words layout tower ext terminal queryPoint foldPoint wallet hN hb kn hkn
  refine le_trans (expectation_mono _ _ _ (fun sim => ?_)) hkc
  apply Core.ind_mono
  rintro ⟨m, hm_lt, hm_ne, w, hwk, hwm⟩
  refine ⟨m, hm_lt, hm_ne, w, ?_, ?_⟩
  · have hlt : kn.val < n := lt_of_lt_of_le hkn hb
    simpa only [drawOfInd, seedAt, dif_pos hlt] using hwk
  · simpa only [drawOfInd, seedAt, dif_pos m.isLt] using hwm

theorem law_mass_mono_w {X : Type} (L : HonestCall.Law X) (P Q : X → Prop)
    (h : ∀ x, P x → Q x) : L.mass P ≤ L.mass Q := by
  rw [mass_expectation, mass_expectation]
  exact expectation_mono L _ _ (fun x => Core.ind_mono (h x))

end FinalBound
end ManySpend.RplHiddenW
end
