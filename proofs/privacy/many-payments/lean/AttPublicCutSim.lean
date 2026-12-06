/- Attempt-count port of PublicCutSim.lean at b9abdd62844.
Source SHA-256: deede6278e895e0ac94c7877c2860d9a299304b46197e4ef01f2bcc609a249c1.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicCutSim
import AttAspisAvailabilityHav
import AttPublicCampaignCandidateIndependence
import AttPublicCandidateKernel
import AspisAvailabilityHav
import PublicCutDraws
import PublicCandidateKernel
import ProgrammedSuffixCoins
import AspisPrefixCandidatesRA

/-! Simulated side of the cut bound, pointwise at a reached-and-allowed table
of the actual campaign law, and the store-relation failure as KeyClash. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.AttPublicCut
open ManySpend.PublicCut hiding same_bad selected_kernel_joint sim_point
open ManySpend.AttPublicCut
open V1Close  ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.PublicSampler hiding adapterLaw adapterLaw_mass adapterResult adapterResult_reservations adapterResult_visible adapter_common_extension adapter_relation adapter_reply_patch_law adapter_visible_same_at callDraw_wire_observed callStore_extension expectation_publicSeedLaw observedWireReply publicSeedLaw publicTapeLaw simulateP wireReply
open ManySpend.AttSampler
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (reference : Start F) (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → ManySpend.Witness F) (policy : ManySpend.Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns P.base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot P.g P.base (protocolLayout P) P.words P.tower
      P.terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added aw ae)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : ManySpend.AttSampler.Wire → List Bytes) (fallback : Start F)
set_option hygiene false in
local notation "RP" => AttProvider.provider pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
  (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x)
  family policy familyTyped familyValid allocation initial simInitial cost charges exposed
set_option hygiene false in
local notation "Seed" => PublicProvider.S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint
variable (env : Environment AspisRR.Public (ManySpend.Witness F) ManySpend.AttSampler.Wire Bytes State Unit Seed)
    (n : Nat) (rest : PublicCampaign.Rest pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
      P.terminal P.queryPoint P.foldPoint) (other : Fin n → Seed) (kF : Fin n)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
set_option hygiene false in
local notation "d0" => PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint n rest other rest.outside
set_option hygiene false in
local notation "p" => prefixProgram RP env kF.val d0 C ()
set_option hygiene false in
local notation "start" => startRA RP env kF.val d0 C () family fallback
set_option hygiene false in
local notation "a" => fun i : Candidate p => candidateData P aw ae (start i).witness (start i).publicInput (start i).wallet
variable (outside : Bytes → State) (Q1 Q2 : Nat)
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => AttFullPublication.reply P a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test

/-- Simulated hybrid at a reached-and-allowed table: the observation bit is the
joint continuation of the actual adapter draw at the selected simulator coins
and public tape, evaluated with the reference draw's (identical) continuation. -/
theorem sim_point (h : AU a → State) (s : Seed)
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (hres : (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o)
    (allowed : Allowed policy r)
    (offS : ¬ HonestCall.RevPublic.KeyClash
      (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff kF.val))
      (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial)
      kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h))).journal))
    (goodS : ¬ ProgrammingBad kF.val
      (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h))).journal)) :
    test (pobservation (pscheduledExecution RP env (cutoff kF.val) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)))) =
      CutObserver.jointAfter RP env (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other (extendTable (addressUnion a) outside h)) test (evalProgram (extendTable (addressUnion a) outside h) p)
        (fun q => q = r.publicInput.pubBytes) (extendTable (addressUnion a) outside h)
        (adapterResult pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) serialize r.publicInput ss s.simCoins s.publicTape ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)).1 := by
  have samePrefix : prefixProgram RP env kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () = p :=
    AttPublicCampaign.prefixProgram_independent pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest other kF s C (extendTable (addressUnion a) outside h)
  have evalD : (seek RP env (fun _ => .real) kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
      (extendTable (addressUnion a) outside h) OracleState.empty = evalProgram (extendTable (addressUnion a) outside h) p := by
    have e1 : evalProgram (extendTable (addressUnion a) outside h) (prefixProgram RP env kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C ()) =
        (seek RP env (fun _ => .real) kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
          (extendTable (addressUnion a) outside h) OracleState.empty := by
      unfold prefixProgram
      convert fold_run (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial
        0 0 0) OracleState.empty using 4 <;> first | rfl | exact Subsingleton.elim _ _
    rw [← e1]
    exact congrArg (evalProgram (extendTable (addressUnion a) outside h)) samePrefix
  have reached : ((seek RP env (fun _ => .real) kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
      (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle OracleState.empty).result = .selected () r deliver next st ss kF.val j o := by
    rw [show (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle = (extendTable (addressUnion a) outside h) from rfl, evalD]; exact hres
  have core := AttProvider.endpoint_sim_joint_after_ready pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize (fun _ => sourceVariant P aw ae reference) ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed env (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C (cutoff kF.val) kF.val
    (by simp [cutoff]) (fun i hi => by simp [cutoff]; omega) (fun i hi => by simp [cutoff]; omega)
    r deliver next st ss j o reached offS goodS (decide_eq_true allowed) test
  dsimp only at core
  rw [PublicCampaign.cut_selected_sim pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other kF s (extendTable (addressUnion a) outside h), show (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle = (extendTable (addressUnion a) outside h) from rfl, evalD,
    HonestCall.RevPublic.canonical_observation] at core
  rw [← core]
  unfold CutObserver.jointAfter
  rw [CutObserver.after_draw_congr RP env (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other (extendTable (addressUnion a) outside h)) kF.val
    (PublicCampaign.cut_sim_later pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other kF s (extendTable (addressUnion a) outside h))
    (PublicCampaign.cut_code_later pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other kF s (extendTable (addressUnion a) outside h))
    (PublicCampaign.cut_own pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other kF s (extendTable (addressUnion a) outside h)) rfl _ test _ _ () r deliver next st ss j o hres]

/-- A failure of the selected-coordinate store relation at the selected
simulator coins is the simulated hybrid's KeyClash, for every tape. -/
theorem same_bad (h : AU a → State) (s : Seed)
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (hres : (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o)
    (allowed : Allowed policy r)
    (notSame : ¬ ManySpend.LocalReservation.SameAt (SelectedKeys s.simCoins) st.nonces ss.nonces) :
    HonestCall.RevPublic.KeyClash
      (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff kF.val))
      (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial)
      kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h))).journal) := by
  have samePrefix : prefixProgram RP env kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () = p :=
    AttPublicCampaign.prefixProgram_independent pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint RP env n rest other kF s C (extendTable (addressUnion a) outside h)
  have evalD : (seek RP env (fun _ => .real) kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
      (extendTable (addressUnion a) outside h) OracleState.empty = evalProgram (extendTable (addressUnion a) outside h) p := by
    have e1 : evalProgram (extendTable (addressUnion a) outside h) (prefixProgram RP env kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C ()) =
        (seek RP env (fun _ => .real) kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
          (extendTable (addressUnion a) outside h) OracleState.empty := by
      unfold prefixProgram
      convert fold_run (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial
        0 0 0) OracleState.empty using 4 <;> first | rfl | exact Subsingleton.elim _ _
    rw [← e1]
    exact congrArg (evalProgram (extendTable (addressUnion a) outside h)) samePrefix
  have reached : ((seek RP env (fun _ => .real) kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
      (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle OracleState.empty).result = .selected () r deliver next st ss kF.val j o := by
    rw [show (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle = (extendTable (addressUnion a) outside h) from rfl, evalD]; exact hres
  by_contra off
  have same := AttProvider.endpoint_prefix_same_at pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) family policy familyTyped familyValid allocation initial simInitial cost charges exposed env (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C kF.val r deliver next st ss j o reached
    (cutoff kF.val) (fun i hi => by simp [cutoff]; omega) off
  simp only [AttPublicKeys.coins, show cutoff kF.val kF.val = .simulated by simp [cutoff],
    PublicCampaign.cut_selected_sim pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other kF s (extendTable (addressUnion a) outside h)] at same
  exact notSame same

end ManySpend.AttPublicCut
end
#print axioms ManySpend.AttPublicCut.sim_point
#print axioms ManySpend.AttPublicCut.same_bad
