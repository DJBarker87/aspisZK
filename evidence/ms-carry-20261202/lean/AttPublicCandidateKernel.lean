/- Attempt-count port of PublicCandidateKernel.lean at b9abdd62844.
Source SHA-256: e574b47e58403cc9d830fa765204c47b96b12366728239cec8ddcefddb6f9816.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicCandidateKernel
import AttAdaptiveJointKernel
import AttPublicEndpointStoreAgreement
import AdaptiveJointKernel
import AdaptiveCandidatePublicView
import PublicEndpointStoreAgreement

/-! Instantiate the analytic kernel with the actual public provider, exact
finite prefix candidates and native family. Only the family's public ready
binding, actual path budgets and patch carrier support remain as applicability
premises, in addition to the original provider and charged-event premises. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.AttPublicCut
open ManySpend.PublicCut hiding selected_kernel_joint
open ManySpend.AttPublicCut
open V1Close  ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.PublicSampler hiding adapterLaw adapterLaw_mass adapterResult adapterResult_visible adapter_common_extension adapter_reply_patch_law adapter_visible_same_at callDraw_wire_observed expectation_publicSeedLaw observedWireReply publicSeedLaw publicTapeLaw simulateP wireReply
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
    (exposed : ManySpend.AttSampler.Wire → List Bytes)
set_option hygiene false in
local notation "RP" => AttProvider.provider pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
  (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x)
  family policy familyTyped familyValid allocation initial simInitial cost charges exposed
set_option hygiene false in
local notation "Seed" => PublicProvider.S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
  P.terminal P.queryPoint P.foldPoint
variable (env : Environment AspisRR.Public (ManySpend.Witness F) ManySpend.AttSampler.Wire Bytes State Unit Seed)
    (k : Nat) (d : Draw Unit Bytes State Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
set_option hygiene false in
local notation "p" => prefixProgram RP env k d C ()
set_option hygiene false in
local notation "start" => startOfCandidate RP env k d C () family reference
set_option hygiene false in
local notation "a" => fun i : Candidate p => candidateData P aw ae (start i).witness (start i).publicInput (start i).wallet
variable (outside : Bytes → State) (Q1 Q2 : Nat)
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => AttFullPublication.reply P a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observer RP env (addressUnion a) outside Q1 Q2 k d C () replyOf test
set_option hygiene false in
local notation "idx" => stmtOf (select p) ob (fun q => d.oracle q.val)
set_option hygiene false in
local notation "pc" => (d.simSamplerCoins k).simCoins

/-- The selected candidate is the actual reached request, family witness and
native store. Its public simulator law uses the simulator prefix store; the
existing coordinate event supplies the nonce-store relation. -/
theorem selected_kernel_joint
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((seek RP env (fun _ => .real) k d C () initial simInitial
      0 0 0).runFrom d.oracle OracleState.empty).result = .selected () r deliver next st ss k j o)
    (allowed : Allowed policy r)
    (familyReady : ∀ r, Allowed policy r → ∀ t, ((family r.note).data t).available = ready r.publicInput t)
    (mode : Nat → World) (before : ∀ i, i < k → mode i = .real) (sim : mode k = .simulated)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint mode)
      (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial)
      k d (entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal))
    (agree : ∀ q, q ∉ addressUnion a → outside q = d.oracle q)
    (prefixBudget : readsFrom (entries ((seek RP env (fun _ => .real) k d C () initial simInitial
      0 0 0).runFrom d.oracle OracleState.empty).journal) (fun _ => true) ≤ Q1)
    (cover : ∀ tape e, e ∈ outputReads62 (AttFullPublication.draw P a idx pc
      (d.oracle r.publicInput.pubBytes) (FullPublication.encode P a) tape) → e.1 ∈ addressUnion a)
    (afterWithin : ∀ tape,
      let obs := AttFullPublication.draw P a idx pc (d.oracle r.publicInput.pubBytes) (FullPublication.encode P a) tape
      queries (fun q => (det62 (fun q => q = r.publicInput.pubBytes) obs q).getD (d.oracle q))
        (CutObserver.after RP env d replyOf test obs (evalProgram d.oracle p)) ≤ Q2) :
    publicKernel P (FullPublication.encode P a) (pubView (a idx).s (a idx).store) pc (d.oracle r.publicInput.pubBytes)
      (fun obs => G4 (rawDet a idx) ob ((fun q => d.oracle q.val),obs) = true) =
    (adapterLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
      (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) serialize r.publicInput ss pc
        (d.oracle r.publicInput.pubBytes)).mass (fun z =>
      CutObserver.jointAfter RP env d test
        ((seek RP env (fun _ => .real) k d C () initial simInitial 0 0 0).runFrom d.oracle OracleState.empty)
        (fun q => q = r.publicInput.pubBytes) d.oracle z.1 = true) := by
  have selected : start idx = ⟨family r.note,r.publicInput,st⟩ :=
    selected_start RP env k d C () family reference (addressUnion a) outside Q1 agree
      (by convert prefixBudget using 8 <;> first | rfl | exact Subsingleton.elim _ _)
      () r deliver next st ss k j o (by convert reached using 6 <;> first | rfl | exact Subsingleton.elim _ _)
  have dataEq : a idx = candidateData P aw ae (family r.note) r.publicInput st := by
    simp only [selected]
  have pubEq : (a idx).s.publicInput = r.publicInput := by rw [dataEq]; rfl
  have view : pubView (a idx).s (a idx).store =
      adapterView (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) (a idx).s.publicInput st := by
    rw [dataEq]
    exact candidate_view P aw ae reference ready (family r.note) r.publicInput st (familyReady r allowed)
  have same := AttProvider.endpoint_prefix_same_at pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
    P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
    (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) family policy familyTyped familyValid allocation
    initial simInitial cost charges exposed env d C k r deliver next st ss j o reached mode before off
  simp only [AttPublicKeys.coins,sim] at same
  have beforeWithin : queries d.oracle p ≤ Q1 := by
    have h := fold_queries_le d.oracle
      (seek RP env (fun _ => .real) k d C () initial simInitial 0 0 0) OracleState.empty
    rw [readCount_eq] at h
    have h2 := h.trans prefixBudget
    unfold prefixProgram
    convert h2 using 3 <;> first | rfl | exact Subsingleton.elim _ _
  have core := AttFullPublication.kernel_joint_after P a RP env
    (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) serialize idx pc
    (d.oracle r.publicInput.pubBytes) outside Q1 Q2 k d C () () r deliver next st ss j o test
    (by convert reached using 6 <;> first | rfl | exact Subsingleton.elim _ _) pubEq.symm view rfl same agree beforeWithin cover
    (by simpa only [pubEq] using afterWithin)
  simp only [pubEq] at core
  convert core using 1 <;> rfl

end ManySpend.AttPublicCut
end
#print axioms ManySpend.AttPublicCut.selected_kernel_joint
