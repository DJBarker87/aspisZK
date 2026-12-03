/- Attempt-count port of PublicCutInner.lean at b9abdd62844.
Source SHA-256: 2be94cba3ad4c997ba771c710b4fe791418257355e1767c99658028f8be98421.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicCutInner
import AttPublicCutReal
import AttPublicCutSim
import AttPublicCutKernel
import PublicCutReal
import PublicCutSim
import PublicCutKernel
import AspisComparisonAverage

/-! The one-cut inequality for the actual Aspis campaign law at fixed
non-selected seeds and outside answers: the abstract cut bound instantiated
with the pointwise identities of PublicCutReal, PublicCutSim, PublicCutKernel. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.AttPublicCut
open ManySpend.PublicCut hiding cutBR cutBS cutJ cutK cutN cutR cutRA cutS cutSame cut_inner front_ordinal kernel_point nonra_point real_point same_bad selected_kernel_joint selected_native_joint sim_point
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
open PTOP.AspisPrivacyCertificate55fP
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

include P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges
  exposed fallback env n rest other kF C outside Q1 Q2 test

@[irreducible] def cutR (h : AU a → State) (r σ : PC50) (t : (PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint)) : ℚ :=
  PTOP.T1AssemblyPivot.indicator (test (pobservation (pscheduledExecution RP env (cutoff (kF.val+1)) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h)))) = true)
@[irreducible] def cutS (h : AU a → State) (r σ : PC50) (t : (PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint)) : ℚ :=
  PTOP.T1AssemblyPivot.indicator (test (pobservation (pscheduledExecution RP env (cutoff kF.val) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h)))) = true)
@[irreducible] def cutN (h : AU a → State) (r : PC50) : ℚ :=
  PTOP.T1AssemblyPivot.indicator (nativeRaw a (FullPublication.encode P a) (select p) ob h r = true)
@[irreducible] def cutK (h : AU a → State) (σ : PC50) : ℚ :=
  let i := stmtOf (select p) ob h
  publicKernel P (FullPublication.encode P a) (pubView (a i).s (a i).store) σ
    (h (addressIn a i (anchor57 (a i).s (a i).store))) (fun o => G4 (rawDet a i) ob (h,o) = true)
@[irreducible] def cutJ (h : AU a → State) (σ : PC50) (t : (PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint)) : ℚ :=
  match (evalProgram (extendTable (addressUnion a) outside h) p).result with
  | .selected _ r _ _ _ ss _ _ _ => PTOP.T1AssemblyPivot.indicator (CutObserver.jointAfter RP env (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other (extendTable (addressUnion a) outside h)) test
      (evalProgram (extendTable (addressUnion a) outside h) p) (fun q => q = r.publicInput.pubBytes) (extendTable (addressUnion a) outside h)
      (adapterResult pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) serialize r.publicInput ss σ t ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)).1 = true)
  | .finished _ => 0
@[irreducible] def cutRA (h : AU a → State) : Prop := CutObserver.RA RP (evalProgram (extendTable (addressUnion a) outside h) p) = true
@[irreducible] def cutBR (h : AU a → State) (r σ : PC50) (t : (PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint)) : Prop :=
  HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff (kF.val+1))) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h)) (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (kF.val+1)) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h))).journal) ∨ ProgrammingBad kF.val (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (kF.val+1)) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h))).journal)
@[irreducible] def cutBS (h : AU a → State) (r σ : PC50) (t : (PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint)) : Prop :=
  HonestCall.RevPublic.KeyClash (AttPublicKeys.batch pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint (cutoff kF.val)) (AttPublicKeys.initial pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint initial simInitial) kF.val (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h)) (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h))).journal) ∨ ProgrammingBad kF.val (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF (⟨r,σ,t⟩ : Seed)) (extendTable (addressUnion a) outside h))).journal)
@[irreducible] def cutSame (h : AU a → State) (σ : PC50) : Prop :=
  match (evalProgram (extendTable (addressUnion a) outside h) p).result with
  | .selected _ r _ _ st ss _ _ _ => (Allowed policy r →
      ManySpend.LocalReservation.SameAt (SelectedKeys σ) st.nonces ss.nonces)
  | .finished _ => True

theorem front_ordinal (h : AU a → State) :
    CampaignSplice.OrdinalK kF.val (evalProgram (extendTable (addressUnion a) outside h) p).result := by
  have l := CampaignSplice.leaves_run (CampaignSplice.OrdinalK kF.val) (extendTable (addressUnion a) outside h) _
    (CampaignSplice.seek_leaves RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0) OracleState.empty
  have e : evalProgram (extendTable (addressUnion a) outside h) p = (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0).runFrom
      (extendTable (addressUnion a) outside h) OracleState.empty := by
    unfold prefixProgram
    convert fold_run (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial
      0 0 0) OracleState.empty using 4 <;> first | rfl | exact Subsingleton.elim _ _
  rw [e]; exact l

/-- One cut, one choice of the non-selected seeds and of the outside answers:
the two adjacent hybrids, averaged over the shared table and the selected seed
(real coins, simulator coins and public tape), differ by at most the adaptive
one-payment bound plus the real hybrid's and (twice) the simulated hybrid's
KeyClash/ProgrammingBad masses. Named premises: the one-payment statement
hypotheses at every analytic table, the wallet product law, the family's public
availability, and the prefix/continuation capacities and patch cover. -/

theorem cut_inner (wallet : HonestCall.Law PC50) (nu : CoinCoord50 → State → ℚ) (epsChk : ℚ)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf (select p) ob h)) epsChk)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 (fun c => wallet.mass (· = c)) 190 nu)
    (familyReady : ∀ r, Allowed policy r → ∀ t, ((family r.note).data t).available = ready r.publicInput t)
    (capacity : ∀ h : AU a → State, readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (afterNative : ∀ (h : AU a → State) obs, queries (extendTable (addressUnion a) outside h)
      (CutObserver.after RP env d0 replyOf test obs (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2)
    (coverSim : ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint) e, e ∈ outputReads62 (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) → e.1 ∈ addressUnion a)
    (afterSim : ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
      (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
      (st ss : WalletStore) (j o : Nat),
      (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
      ∀ (σ : PC50) (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext
        P.terminal P.queryPoint P.foldPoint),
        queries (fun q => (det62 (fun q => q = r.publicInput.pubBytes) (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) q).getD ((extendTable (addressUnion a) outside h) q))
          (CutObserver.after RP env d0 replyOf test (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2) :
    |average (fun h : AU a → State => ManySpend.FiniteLaw.E3 wallet (publicTapeLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint) (cutR P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside test h)) -
      average (fun h : AU a → State => ManySpend.FiniteLaw.E3 wallet (publicTapeLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint) (cutS P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside test h))| ≤
      (((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190) + average (fun h : AU a → State => ManySpend.FiniteLaw.E3 wallet (publicTapeLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint)
          (fun r σ t => if cutBR P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside h r σ t then 1 else 0)) +
        2 * average (fun h : AU a → State => ManySpend.FiniteLaw.E3 wallet (publicTapeLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint)
          (fun r σ t => if cutBS P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside h r σ t then 1 else 0)) := by
  have ind01 : ∀ P' : Prop, 0 ≤ PTOP.T1AssemblyPivot.indicator P' ∧ PTOP.T1AssemblyPivot.indicator P' ≤ 1 := by
    intro P'; unfold PTOP.T1AssemblyPivot.indicator; split <;> norm_num
  apply ManySpend.FiniteLaw.abstract_cut wallet (publicTapeLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint) (cutR P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside test) (cutS P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside test) (cutN P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside Q1 Q2 test)
    (cutK P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside Q1 Q2 test) (cutJ P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside test) (cutRA P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside) (cutBR P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside) (cutBS P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside) (cutSame P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside) (((Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^108 + 1/2^200 + 8*epsChk) + 56/(2 : ℚ)^190)
  · intro h r σ t; unfold cutR; exact ind01 _
  · intro h r σ t; unfold cutS; exact ind01 _
  · intro h r; unfold cutN; exact ind01 _
  · intro h σ; unfold cutK; exact FullPublication.kernel_bounds P _ _ _ _ _
  · intro h σ t
    unfold cutJ
    split
    · exact ind01 _
    · norm_num
  · -- tables that are not reached-and-allowed
    intro h hra
    unfold cutRA at hra
    have notRA : CutObserver.RA RP (evalProgram (extendTable (addressUnion a) outside h) p) = false := by simpa using hra
    obtain ⟨same, nz, kz⟩ := nonra_point P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside Q1 Q2 test h notRA (capacity h)
    refine ⟨?_, ?_, ?_⟩
    · intro r σ t; unfold cutR cutS; rw [same (⟨r,σ,t⟩ : Seed)]
    · intro r; unfold cutN; rw [nz r]; unfold PTOP.T1AssemblyPivot.indicator; simp
    · intro σ; unfold cutK; exact kz σ
  · -- real side
    intro h hra r σ t hb
    unfold cutRA at hra
    unfold cutBR at hb
    have ord := front_ordinal P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside Q1 Q2 test h
    unfold CutObserver.RA at hra
    cases hres : (evalProgram (extendTable (addressUnion a) outside h) p).result with
    | finished z => rw [hres] at hra; simp at hra
    | selected c' r' deliver next st ss i j o =>
      rw [hres] at hra ord
      have hi : i = kF.val := ord
      subst hi
      have allowed : Allowed policy r' := of_decide_eq_true hra
      have core := real_point P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside Q1 Q2 test h (⟨r,σ,t⟩ : Seed) r' deliver next st ss j o hres allowed
        (fun hk => hb (Or.inl hk)) (fun hp => hb (Or.inr hp)) (capacity h) (afterNative h)
      unfold cutR cutN
      rw [core]
  · -- simulated side
    intro h hra r σ t hb
    unfold cutRA at hra
    unfold cutBS at hb
    have ord := front_ordinal P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside Q1 Q2 test h
    unfold CutObserver.RA at hra
    cases hres : (evalProgram (extendTable (addressUnion a) outside h) p).result with
    | finished z => rw [hres] at hra; simp at hra
    | selected c' r' deliver next st ss i j o =>
      rw [hres] at hra ord
      have hi : i = kF.val := ord
      subst hi
      have allowed : Allowed policy r' := of_decide_eq_true hra
      have core := sim_point P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside test h (⟨r,σ,t⟩ : Seed) r' deliver next st ss j o hres allowed
        (fun hk => hb (Or.inl hk)) (fun hp => hb (Or.inr hp))
      unfold cutS cutJ
      rw [core, hres]
  · -- kernel
    intro h hra σ hsame
    unfold cutRA at hra
    unfold cutSame at hsame
    have ord := front_ordinal P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside Q1 Q2 test h
    unfold CutObserver.RA at hra
    cases hres : (evalProgram (extendTable (addressUnion a) outside h) p).result with
    | finished z => rw [hres] at hra; simp at hra
    | selected c' r' deliver next st ss i j o =>
      rw [hres] at hra ord hsame
      have hi : i = kF.val := ord
      subst hi
      have allowed : Allowed policy r' := of_decide_eq_true hra
      have core := kernel_point P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside Q1 Q2 test h σ r' deliver next st ss j o hres allowed familyReady (hsame allowed) (capacity h)
        (coverSim h r' deliver next st ss j o hres σ) (afterSim h r' deliver next st ss j o hres σ)
      unfold cutK cutJ
      dsimp only at core ⊢
      rw [core, hres]
  · -- store-relation failure is a simulated KeyClash
    intro h r σ t hns
    unfold cutSame at hns
    unfold cutBS
    have ord := front_ordinal P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside Q1 Q2 test h
    cases hres : (evalProgram (extendTable (addressUnion a) outside h) p).result with
    | finished z => rw [hres] at hns; simp at hns
    | selected c' r' deliver next st ss i j o =>
      rw [hres] at hns ord
      have hi : i = kF.val := ord
      subst hi
      have allowed : Allowed policy r' := Classical.byContradiction (fun na => hns (fun ha => absurd ha na))
      have notSame : ¬ ManySpend.LocalReservation.SameAt (SelectedKeys σ) st.nonces ss.nonces :=
        fun hs => hns (fun _ => hs)
      left
      exact same_bad P aw ae serialize reference ready family policy familyTyped familyValid allocation initial simInitial cost charges exposed fallback env n rest other kF C outside h (⟨r,σ,t⟩ : Seed) r' deliver next st ss j o hres allowed notSame
  · unfold cutN cutK
    exact AdaptivePublic.comparison_average P aw ae (fun i => (start i).witness) (fun i => (start i).publicInput)
      (fun i => (start i).wallet) (FullPublication.encode P a) (select p) ob epsChk hyp wallet nu walletKeys

end ManySpend.AttPublicCut
end
#print axioms ManySpend.AttPublicCut.front_ordinal
#print axioms ManySpend.AttPublicCut.cut_inner
