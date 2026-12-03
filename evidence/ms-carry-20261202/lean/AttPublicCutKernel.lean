/- Attempt-count port of PublicCutKernel.lean at b9abdd62844.
Source SHA-256: 76ed61cd61afc553d21eb891f053a9001f4aa143040c347146745882af812499.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicCutKernel
import AttAdaptiveJointKernelRA
import AttAdaptiveNativeGlobalReply
import AttPublicCandidateKernel
import AttAdaptiveFullLaw
import AttPublicCampaignCandidateIndependence
import AdaptiveJointKernelRA
import AdaptiveNativeGlobalReply
import PublicCandidateKernel
import AspisPrefixCandidatesRA
import PublicKernelBounds
import PublicCutDraws
import ProgrammedTrivialObservation

/-! Analytic simulator kernel at a reached-and-allowed table as a tape average
of the actual joint continuation; and the vanishing of both analytic values,
with identical hybrids, at every other table. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.AttPublicCut
open ManySpend.PublicCut hiding kernel_point nonra_point selected_kernel_joint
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

/-- At a reached-and-allowed table, the analytic simulator kernel at simulator
coins σ is the tape average of the joint continuation, whenever the store
relation at σ holds. -/
theorem kernel_point (h : AU a → State) (σ : PC50)
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (hres : (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o)
    (allowed : Allowed policy r)
    (familyReady : ∀ r, Allowed policy r → ∀ t, ((family r.note).data t).available = ready r.publicInput t)
    (same : ManySpend.LocalReservation.SameAt (SelectedKeys σ) st.nonces ss.nonces)
    (prefixBudget : readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (cover : ∀ tape e, e ∈ outputReads62 (AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
      ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape) → e.1 ∈ addressUnion a)
    (afterWithin : ∀ tape,
      let obs := AttFullPublication.draw P a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (FullPublication.encode P a) tape
      queries (fun q => (det62 (fun q => q = r.publicInput.pubBytes) obs q).getD ((extendTable (addressUnion a) outside h) q))
        (CutObserver.after RP env d0 replyOf test obs (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2) :
    let i := stmtOf (select p) ob h
    publicKernel P (FullPublication.encode P a) (pubView (a i).s (a i).store) σ
      (h (addressIn a i (anchor57 (a i).s (a i).store)))
      (fun o => G4 (rawDet a i) ob (h,o) = true) =
    expectation (publicTapeLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint)
      (fun t => PTOP.T1AssemblyPivot.indicator (CutObserver.jointAfter RP env (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other (extendTable (addressUnion a) outside h)) test (evalProgram (extendTable (addressUnion a) outside h) p)
        (fun q => q = r.publicInput.pubBytes) (extendTable (addressUnion a) outside h)
        (adapterResult pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) serialize r.publicInput ss σ t ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)).1 = true)) := by
  intro i
  set front := evalProgram (extendTable (addressUnion a) outside h) p with hfrontDef
  have agree : ∀ q, q ∉ addressUnion a → outside q = (extendTable (addressUnion a) outside h) q := by
    intro q hq
    simp only [extendTable, dif_neg hq]
  have table : (fun q : AU a => (extendTable (addressUnion a) outside h) q.val) = h := by
    funext q
    exact extendTable_inside (addressUnion a) outside h q
  have hseek0 : (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0).runFrom
      (extendTable (addressUnion a) outside h) OracleState.empty = front := by
    show _ = evalProgram (extendTable (addressUnion a) outside h) (prefixProgram RP env kF.val d0 C ())
    unfold prefixProgram
    convert (fold_run (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial
      0 0 0) OracleState.empty).symm using 4 <;> first | rfl | exact Subsingleton.elim _ _
  have qBudget : queries (extendTable (addressUnion a) outside h) p ≤ Q1 := by
    unfold prefixProgram
    have hq := fold_queries_le (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0)
      OracleState.empty
    rw [readCount_eq, hseek0] at hq
    convert hq.trans prefixBudget using 3 <;> first | rfl | exact Subsingleton.elim _ _
  have beforeVal : real (CutObserver.observer RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test).before
      h = some front := by
    rw [← table, CutObserver.observer_before]
    unfold prefixTree
    have e := capped_fold_exact (addressUnion a) outside (extendTable (addressUnion a) outside h) agree Q1
      (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0) OracleState.empty
      (by rw [hseek0]; exact prefixBudget)
    rw [hseek0] at e
    convert e using 6 <;> first | rfl | exact Subsingleton.elim _ _
  have ra : CutObserver.RA RP front = true := by
    unfold CutObserver.RA
    rw [hres]
    exact decide_eq_true allowed
  have hidx : i = select p (some front) := by
    show select p (real (ob).before h) = _
    rw [CutObserver.observerRA_before, beforeVal]
  have startEq : start (select p (some front)) = ⟨family r.note,r.publicInput,st⟩ := by
    have sel := select_eval p (extendTable (addressUnion a) outside h)
    cases hs : select p (some front) with
    | none => rw [hs] at sel; simp [candidateValue] at sel
    | some z =>
      rw [hs] at sel
      simp only [candidateValue, Option.some.injEq] at sel
      show startOfCutRA RP family fallback z.val.result = _
      rw [sel, hres]
      simp only [startOfCutRA]
      exact if_pos (show (RP).base.allowed () r from allowed)
  have dataEq : a i = candidateData P aw ae (family r.note) r.publicInput st := by
    rw [hidx]; simp only [startEq]
  have pubEq : (a i).s.publicInput = r.publicInput := by rw [dataEq]; rfl
  have view : pubView (a i).s (a i).store =
      adapterView (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) (a i).s.publicInput st := by
    rw [dataEq]
    exact candidate_view P aw ae reference ready (family r.note) r.publicInput st (familyReady r allowed)
  have anchorEq : h (addressIn a i (anchor57 (a i).s (a i).store)) = (extendTable (addressUnion a) outside h) r.publicInput.pubBytes := by
    calc h (addressIn a i (anchor57 (a i).s (a i).store))
        = (extendTable (addressUnion a) outside h) (addressIn a i (anchor57 (a i).s (a i).store)).val :=
          (extendTable_inside (addressUnion a) outside h _).symm
      _ = (extendTable (addressUnion a) outside h) (anchor57 (a i).s (a i).store).val := by
          rw [AttFullPublication.addressIn_val P aw ae (fun i => (start i).witness) (fun i => (start i).publicInput)
            (fun i => (start i).wallet) i (anchor57 (a i).s (a i).store)]
      _ = (extendTable (addressUnion a) outside h) (a i).s.publicInput.pubBytes := rfl
      _ = (extendTable (addressUnion a) outside h) r.publicInput.pubBytes := by rw [pubEq]
  have core := AttFullPublication.kernel_joint_afterRA P a RP env
    (fun _ => sourceVariant P aw ae reference) (fun x _ => ready x) serialize i σ
    ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) outside Q1 Q2 kF.val d0 (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other (extendTable (addressUnion a) outside h)) C () () r deliver next st ss j o test
    front rfl hres ra (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl pubEq.symm view rfl same agree qBudget
    (by rw [hidx]; exact cover) (by rw [pubEq, hidx]; exact afterWithin)
  dsimp only at core
  have hG : (fun o => G4 (rawDet a i) ob (h,o) = true) =
      (fun o => G4 (rawDet a i) ob ((fun q => (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other (extendTable (addressUnion a) outside h)).oracle q.val),o) = true) := by
    rw [show (fun q : AU a => (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest other (extendTable (addressUnion a) outside h)).oracle q.val) = h from table]
  rw [anchorEq, hG, core]
  unfold adapterLaw
  rw [ManySpend.FiniteLaw.mass_expectation, ManySpend.FiniteLaw.expectation_push]
  simp only [pubEq]
  rfl

/-- A table that is not reached-and-allowed: identical hybrids, and both
analytic values vanish. -/
theorem nonra_point (h : AU a → State)
    (notRA : CutObserver.RA RP (evalProgram (extendTable (addressUnion a) outside h) p) = false)
    (prefixBudget : readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1) :
    (∀ s, pscheduledExecution RP env (cutoff (kF.val+1)) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) =
      pscheduledExecution RP env (cutoff kF.val) () C (PublicCampaign.drawOracle pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h))) ∧
    (∀ c, nativeRaw a (FullPublication.encode P a) (select p) ob h c = false) ∧
    (∀ σ, let i := stmtOf (select p) ob h
      publicKernel P (FullPublication.encode P a) (pubView (a i).s (a i).store) σ
        (h (addressIn a i (anchor57 (a i).s (a i).store)))
        (fun o => G4 (rawDet a i) ob (h,o) = true) = 0) := by
  set front := evalProgram (extendTable (addressUnion a) outside h) p with hfrontDef
  have agree : ∀ q, q ∉ addressUnion a → outside q = (extendTable (addressUnion a) outside h) q := by
    intro q hq
    simp only [extendTable, dif_neg hq]
  have table : (fun q : AU a => (extendTable (addressUnion a) outside h) q.val) = h := by
    funext q
    exact extendTable_inside (addressUnion a) outside h q
  have hseek0 : (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0).runFrom
      (extendTable (addressUnion a) outside h) OracleState.empty = front := by
    show _ = evalProgram (extendTable (addressUnion a) outside h) (prefixProgram RP env kF.val d0 C ())
    unfold prefixProgram
    convert (fold_run (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial
      0 0 0) OracleState.empty).symm using 4 <;> first | rfl | exact Subsingleton.elim _ _
  have qBudget : queries (extendTable (addressUnion a) outside h) p ≤ Q1 := by
    unfold prefixProgram
    have hq := fold_queries_le (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0)
      OracleState.empty
    rw [readCount_eq, hseek0] at hq
    convert hq.trans prefixBudget using 3 <;> first | rfl | exact Subsingleton.elim _ _
  have beforeVal : real (CutObserver.observer RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test).before
      h = some front := by
    rw [← table, CutObserver.observer_before]
    unfold prefixTree
    have e := capped_fold_exact (addressUnion a) outside (extendTable (addressUnion a) outside h) agree Q1
      (seek RP env (fun _ => .real) kF.val d0 C () initial simInitial 0 0 0) OracleState.empty
      (by rw [hseek0]; exact prefixBudget)
    rw [hseek0] at e
    convert e using 6 <;> first | rfl | exact Subsingleton.elim _ _
  have afterFalse : ∀ o (H' : AU a → State),
      real ((ob).after o (real (ob).before h)) H' = false := by
    intro o H'
    rw [CutObserver.observerRA_before, beforeVal]
    exact CutObserver.observerRA_after_not RP env _ outside Q1 Q2 kF.val d0 C () replyOf test o front notRA H'
  refine ⟨?_, ?_, ?_⟩
  · intro s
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
    apply CampaignSplice.trivial_cut_execution
    intro c' r' deliver' next' st' ss' i' j' o' hsel
    have hsel' : (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected c' r' deliver' next' st' ss' i' j' o' := by
      rw [← evalD]
      convert hsel using 3 <;> first | rfl | exact Subsingleton.elim _ _
    unfold CutObserver.RA at notRA
    rw [hsel'] at notRA
    exact notRA
  · intro c
    simp only [nativeRaw, stmtOf]
    exact afterFalse _ h
  · intro σ i
    apply FullPublication.kernel_false
    intro o hG
    unfold G4 at hG
    rw [afterFalse] at hG
    exact Bool.false_ne_true hG

end ManySpend.AttPublicCut
end
#print axioms ManySpend.AttPublicCut.kernel_point
#print axioms ManySpend.AttPublicCut.nonra_point
