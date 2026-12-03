/- Attempt-count port of PublicNativeKernel.lean at b9abdd62844.
Source SHA-256: bbedcb3665bced38459be871d7e83ae9946cacf0bba6c72c31bcb23f63d0e801.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import PublicNativeKernel
import AttPublicCandidateKernel
import AttAdaptiveNativeGlobalReply
import PublicCandidateKernel
import AdaptiveNativeGlobalReply
import AspisPrefixCandidatesRA
import ProgrammedMaskedObserver
import ProgrammedSuffixCoins

/-! Native side of the analytic comparison at a reached-and-allowed table.
The observer and candidate family are built from a REFERENCE draw d0 (fixed
by the non-selected seeds); the actual draw d may differ in its table and its
selected seed. nativeRaw on d's table and the actual real coins equals the
retained after program fed with the ACTUAL native wire reply. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.AttPublicCut
open ManySpend.PublicCut hiding selected_kernel_joint selected_native_joint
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
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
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
    (k : Nat) (d0 : Draw Unit Bytes State Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
set_option hygiene false in
local notation "p" => prefixProgram RP env k d0 C ()
set_option hygiene false in
local notation "start" => startRA RP env k d0 C () family fallback
set_option hygiene false in
local notation "a" => fun i : Candidate p => candidateData P aw ae (start i).witness (start i).publicInput (start i).wallet
variable (outside : Bytes → State) (Q1 Q2 : Nat)
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend.AttSampler.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => AttFullPublication.reply P a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 k d0 C () replyOf test

set_option hygiene false in
local notation "nativeReplyOf" => fun (d : Draw Unit Bytes State Seed) (r : ManySpend.Request) (pc : PC50)
    (st : WalletStore) =>
  ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire)
    (Ctx := Unit) (.code k)
    (AttProvider.nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
      k () r r.publicInput (family r.note) pc st (d.codeCoins k))).run d.oracle).1.1

/-- At a reached-and-allowed table, the analytic native value is the retained
after program of the ACTUAL draw, fed with the ACTUAL native wire reply at the
given real coins. Capacity premises are path bounds, named explicitly. -/
theorem selected_native_joint
    (d : Draw Unit Bytes State Seed) (pc : PC50)
    (samePrefix : prefixProgram RP env k d C () = p)
    (hsc : ∀ i, k < i → d0.simSamplerCoins i = d.simSamplerCoins i)
    (hcc : ∀ i, k < i → d0.simCodeCoins i = d.simCodeCoins i)
    (hown : ∀ o, d0.ownCoins o = d.ownCoins o)
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply ManySpend.AttSampler.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request ManySpend.AttSampler.Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((seek RP env (fun _ => .real) k d C () initial simInitial
      0 0 0).runFrom d.oracle OracleState.empty).result = .selected () r deliver next st ss k j o)
    (allowed : Allowed policy r)
    (agree : ∀ q, q ∉ addressUnion a → outside q = d.oracle q)
    (prefixBudget : readsFrom (entries ((seek RP env (fun _ => .real) k d C () initial simInitial
      0 0 0).runFrom d.oracle OracleState.empty).journal) (fun _ => true) ≤ Q1)
    (afterWithin : ∀ obs, queries d.oracle
      (CutObserver.after RP env d0 replyOf test obs (evalProgram d.oracle p)) ≤ Q2) :
    nativeRaw a (FullPublication.encode P a) (select p) ob (fun q => d.oracle q.val) pc =
      evalProgram d.oracle (CutObserver.after RP env d (fun _ reply => reply) test
        (nativeReplyOf d r pc st)
        ((seek RP env (fun _ => .real) k d C () initial simInitial 0 0 0).runFrom d.oracle OracleState.empty)) := by
  have evalFront : evalProgram d.oracle p = (seek RP env (fun _ => .real) k d C () initial simInitial
      0 0 0).runFrom d.oracle OracleState.empty := by
    rw [← samePrefix]
    unfold prefixProgram
    convert fold_run d.oracle (seek RP env (fun _ => .real) k d C () initial simInitial 0 0 0)
      OracleState.empty using 4 <;> first | rfl | exact Subsingleton.elim _ _
  have hseek0 : (seek RP env (fun _ => .real) k d0 C () initial simInitial 0 0 0).runFrom
      d.oracle OracleState.empty = (seek RP env (fun _ => .real) k d C () initial simInitial
      0 0 0).runFrom d.oracle OracleState.empty := by
    rw [← evalFront]
    unfold prefixProgram
    convert (fold_run d.oracle (seek RP env (fun _ => .real) k d0 C () initial simInitial
      0 0 0) OracleState.empty).symm using 4 <;> first | rfl | exact Subsingleton.elim _ _
  have qBudget : queries d.oracle p ≤ Q1 := by
    rw [← samePrefix]
    unfold prefixProgram
    have h := fold_queries_le d.oracle (seek RP env (fun _ => .real) k d C () initial simInitial 0 0 0)
      OracleState.empty
    rw [readCount_eq] at h
    convert h.trans prefixBudget using 3 <;> first | rfl | exact Subsingleton.elim _ _
  have beforeVal : real (CutObserver.observer RP env (addressUnion a) outside Q1 Q2 k d0 C () replyOf test).before
      (fun q => d.oracle q.val) = some ((seek RP env (fun _ => .real) k d C () initial simInitial
        0 0 0).runFrom d.oracle OracleState.empty) := by
    rw [CutObserver.observer_before]
    unfold prefixTree
    have e := capped_fold_exact (addressUnion a) outside d.oracle agree Q1
      (seek RP env (fun _ => .real) k d0 C () initial simInitial 0 0 0) OracleState.empty
      (by rw [hseek0]; exact prefixBudget)
    rw [hseek0] at e
    convert e using 6 <;> first | rfl | exact Subsingleton.elim _ _
  have ra : CutObserver.RA RP ((seek RP env (fun _ => .real) k d C () initial simInitial
      0 0 0).runFrom d.oracle OracleState.empty) = true := by
    unfold CutObserver.RA
    rw [reached]
    exact decide_eq_true allowed
  have startEq : start (select p (some ((seek RP env (fun _ => .real) k d C () initial simInitial
      0 0 0).runFrom d.oracle OracleState.empty))) = ⟨family r.note,r.publicInput,st⟩ := by
    have sel := select_eval p d.oracle
    rw [evalFront] at sel
    cases hs : select p (some ((seek RP env (fun _ => .real) k d C () initial simInitial
        0 0 0).runFrom d.oracle OracleState.empty)) with
    | none => rw [hs] at sel; simp [candidateValue] at sel
    | some z =>
      rw [hs] at sel
      simp only [candidateValue, Option.some.injEq] at sel
      show startOfCutRA RP family fallback z.val.result = _
      rw [sel, reached]
      simp only [startOfCutRA]
      exact if_pos (show (RP).base.allowed () r from allowed)
  -- the analytic value at the reached table
  set front := (seek RP env (fun _ => .real) k d C () initial simInitial 0 0 0).runFrom
    d.oracle OracleState.empty with hfront
  set idx := select p (some front) with hidx
  set nobs := nativeEmitX62 (withCoins50 (a idx).s pc) (FullPublication.encode P a)
    (fun b => restrictTable a idx (fun q => d.oracle q.val) (enc57 (a idx).s (a idx).store b))
    (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s (fun b => restrictTable a idx (fun q => d.oracle q.val)
      (enc57 (a idx).s (a idx).store b))) (guarded33 (withCoins50 (a idx).s pc) (a idx).store)) with hnobs
  have stepA : nativeRaw a (FullPublication.encode P a) (select p) ob (fun q => d.oracle q.val) pc =
      real ((CutObserver.observer RP env (addressUnion a) outside Q1 Q2 k d0 C () replyOf test).after nobs
        (some front)) (fun q => d.oracle q.val) := by
    simp only [nativeRaw, stmtOf]
    rw [CutObserver.observerRA_before, beforeVal,
      CutObserver.observerRA_after_ra RP env _ outside Q1 Q2 k d0 C () replyOf test _ front ra] <;> rfl
  have stepB : real ((CutObserver.observer RP env (addressUnion a) outside Q1 Q2 k d0 C () replyOf test).after nobs
        (some front)) (fun q => d.oracle q.val) =
      evalProgram d.oracle (CutObserver.after RP env d0 replyOf test nobs front) := by
    have core := CutObserver.observer_after RP env (addressUnion a) outside d.oracle d.oracle agree agree
      Q1 Q2 k d0 C () replyOf test nobs qBudget (afterWithin nobs)
    dsimp only at core
    rw [beforeVal] at core
    refine core.trans (congrArg (fun z => evalProgram d.oracle
      (CutObserver.after RP env d0 replyOf test nobs z)) ?_)
    convert hseek0 using 3 <;> first | rfl | exact Subsingleton.elim _ _
  have stepC := CutObserver.after_reply RP env d0 replyOf test nobs front () r deliver next st ss k j o reached
  have stepD := CutObserver.after_draw_congr RP env d d0 k hsc hcc hown rfl (fun _ reply => reply) test
    (replyOf r nobs) front () r deliver next st ss j o reached
  have hx : (start idx).publicInput = r.publicInput := by rw [startEq]
  have hcode : ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire)
      (Ctx := Unit) (.code k)
      (AttProvider.nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
        k () r (start idx).publicInput (start idx).witness pc (start idx).wallet (d.codeCoins k))).run d.oracle).1.1 =
      nativeReplyOf d r pc st := by
    rw [startEq]
  have global := AttFullPublication.nativeCode_reply_global P aw ae (fun i => (start i).witness)
    (fun i => (start i).publicInput) (fun i => (start i).wallet) serialize idx k r pc (d.codeCoins k) d.oracle
  have hreply : AttFullPublication.reply P a serialize r.publicInput nobs = nativeReplyOf d r pc st := by
    calc AttFullPublication.reply P a serialize r.publicInput nobs
        = AttFullPublication.reply P a serialize (start idx).publicInput nobs := by rw [hx]
      _ = ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire)
          (Ctx := Unit) (.code k)
          (AttProvider.nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
            k () r (start idx).publicInput (start idx).witness pc (start idx).wallet (d.codeCoins k))).run
              d.oracle).1.1 := global.symm
      _ = nativeReplyOf d r pc st := hcode
  rw [stepA, stepB, stepC, stepD]
  exact congrArg (fun z => evalProgram d.oracle (CutObserver.after RP env d (fun _ reply => reply) test z front))
    hreply

end ManySpend.AttPublicCut
end
#print axioms ManySpend.AttPublicCut.selected_native_joint
