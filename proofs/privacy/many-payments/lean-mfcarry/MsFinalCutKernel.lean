import MsFinalCutNative
import WireMultiJointKernel

noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.MsFinal.Cut
open ManySpend.MsFinal
open ManySpend.WireMulti
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
set_option hygiene false in
local notation "Wire" => W.Wire
variable (W : ManySpend.WireMulti.OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (rel : MsFinal.RelSpec rows entry)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)
set_option hygiene false in
local notation "RP" => MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed
set_option hygiene false in
local notation "Seed" => WireMulti.Seed rows
variable (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit Seed)
    (k : Nat) (d0 : Draw Unit Bytes State Seed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
set_option hygiene false in
local notation "p" => prefixProgram RP env k d0 C ()
set_option hygiene false in
local notation "start" => startRA RP env k d0 C () (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback)
set_option hygiene false in
local notation "a" => fun i : Candidate p => MsFinal.Candidates.dataAt rows fallback (start i)
set_option hygiene false in
local notation "Ps" => fun i : Candidate p => MsFinal.Candidates.protocolAt rows fallback (start i)
set_option hygiene false in
local notation "aws" => fun i : Candidate p => (rows (Multi.lookup rows fallback (start i).publicInput)).aw
set_option hygiene false in
local notation "aes" => fun i : Candidate p => (rows (Multi.lookup rows fallback (start i).publicInput)).ae
variable (outside : Bytes → State) (Q1 Q2 : Nat)
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => WireMulti.FullPub.reply W Ps a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 k d0 C () replyOf test

/-- At a reached-and-allowed table, the analytic simulator kernel at simulator
coins σ is the tape average of the joint continuation, whenever the store
relation at σ holds. -/
theorem kernel_point (h : AU a → State) (σ : PC50)
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (hres : (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss k j o)
    (allowed : Allowed (Multi.schedulePolicy rows entry) r)
    (same : ManySpend.LocalReservation.SameAt (SelectedKeys σ) st.nonces ss.nonces)
    (prefixBudget : readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (cover : ∀ tape e, e ∈ outputReads62 (MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
      ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape) → e.1 ∈ addressUnion a)
    (afterWithin : ∀ tape,
      let obs := MultiFullPublication.draw Ps a (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
        ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) (MultiFullPublication.encode Ps a) tape
      queries (fun q => (det62 (fun q => q = r.publicInput.pubBytes) obs q).getD ((extendTable (addressUnion a) outside h) q))
        (CutObserver.after RP env d0 replyOf test obs (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2) :
    let i := stmtOf (select p) ob h
    publicKernel (Ps i) (MultiFullPublication.encode Ps a) (pubView (a i).s (a i).store) σ
      (h (addressIn a i (anchor57 (a i).s (a i).store)))
      (fun o => G4 (rawDet a i) ob (h,o) = true) =
    expectation (publicTapeLaw pivot (rows (Multi.lookup rows fallback r.publicInput)).protocol.g (rows (Multi.lookup rows fallback r.publicInput)).protocol.base (rows (Multi.lookup rows fallback r.publicInput)).protocol.words (protocolLayout (rows (Multi.lookup rows fallback r.publicInput)).protocol) (rows (Multi.lookup rows fallback r.publicInput)).protocol.tower (rows (Multi.lookup rows fallback r.publicInput)).protocol.ext (rows (Multi.lookup rows fallback r.publicInput)).protocol.terminal (rows (Multi.lookup rows fallback r.publicInput)).protocol.queryPoint (rows (Multi.lookup rows fallback r.publicInput)).protocol.foldPoint)
      (fun t => PTOP.T1AssemblyPivot.indicator (CutObserver.jointAfter RP env ({d0 with oracle := extendTable (addressUnion a) outside h}) test (evalProgram (extendTable (addressUnion a) outside h) p)
        (fun q => q = r.publicInput.pubBytes) (extendTable (addressUnion a) outside h)
        (WireMulti.adapterResult W pivot (rows (Multi.lookup rows fallback r.publicInput)).protocol.g (rows (Multi.lookup rows fallback r.publicInput)).protocol.base (rows (Multi.lookup rows fallback r.publicInput)).protocol.words (protocolLayout (rows (Multi.lookup rows fallback r.publicInput)).protocol) (rows (Multi.lookup rows fallback r.publicInput)).protocol.tower (rows (Multi.lookup rows fallback r.publicInput)).protocol.ext (rows (Multi.lookup rows fallback r.publicInput)).protocol.terminal (rows (Multi.lookup rows fallback r.publicInput)).protocol.queryPoint (rows (Multi.lookup rows fallback r.publicInput)).protocol.foldPoint (rows (Multi.lookup rows fallback r.publicInput)).protocol.earlyGuard (rows (Multi.lookup rows fallback r.publicInput)).protocol.traceGuard (rows (Multi.lookup rows fallback r.publicInput)).protocol.guard4 (fun _ => sourceVariant (rows (Multi.lookup rows fallback r.publicInput)).protocol (rows (Multi.lookup rows fallback r.publicInput)).aw (rows (Multi.lookup rows fallback r.publicInput)).ae ⟨(rows (Multi.lookup rows fallback r.publicInput)).witness,(rows (Multi.lookup rows fallback r.publicInput)).publicInput,(rows (Multi.lookup rows fallback r.publicInput)).wallet⟩) (fun x _ => (rows (Multi.lookup rows fallback r.publicInput)).ready x) serialize r.publicInput ss σ t ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)).1 = true)) := by
  intro i
  set front := evalProgram (extendTable (addressUnion a) outside h) p with hfrontDef
  have agree : ∀ q, q ∉ addressUnion a → outside q = (extendTable (addressUnion a) outside h) q := by
    intro q hq
    simp only [extendTable, dif_neg hq]
  have table : (fun q : AU a => (extendTable (addressUnion a) outside h) q.val) = h := by
    funext q
    exact extendTable_inside (addressUnion a) outside h q
  have hseek0 : (seek RP env (fun _ => .real) k d0 C () initial simInitial 0 0 0).runFrom
      (extendTable (addressUnion a) outside h) OracleState.empty = front := by
    show _ = evalProgram (extendTable (addressUnion a) outside h) (prefixProgram RP env k d0 C ())
    unfold prefixProgram
    convert (fold_run (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) k d0 C () initial simInitial
      0 0 0) OracleState.empty).symm using 4 <;> first | rfl | exact Subsingleton.elim _ _
  have qBudget : queries (extendTable (addressUnion a) outside h) p ≤ Q1 := by
    unfold prefixProgram
    have hq := fold_queries_le (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) k d0 C () initial simInitial 0 0 0)
      OracleState.empty
    rw [readCount_eq, hseek0] at hq
    convert hq.trans prefixBudget using 3 <;> first | rfl | exact Subsingleton.elim _ _
  have beforeVal : real (CutObserver.observer RP env (addressUnion a) outside Q1 Q2 k d0 C () replyOf test).before
      h = some front := by
    rw [← table, CutObserver.observer_before]
    unfold prefixTree
    have e := capped_fold_exact (addressUnion a) outside (extendTable (addressUnion a) outside h) agree Q1
      (seek RP env (fun _ => .real) k d0 C () initial simInitial 0 0 0) OracleState.empty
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
  have startEq : start (select p (some front)) = ⟨Multi.scheduleFamily rows entry r.note,r.publicInput,st⟩ := by
    have sel := select_eval p (extendTable (addressUnion a) outside h)
    cases hs : select p (some front) with
    | none => rw [hs] at sel; simp [candidateValue] at sel
    | some z =>
      rw [hs] at sel
      simp only [candidateValue, Option.some.injEq] at sel
      show startOfCutRA RP (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback) z.val.result = _
      rw [sel, hres]
      simp only [startOfCutRA]
      exact if_pos (show (RP).base.allowed () r from allowed)
  have dataEq : a i = candidateData (rows (Multi.lookup rows fallback r.publicInput)).protocol (rows (Multi.lookup rows fallback r.publicInput)).aw (rows (Multi.lookup rows fallback r.publicInput)).ae (Multi.scheduleFamily rows entry r.note) r.publicInput st := by
    rw [hidx]
    dsimp only [MsFinal.Candidates.dataAt]
    rw [startEq]
  have protoEq : (Ps i) = (rows (Multi.lookup rows fallback r.publicInput)).protocol := by
    rw [hidx]
    dsimp only [MsFinal.Candidates.protocolAt]
    rw [startEq]
  dsimp only at protoEq
  have pubEq : (a i).s.publicInput = r.publicInput := by rw [dataEq]; rfl
  have view : pubView (a i).s (a i).store =
      adapterView (fun _ => sourceVariant (rows (Multi.lookup rows fallback r.publicInput)).protocol (rows (Multi.lookup rows fallback r.publicInput)).aw (rows (Multi.lookup rows fallback r.publicInput)).ae ⟨(rows (Multi.lookup rows fallback r.publicInput)).witness,(rows (Multi.lookup rows fallback r.publicInput)).publicInput,(rows (Multi.lookup rows fallback r.publicInput)).wallet⟩) (fun x _ => (rows (Multi.lookup rows fallback r.publicInput)).ready x) (a i).s.publicInput st := by
    rw [dataEq]
    exact candidate_view (rows (Multi.lookup rows fallback r.publicInput)).protocol (rows (Multi.lookup rows fallback r.publicInput)).aw (rows (Multi.lookup rows fallback r.publicInput)).ae ⟨(rows (Multi.lookup rows fallback r.publicInput)).witness,(rows (Multi.lookup rows fallback r.publicInput)).publicInput,(rows (Multi.lookup rows fallback r.publicInput)).wallet⟩ (rows (Multi.lookup rows fallback r.publicInput)).ready (Multi.scheduleFamily rows entry r.note) r.publicInput st (side.familyReady r allowed)
  have anchorEq : h (addressIn a i (anchor57 (a i).s (a i).store)) = (extendTable (addressUnion a) outside h) r.publicInput.pubBytes := by
    calc h (addressIn a i (anchor57 (a i).s (a i).store))
        = (extendTable (addressUnion a) outside h) (addressIn a i (anchor57 (a i).s (a i).store)).val :=
          (extendTable_inside (addressUnion a) outside h _).symm
      _ = (extendTable (addressUnion a) outside h) (anchor57 (a i).s (a i).store).val := by
          have addressValue (b : ↥(AD57 (a i).s (a i).store)) :
              (addressIn a i b).val = b.val := by
            unfold PTOP.AspisPrivacyCertificate62.AdaptiveAspis.addressIn
            rfl
          rw [addressValue]
      _ = (extendTable (addressUnion a) outside h) (a i).s.publicInput.pubBytes := rfl
      _ = (extendTable (addressUnion a) outside h) r.publicInput.pubBytes := by rw [pubEq]
  have core := WireMulti.FullPub.kernel_joint_afterRA W Ps a RP env
    (fun _ => sourceVariant (rows (Multi.lookup rows fallback r.publicInput)).protocol (rows (Multi.lookup rows fallback r.publicInput)).aw (rows (Multi.lookup rows fallback r.publicInput)).ae ⟨(rows (Multi.lookup rows fallback r.publicInput)).witness,(rows (Multi.lookup rows fallback r.publicInput)).publicInput,(rows (Multi.lookup rows fallback r.publicInput)).wallet⟩) (fun x _ => (rows (Multi.lookup rows fallback r.publicInput)).ready x) serialize i σ
    ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes) outside Q1 Q2 k d0 ({d0 with oracle := extendTable (addressUnion a) outside h}) C () () r deliver next st ss j o test
    front rfl hres ra (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl pubEq.symm view rfl same agree qBudget
    (by rw [hidx]; exact cover) (by rw [pubEq, hidx]; exact afterWithin)
  dsimp only at core
  have hG : (fun o => G4 (rawDet a i) ob (h,o) = true) =
      (fun o => G4 (rawDet a i) ob ((fun q => ({d0 with oracle := extendTable (addressUnion a) outside h}).oracle q.val),o) = true) := by
    exact congrArg (fun H : AU a → State => fun o => G4 (rawDet a i) ob (H,o) = true) table.symm
  dsimp only
  unfold WireMulti.FullPub.adapterLaw at core
  dsimp only at core
  rw [protoEq] at core ⊢
  rw [anchorEq, hG, core]
  rw [ManySpend.FiniteLaw.mass_expectation, ManySpend.FiniteLaw.expectation_push]
  simp only [pubEq]


end ManySpend.MsFinal.Cut
end
