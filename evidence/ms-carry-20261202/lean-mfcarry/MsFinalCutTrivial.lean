import MsFinalCutKernel
import WireMultiCarrier
import PublicKernelBounds
import ProgrammedTrivialObservation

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
    (n : Nat) (rest : MultiCampaign.Rest (WireMulti.protocols rows))
    (other : Fin n → Seed) (kF : Fin n)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
set_option hygiene false in
local notation "d0" => MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside
set_option hygiene false in
local notation "p" => prefixProgram RP env kF.val d0 C ()
set_option hygiene false in
local notation "start" => startRA RP env kF.val d0 C () (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback)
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
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test

/-- A table that is not reached-and-allowed: identical hybrids, and both
analytic values vanish. -/
theorem nonra_point (h : AU a → State)
    (notRA : CutObserver.RA RP (evalProgram (extendTable (addressUnion a) outside h) p) = false)
    (prefixBudget : readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1) :
    (∀ s, pscheduledExecution RP env (cutoff (kF.val+1)) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) =
      pscheduledExecution RP env (cutoff kF.val) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h))) ∧
    (∀ c, nativeRaw a (MultiFullPublication.encode Ps a) (select p) ob h c = false) ∧
    (∀ σ, let i := stmtOf (select p) ob h
      publicKernel (Ps i) (MultiFullPublication.encode Ps a) (pubView (a i).s (a i).store) σ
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
    have samePrefix : prefixProgram RP env kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () = p :=
      WireMulti.Campaign.prefixProgram_independent (WireMulti.protocols rows) RP env n rest other kF s C (extendTable (addressUnion a) outside h)
    have evalD : (seek RP env (fun _ => .real) kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
        (extendTable (addressUnion a) outside h) OracleState.empty = evalProgram (extendTable (addressUnion a) outside h) p := by
      have e1 : evalProgram (extendTable (addressUnion a) outside h) (prefixProgram RP env kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C ()) =
          (seek RP env (fun _ => .real) kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
            (extendTable (addressUnion a) outside h) OracleState.empty := by
        unfold prefixProgram
        convert fold_run (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial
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


end ManySpend.MsFinal.Cut
end
