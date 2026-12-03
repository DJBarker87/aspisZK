import MultiCutNative
import MultiEndpoint
import MultiDraws

noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
namespace ManySpend.MultiCut
open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
local notation "Wire" => ManySpend2.AspisPublication.Publication
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}
variable {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)
set_option hygiene false in
local notation "RP" => MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
set_option hygiene false in
local notation "Seed" => MultiTable.Seed rows
variable (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit Seed)
    (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (other : Fin n → Seed) (kF : Fin n)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
set_option hygiene false in
local notation "d0" => MultiCampaign.drawOracle (MultiTable.protocols rows) n rest other rest.outside
set_option hygiene false in
local notation "p" => prefixProgram RP env kF.val d0 C ()
set_option hygiene false in
local notation "start" => startRA RP env kF.val d0 C () (Multi.scheduleFamily rows entry) (MultiCandidates.fallbackStart rows fallback)
set_option hygiene false in
local notation "a" => fun i : Candidate p => MultiCandidates.dataAt rows fallback (start i)
set_option hygiene false in
local notation "Ps" => fun i : Candidate p => MultiCandidates.protocolAt rows fallback (start i)
set_option hygiene false in
local notation "aws" => fun i : Candidate p => (rows (Multi.lookup rows fallback (start i).publicInput)).aw
set_option hygiene false in
local notation "aes" => fun i : Candidate p => (rows (Multi.lookup rows fallback (start i).publicInput)).ae
variable (outside : Bytes → State) (Q1 Q2 : Nat)
    (test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => MultiFullPublication.reply Ps a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test

/-- Real hybrid at a reached-and-allowed table: the actual observation bit is
the analytic native value at the actual real coins, off the real hybrid's
KeyClash and ProgrammingBad. -/
theorem real_point (h : AU a → State) (s : Seed)
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (hres : (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o)
    (allowed : Allowed (Multi.schedulePolicy rows entry) r)
    (offR : ¬ HonestCall.RevPublic.KeyClash
      (MultiKeys.batch (MultiTable.protocols rows) (cutoff (kF.val+1)))
      (MultiKeys.initial (MultiTable.protocols rows) initial simInitial)
      kF.val (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff (kF.val+1)) () C (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h))).journal))
    (goodR : ¬ ProgrammingBad kF.val
      (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff (kF.val+1)) () C (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h))).journal))
    (prefixBudget : readsFrom (entries (evalProgram (extendTable (addressUnion a) outside h) p).journal) (fun _ => true) ≤ Q1)
    (afterWithin : ∀ obs, queries (extendTable (addressUnion a) outside h)
      (CutObserver.after RP env d0 replyOf test obs (evalProgram (extendTable (addressUnion a) outside h) p)) ≤ Q2) :
    nativeRaw a (MultiFullPublication.encode Ps a) (select p) ob h s.realCoins =
      test (pobservation (pscheduledExecution RP env (cutoff (kF.val+1)) () C (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)))) := by
  have samePrefix : prefixProgram RP env kF.val (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () = p :=
    MultiCampaign.prefixProgram_independent (MultiTable.protocols rows) RP env n rest other kF s C (extendTable (addressUnion a) outside h)
  have evalD : (seek RP env (fun _ => .real) kF.val (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
      (extendTable (addressUnion a) outside h) OracleState.empty = evalProgram (extendTable (addressUnion a) outside h) p := by
    have e1 : evalProgram (extendTable (addressUnion a) outside h) (prefixProgram RP env kF.val (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C ()) =
        (seek RP env (fun _ => .real) kF.val (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
          (extendTable (addressUnion a) outside h) OracleState.empty := by
      unfold prefixProgram
      convert fold_run (extendTable (addressUnion a) outside h) (seek RP env (fun _ => .real) kF.val (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial
        0 0 0) OracleState.empty using 4 <;> first | rfl | exact Subsingleton.elim _ _
    rw [← e1]
    exact congrArg (evalProgram (extendTable (addressUnion a) outside h)) samePrefix
  have reached : ((seek RP env (fun _ => .real) kF.val (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
      (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle OracleState.empty).result = .selected () r deliver next st ss kF.val j o := by
    rw [show (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle = (extendTable (addressUnion a) outside h) from rfl, evalD]; exact hres
  have agree : ∀ q, q ∉ addressUnion a → outside q = (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle q := by
    intro q hq
    show outside q = extendTable (addressUnion a) outside h q
    simp only [extendTable, dif_neg hq]
  have table : (fun q : AU a => (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle q.val) = h := by
    funext q
    exact extendTable_inside (addressUnion a) outside h q
  have nat := selected_native_joint rows fallback entry side initial simInitial cost charges serialize exposed env kF.val d0 C outside Q1 Q2 test
    (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) s.realCoins samePrefix
    (MultiCampaign.cut_sim_later (MultiTable.protocols rows) n rest other kF s (extendTable (addressUnion a) outside h))
    (MultiCampaign.cut_code_later (MultiTable.protocols rows) n rest other kF s (extendTable (addressUnion a) outside h))
    (MultiCampaign.cut_own (MultiTable.protocols rows) n rest other kF s (extendTable (addressUnion a) outside h))
    r deliver next st ss j o reached allowed agree
    (by rw [show (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle = (extendTable (addressUnion a) outside h) from rfl, evalD]; exact prefixBudget)
    afterWithin
  rw [table] at nat
  have real := MultiTable.endpoint_real_after rows fallback entry side initial simInitial cost charges serialize exposed env (MultiCampaign.drawOracle (MultiTable.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C (cutoff (kF.val+1)) kF.val
    (by simp [cutoff]) (fun i hi => by simp [cutoff]; omega) (fun i hi => by simp [cutoff]; omega)
    r deliver next st ss j o reached offR goodR (decide_eq_true allowed) test
  dsimp only at real
  rw [MultiCampaign.cut_selected_real (MultiTable.protocols rows) n rest other kF s (extendTable (addressUnion a) outside h)] at real
  rw [nat, real, HonestCall.RevPublic.canonical_observation]


end ManySpend.MultiCut
end
#print axioms ManySpend.MultiCut.real_point
