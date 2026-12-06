import MsFinalEndpoint
import MsFinalPrefixStore
import MsFinalCutTrivial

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

/-- Simulated hybrid at a reached-and-allowed table: the observation bit is the
joint continuation of the actual adapter draw at the selected simulator coins
and public tape, evaluated with the reference draw's (identical) continuation. -/
theorem sim_point (h : AU a → State) (s : Seed)
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (hres : (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o)
    (allowed : Allowed (Multi.schedulePolicy rows entry) r)
    (offS : ¬ HonestCall.RevPublic.KeyClash
      (MultiKeys.batch (WireMulti.protocols rows) (cutoff kF.val))
      (MultiKeys.initial (WireMulti.protocols rows) initial simInitial)
      kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h))).journal))
    (goodS : ¬ ProgrammingBad kF.val
      (auxOf (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h))).journal)) :
    test (pobservation (pscheduledExecution RP env (cutoff kF.val) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)))) =
      CutObserver.jointAfter RP env (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other (extendTable (addressUnion a) outside h)) test (evalProgram (extendTable (addressUnion a) outside h) p)
        (fun q => q = r.publicInput.pubBytes) (extendTable (addressUnion a) outside h)
        (WireMulti.adapterAt W rows fallback serialize r.publicInput ss s ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)).1 := by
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
  have reached : ((seek RP env (fun _ => .real) kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
      (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle OracleState.empty).result = .selected () r deliver next st ss kF.val j o := by
    rw [show (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle = (extendTable (addressUnion a) outside h) from rfl, evalD]; exact hres
  have core := MsFinal.endpoint_sim_joint_after W rows fallback entry side rel initial simInitial cost charges serialize exposed env (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C (cutoff kF.val) kF.val
    (by simp [cutoff]) (fun i hi => by simp [cutoff]; omega) (fun i hi => by simp [cutoff]; omega)
    r deliver next st ss j o reached offS goodS (decide_eq_true allowed) test
  dsimp only at core
  rw [MultiCampaign.cut_selected_sim (WireMulti.protocols rows) n rest other kF s (extendTable (addressUnion a) outside h), show (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle = (extendTable (addressUnion a) outside h) from rfl, evalD,
    HonestCall.RevPublic.canonical_observation] at core
  rw [← core]
  unfold CutObserver.jointAfter
  rw [CutObserver.after_draw_congr RP env (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other (extendTable (addressUnion a) outside h)) kF.val
    (MultiCampaign.cut_sim_later (WireMulti.protocols rows) n rest other kF s (extendTable (addressUnion a) outside h))
    (MultiCampaign.cut_code_later (WireMulti.protocols rows) n rest other kF s (extendTable (addressUnion a) outside h))
    (MultiCampaign.cut_own (WireMulti.protocols rows) n rest other kF s (extendTable (addressUnion a) outside h)) rfl _ test _ _ () r deliver next st ss j o hres]

/-- A failure of the selected-coordinate store relation at the selected
simulator coins is the simulated hybrid's KeyClash, for every tape. -/
theorem same_bad (h : AU a → State) (s : Seed)
    (r : ManySpend.Request) (deliver : Bool)
    (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (hres : (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o)
    (allowed : Allowed (Multi.schedulePolicy rows entry) r)
    (notSame : ¬ ManySpend.LocalReservation.SameAt (SelectedKeys s.simCoins) st.nonces ss.nonces) :
    HonestCall.RevPublic.KeyClash
      (MultiKeys.batch (WireMulti.protocols rows) (cutoff kF.val))
      (MultiKeys.initial (WireMulti.protocols rows) initial simInitial)
      kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) (entries (HonestCall.RevPublic.canonicalExecution RP env (cutoff kF.val) () C (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h))).journal) := by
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
  have reached : ((seek RP env (fun _ => .real) kF.val (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C () initial simInitial 0 0 0).runFrom
      (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle OracleState.empty).result = .selected () r deliver next st ss kF.val j o := by
    rw [show (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)).oracle = (extendTable (addressUnion a) outside h) from rfl, evalD]; exact hres
  by_contra off
  have same := MsFinal.endpoint_prefix_same_at W rows fallback entry side rel initial simInitial cost charges serialize exposed env (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest (replaceSeed other kF s) (extendTable (addressUnion a) outside h)) C kF.val r deliver next st ss j o reached
    (cutoff kF.val) (fun i hi => by simp [cutoff]; omega) off
  simp only [MultiKeys.coins, show cutoff kF.val kF.val = .simulated by simp [cutoff],
    MultiCampaign.cut_selected_sim (WireMulti.protocols rows) n rest other kF s (extendTable (addressUnion a) outside h)] at same
  exact notSame same


end ManySpend.MsFinal.Cut
end
