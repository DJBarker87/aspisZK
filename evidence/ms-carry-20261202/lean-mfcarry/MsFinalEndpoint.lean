import MsFinalEndpointRef
import WireMultiNativeReceipt
import WireMultiSimOverwrite
import ProgrammedJointAfter
import ProgrammedEmbeddedReadBudget

noncomputable section
open Classical
namespace ManySpend.MsFinal
open ManySpend.WireMulti
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

open HonestCall HonestCall.Rev2 ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open PTOP.AspisPrivacyCertificate62
variable (W : ManySpend.WireMulti.OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)

variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (rel : MsFinal.RelSpec rows entry)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : W.Wire → List Bytes)
local notation "Wire" => W.Wire
set_option hygiene false in
local notation "RP" => MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed
open ManySpend.LocalReservation HonestCall.RevPublic


/-- Actual native wire reply binds the full endpoint to the unpatched after
program. The prefix is all-real and the later continuation all-simulated. -/
theorem endpoint_real_after (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (WireMulti.Seed rows))
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (mode : Nat → World) (k : Nat)
    (isReal : mode k = .real)
    (before : ∀ i, i < k → mode i = .real)
    (after : ∀ i, k < i → mode i = .simulated)
    (r : Request) (deliver : Bool)
    (next : Option (Reply Wire) → Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((CampaignSplice.seek RP env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty).result =
        .selected () r deliver next st ss k j o)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (MultiKeys.batch (WireMulti.protocols rows) mode)
      (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) k d
      (entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal))
    (good : ¬ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal))
    (allowed : @decide ((RP).base.allowed () r) ((RP).base.allowedDecidable () r) = true)
    (test : (Bool × List (Seen AspisRR.Public Request Wire Bytes State Unit)) → Bool) :
    let front := (CampaignSplice.seek RP env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
    let nativeReply := ((HonestCall.lift (Public := AspisRR.Public) (Request := Request)
      (Publication := Wire) (Ctx := Unit) (.code k)
      (nativeAt W rows fallback serialize k r r.publicInput (Multi.scheduleFamily rows entry r.note) (d.samplerCoins k).realCoins st (d.codeCoins k))).run d.oracle).1.1
    ManySpend.TraceFold.evalProgram d.oracle
      (CutObserver.after RP env d (fun _ reply => reply) test nativeReply front) =
      test (pobservation (HonestCall.RevPublic.canonicalExecution RP env mode () C d)) := by
  intro front nativeReply
  have frontPatches : front.final.patches = [] := OracleRelation.seek_patches RP env d k d.oracle C ()
    initial simInitial 0 0 0 OracleState.empty
  have baseTable : effective front.final.patches d.oracle = d.oracle := by
    funext q; simp only [frontPatches,effective,findPatch]
  have embedRun := runFrom_embed_effective d.oracle
    (checkedCall (RP).base .real d k () r st ss) front.final
  have callEq : pcheckedCall RP (mode k) d k () r st ss =
      embed (checkedCall (RP).base .real d k () r st ss) := by
    rw [isReal]; rfl
  have replyMatch : (if (RP).base.allowed () r then nativeReply else none) =
      ((pcheckedCall RP (mode k) d k () r st ss).runFrom d.oracle front.final).result.1 := by
    rw [callEq,embedRun.1,baseTable,if_pos (of_decide_eq_true allowed)]
    simp only [checkedCall,Trace.run]
    split
    · simp only [Trace.run,run_bind]
      have hpc : phaseCall ((RP).base.honest ()) =
          phaseCall ((WireMulti.provider W rows fallback entry side initial simInitial cost charges serialize exposed).base.honest ()) := rfl
      rw [show d.family = () from Subsingleton.elim _ _, hpc, native_phase_trace]
      simp only [Trace.run]
      rfl
    · rename_i h
      exact absurd allowed h
  have core := endpoint_after W rows fallback entry side rel initial simInitial cost charges serialize exposed env d C mode k
    before after r deliver next st ss j o reached off good (fun _ reply => reply) nativeReply test replyMatch
  dsimp only at core
  have eff : effective ((pcheckedCall RP (mode k) d k () r st ss).runFrom d.oracle
      front.final).final.patches d.oracle = d.oracle := by
    rw [callEq,embedRun.2.2]; exact baseTable
  rw [eff] at core
  exact core


/-- Actual simulator reply and replay bind the complete endpoint to the joint
reply/patch after program. No hidden-store equality is asserted. -/
theorem endpoint_sim_joint_after (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (WireMulti.Seed rows))
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (mode : Nat → World) (k : Nat)
    (sim : mode k = .simulated)
    (before : ∀ i, i < k → mode i = .real)
    (after : ∀ i, k < i → mode i = .simulated)
    (r : Request) (deliver : Bool)
    (next : Option (Reply Wire) → Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (st ss : WalletStore) (j o : Nat)
    (reached : ((CampaignSplice.seek RP env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty).result =
        .selected () r deliver next st ss k j o)
    (off : ¬ HonestCall.RevPublic.KeyClash
      (MultiKeys.batch (WireMulti.protocols rows) mode)
      (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) k d
      (entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal))
    (good : ¬ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal))
    (allowed : @decide ((RP).base.allowed () r) ((RP).base.allowedDecidable () r) = true)
    (test : (Bool × List (Seen AspisRR.Public Request Wire Bytes State Unit)) → Bool) :
    let front := (CampaignSplice.seek RP env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
    let z := adapterAt W rows fallback serialize r.publicInput ss (d.simSamplerCoins k) (d.oracle r.publicInput.pubBytes)
    CutObserver.jointAfter RP env d test front
      (fun q => q = r.publicInput.pubBytes) d.oracle z.1 =
      test (pobservation (HonestCall.RevPublic.canonicalExecution RP env mode () C d)) := by
  let front := (CampaignSplice.seek RP env (fun _ => .real) k d C ()
    initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
  have frontEq := CampaignSplice.seek_congr RP env mode (fun _ => .real) k d before C ()
    initial simInitial 0 0 0 (Nat.zero_le k)
  have reachedMode : ((CampaignSplice.seek RP env mode k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty).result =
        .selected () r deliver next st ss k j o := by rw [frontEq]; exact reached
  have localGood : ¬ ProgrammingBad k (auxOf ((HonestCall.RevPublic.coalesce
      (pcheckedCall RP .simulated d k () r st ss)).runFrom d.oracle front.final).journal) := by
    intro bad
    apply good
    apply CanonicalLocalization.programming_mono k _ _ ?_ bad
    have included := CanonicalLocalization.selected_aux_in_endpoint RP env mode k d C () ()
      r deliver next st ss j o reachedMode
    change ∀ e ∈ auxOf ((HonestCall.RevPublic.coalesce (pcheckedCall RP (mode k) d k () r st ss)).runFrom
      d.oracle ((CampaignSplice.seek RP env mode k d C () initial simInitial 0 0 0).runFrom
      d.oracle OracleState.empty).final).journal, _ at included
    rw [frontEq,sim] at included
    exact included
  have empty : front.final.patches = [] := OracleRelation.seek_patches RP env d k d.oracle C ()
    initial simInitial 0 0 0 OracleState.empty
  have baseTable : effective front.final.patches d.oracle = d.oracle := by
    funext q; simp only [empty,effective,findPatch]
  have binding := checked_sim_binding W rows fallback entry side initial simInitial cost charges serialize exposed d k r st ss
    d.oracle front.final allowed localGood
  dsimp only at binding
  rw [baseTable] at binding
  let z := adapterAt W rows fallback serialize r.publicInput ss (d.simSamplerCoins k) (d.oracle r.publicInput.pubBytes)
  have matchReply : (if (RP).base.allowed () r then z.1.1 else none) =
      ((pcheckedCall RP (mode k) d k () r st ss).runFrom d.oracle front.final).result.1 := by
    rw [if_pos (of_decide_eq_true allowed),sim]
    exact binding.1.symm
  have core := endpoint_after W rows fallback entry side rel initial simInitial cost charges serialize exposed env d C mode k
    before after r deliver next st ss j o reached off good (fun _ reply => reply) z.1.1 test matchReply
  dsimp only at core ⊢
  have hps : pcheckedCall RP .simulated d k () r st ss =
      pcheckedCall (WireMulti.provider W rows fallback entry side initial simInitial cost charges serialize exposed)
        .simulated d k () r st ss := rfl
  rw [sim, hps, binding.2] at core
  exact core


end ManySpend.MsFinal
end
