import MsFinalSuffixStore
import ProgrammedSuffixInclusion
import ProgrammedEndpointOracle
import ProgrammedEndpointSeen
import ProgrammedAfterEndpoint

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

/-- Actual endpoint continuation versus the observer reference: pre-call
stores and oracle state, with the selected installed patches in the base table.
Only the existing endpoint KeyClash and ProgrammingBad are excluded. -/
theorem endpoint_reference (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (WireMulti.Seed rows))
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (mode : Nat → World) (k : Nat)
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
    (good : ¬ ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)) :
    let front := (CampaignSplice.seek RP env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
    let call := (pcheckedCall RP (mode k) d k () r st ss).runFrom d.oracle front.final
    let tail := next (if deliver then some call.result.1 else none)
    let actual := (pscheduled RP env (fun _ => .simulated) d tail () call.result.2.1 call.result.2.2
      (k+1) j o).runFrom d.oracle call.final
    let reference := (pscheduled RP env (fun _ => .simulated) d tail () st ss
      (k+1) j o).runFrom (effective call.final.patches d.oracle) front.final
    actual.result.1 = reference.result.1 ∧ entries actual.journal = entries reference.journal := by
  let front := (CampaignSplice.seek RP env (fun _ => .real) k d C ()
    initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
  let call := (pcheckedCall RP (mode k) d k () r st ss).runFrom d.oracle front.final
  let tail := next (if deliver then some call.result.1 else none)
  have horacle := OracleRelation.endpoint_oracle_transport RP env mode k before after d C () ()
    r deliver next st ss j o reached good
  have hstore := suffix_same_at W rows fallback entry side rel initial simInitial cost charges serialize exposed env d mode k after
    _ off tail call.result.2.1 st call.result.2.2 ss (k+1) j o
    (effective call.final.patches d.oracle) front.final (by omega)
    (checked_frame W rows fallback entry side rel initial simInitial cost charges serialize exposed mode d k r st ss d.oracle front.final)
    (by
      intro e he
      apply CampaignSplice.suffix_entries_in_canonical RP env mode k before after d C () ()
        r deliver next st ss j o reached e
      rw [horacle.2]
      exact he)
  exact ⟨(congrArg Prod.fst horacle.1).trans hstore.1,
    horacle.2.trans (congrArg entries hstore.2.1)⟩


/-- Exact full-observation after-program binding at a reached cut, under
the actual endpoint KeyClash/ProgrammingBad conditions. The base oracle is the
selected call's installed table; identifying its law with G4 remains separate. -/
theorem endpoint_after {Pi : Type} (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (WireMulti.Seed rows))
    (d : Draw Unit Bytes State (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (mode : Nat → World) (k : Nat)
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
    (replyOf : Request → Pi → Reply Wire) (obs : Pi)
    (test : (Bool × List (Seen AspisRR.Public Request Wire Bytes State Unit)) → Bool)
    (replyMatch : (if (RP).base.allowed () r then replyOf r obs else none) =
      ((pcheckedCall RP (mode k) d k () r st ss).runFrom d.oracle
        ((CampaignSplice.seek RP env (fun _ => .real) k d C () initial simInitial 0 0 0).runFrom
          d.oracle OracleState.empty).final).result.1) :
    let front := (CampaignSplice.seek RP env (fun _ => .real) k d C ()
      initial simInitial 0 0 0).runFrom d.oracle OracleState.empty
    let call := (pcheckedCall RP (mode k) d k () r st ss).runFrom d.oracle front.final
    ManySpend.TraceFold.evalProgram (effective call.final.patches d.oracle)
      (CutObserver.after RP env d replyOf test obs front) =
      test (pobservation (HonestCall.RevPublic.canonicalExecution RP env mode () C d)) := by
  have observed := CallSeen.endpoint_visible RP env mode k before after d C () ()
    r deliver next st ss j o reached
  have coupled := endpoint_reference W rows fallback entry side rel initial simInitial cost charges serialize exposed env d C mode k
    before after r deliver next st ss j o reached off good
  have hi : (RP).base.initial = initial := rfl
  have hs : (RP).base.simInitial = simInitial := rfl
  dsimp only at observed coupled
  rw [hi,hs] at observed
  dsimp only
  rw [CutObserver.after_selected RP env d replyOf test obs _ () r deliver next st ss k j o
    _ _ reached replyMatch,observed]
  apply congrArg test
  have equalityBinding : (fun a b : Bytes => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq Bytes) :=
    Subsingleton.elim _ _
  rw [equalityBinding]
  rw [← coupled.1,← coupled.2]


end ManySpend.MsFinal
end
