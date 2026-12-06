import MsFinalProgCore

noncomputable section
open Classical
namespace ManySpend.MsFinal.Prog
open ManySpend.MsFinal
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
set_option hygiene false in
local notation "Wire" => W.Wire
set_option hygiene false in
local notation "RP" => MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed

open ManySpend.FiniteLaw ManySpend.CampaignSplice HonestCall.RevPublic
open ManySpend2.AspisPublication (PublicShape)
set_option hygiene false in
local notation "Ps" => WireMulti.protocols rows
set_option hygiene false in
local notation "WLaw" => PublicCampaign.walletLaw mu nu side.keys
set_option hygiene false in
local notation "epsP" => ManySpend.SimFresh.epsPProved
set_option hygiene false in
local notation "epsC" => ManySpend.SimCons.epsCProved


set_option hygiene false in
local notation "Seed" => WireMulti.Seed rows
set_option hygiene false in
local notation "DP" => WireMulti.Prog.patches W rows fallback serialize

/-- Actual local dropped-installation event, with the public statement selecting
its own tape from the common dependent seed. -/
def DropCore (j : Nat)
    (fr : PRun AspisRR.Public Request Wire Bytes State Unit
      (Cut AspisRR.Public (Witness F) Request Wire Bytes State Unit WalletStore WalletStore))
    (H : Bytes → State) (sc : Seed) : Prop :=
  ∃ (r : Request) (dl : Bool)
    (nx : Option (Reply Wire) → Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (st ss : WalletStore) (j' o : Nat),
    fr.result = .selected () r dl nx st ss j j' o ∧ Allowed (Multi.schedulePolicy rows entry) r ∧
    ((∃ z ∈ DP r.publicInput ss sc (effective fr.final.patches H r.publicInput.pubBytes),
      z.1 ∈ ManySpend.ProgBad.footprint
        ({fr.final with reads := (r.publicInput.pubBytes,Origin.simulator j .code) :: fr.final.reads} : OracleState Bytes State)) ∨
      ManySpend.ProgBad.Incons (DP r.publicInput ss sc (effective fr.final.patches H r.publicInput.pubBytes)))

set_option hygiene false in
local notation "DC" => DropCore W rows fallback entry serialize

/-- Fixed-prefix expectation; uses the publicly selected row marginal. -/
theorem core_expect (T : ℚ) (j : Nat)
    (fr : PRun AspisRR.Public Request Wire Bytes State Unit
      (Cut AspisRR.Public (Witness F) Request Wire Bytes State Unit WalletStore WalletStore))
    (H : Bytes → State)
    (foot : ((ManySpend.ProgBad.footprint fr.final).length : ℚ) + 1 ≤ T) :
    expectation (Multi.tableSeedLaw Ps WLaw) (fun sc => PTOP.T1AssemblyPivot.indicator (DC j fr H sc)) ≤
      T * epsP + epsC := by
  have hP0 := ManySpend.SimFresh.epsPProved_nonneg
  have hC0 := ManySpend.SimCons.epsCProved_nonneg
  have hT : (0 : ℚ) ≤ T := le_trans (by positivity) foot
  cases hr : fr.result with
  | finished z =>
    have zero : ∀ sc, PTOP.T1AssemblyPivot.indicator (DC j fr H sc) = 0 := by
      intro sc
      unfold PTOP.T1AssemblyPivot.indicator
      rw [if_neg]
      rintro ⟨r,dl,nx,st,ss,j',o,h,_⟩
      rw [hr] at h
      cases h
    simp only [zero,expectation_const]
    exact add_nonneg (mul_nonneg hT hP0) hC0
  | selected c' r dl nx st ss i j' o =>
    let pts := fun sc : Seed => DP r.publicInput ss sc (effective fr.final.patches H r.publicInput.pubBytes)
    let R := ManySpend.ProgBad.footprint
      ({fr.final with reads := (r.publicInput.pubBytes,Origin.simulator j .code) :: fr.final.reads} : OracleState Bytes State)
    have pt : ∀ sc, PTOP.T1AssemblyPivot.indicator (DC j fr H sc) ≤
        PTOP.T1AssemblyPivot.indicator (∃ z ∈ pts sc, z.1 ∈ R) +
        PTOP.T1AssemblyPivot.indicator (ManySpend.ProgBad.Incons (pts sc)) := by
      intro sc
      apply PublicCampaign.indicator_le_or
      rintro ⟨r',dl',nx',st',ss',j'',o',h,_,hcase⟩
      rw [hr] at h
      cases h
      exact hcase
    have hR : (R.length : ℚ) = ((ManySpend.ProgBad.footprint fr.final).length : ℚ) + 1 := by
      simp only [R,ManySpend.ProgBad.footprint,List.length_append,List.length_map,List.length_cons]
      push_cast
      ring
    calc _ ≤ expectation (Multi.tableSeedLaw Ps WLaw) (fun sc =>
        PTOP.T1AssemblyPivot.indicator (∃ z ∈ pts sc,z.1 ∈ R) +
        PTOP.T1AssemblyPivot.indicator (ManySpend.ProgBad.Incons (pts sc))) := expectation_mono _ _ _ pt
      _ = expectation (Multi.tableSeedLaw Ps WLaw) (fun sc => PTOP.T1AssemblyPivot.indicator (∃ z ∈ pts sc,z.1 ∈ R)) +
        expectation (Multi.tableSeedLaw Ps WLaw) (fun sc => PTOP.T1AssemblyPivot.indicator (ManySpend.ProgBad.Incons (pts sc))) := expectation_add _ _ _
      _ ≤ R.length * epsP + epsC := add_le_add
        (WireMulti.Prog.patches_fresh W rows fallback entry side serialize r.publicInput ss _ R)
        (WireMulti.Prog.patches_consistent W rows fallback entry side serialize r.publicInput ss _)
      _ ≤ T * epsP + epsC := by rw [hR]; nlinarith

/-- Actual adapter installation failure is a prior footprint hit or an
inconsistent replay list, with no event assumed at campaign level. -/
theorem simPhase_drop (i : Nat) (r : Request) (x : AspisRR.Public) (st : WalletStore)
    (sc cc : Seed) (H : Bytes → State) (s : OracleState Bytes State)
    (q : Bytes) (a : State) (out : PatchOutcome)
    (hm : Aux.patch i q a out ∈ auxOf ((coalesce (simPhaseCall RP i () r x st sc cc)).runFrom H s).journal)
    (hne : out ≠ .installed) :
    (∃ z ∈ DP x st sc (effective s.patches H x.pubBytes), z.1 ∈ ManySpend.ProgBad.footprint
      ({s with reads := (x.pubBytes,Origin.simulator i .code) :: s.reads} : OracleState Bytes State)) ∨
    ManySpend.ProgBad.Incons (DP x st sc (effective s.patches H x.pubBytes)) := by
  have hsp : simPhaseCall RP i () r x st sc cc =
      simPhaseCall (WireMulti.provider W rows fallback entry side initial simInitial cost charges serialize exposed)
        i () r x st sc cc := rfl
  rw [hsp, WireMulti.simPhase_trace] at hm
  cases hp : findPatch s.patches x.pubBytes with
  | none =>
    simp only [coalesce,PTrace.runFrom,auxOf,hp,aux_append,aux_map_inr,List.nil_append,List.append_nil] at hm
    exact ManySpend.ProgBad.install_drop_cases i _ _ q a out hm hne
  | some p =>
    simp only [coalesce,PTrace.runFrom,auxOf,hp,aux_append,aux_map_inr,List.singleton_append,
      List.append_nil,List.mem_cons,reduceCtorEq,false_or] at hm
    exact ManySpend.ProgBad.install_drop_cases i _ _ q a out hm hne

variable (env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit Seed)
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)

def front (mode : Nat → World) (j : Nat) (d : Draw Unit Bytes State Seed) :=
  (seek RP env mode j d C () initial simInitial 0 0 0).runFrom d.oracle OracleState.empty

set_option hygiene false in
local notation "FR" => front W rows fallback entry side rel initial simInitial cost charges serialize exposed env C

/-- Every dropped patch, for any schedule, belongs to one logged call. -/
theorem drop_any (mode : Nat → World) (d : Draw Unit Bytes State Seed)
    (bad : ∃ k, DroppedPatch k (auxOf (canonicalExecution RP env mode () C d).journal)) :
    ∃ j, (∃ r x, Entry.event (.request j r x) ∈ entries (canonicalExecution RP env mode () C d).journal) ∧
      DC j (FR mode j d) d.oracle (d.simSamplerCoins j) := by
  obtain ⟨k,owner,q,a,out,hm,hne,_⟩ := bad
  obtain ⟨c',r,dl,nx,st,ss,j,o,hsel,hpart⟩ := ManySpend.ProgBad.patch_localize RP env mode d C () owner q a out hm
  obtain ⟨_,hal,hphase⟩ := ManySpend.ProgBad.checked_patch RP _ d owner c' r st ss _ _ owner q a out hpart
  cases c'
  have hd := simPhase_drop W rows fallback entry side rel initial simInitial cost charges serialize exposed owner r r.publicInput ss
    (d.simSamplerCoins owner) (d.simCodeCoins owner) d.oracle _ q a out hphase hne
  exact ⟨owner,⟨r,_,ManySpend.ProgBad.selected_request_entry RP env mode owner d C () () r dl nx st ss j o hsel⟩,
    r,dl,nx,st,ss,j,o,hsel,hal,hd⟩

end ManySpend.MsFinal.Prog
end
