import MultiOneCall
import MultiKeyCharge
import ManyPaymentBoundNamed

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
open PTOP.AspisPrivacyCertificate55fP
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
variable (Q1 Q2 : Nat)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => MultiFullPublication.reply Ps a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test


set_option hygiene false in
local notation "L" => campaignLaw rows fallback entry side initial simInitial cost charges serialize exposed env n rest C (PublicCampaign.walletLaw mu nu side.keys)

def keyEvent (mode : Nat → World) (k : Nat) (d : Draw Unit Bytes State Seed) : Prop :=
  HonestCall.RevPublic.KeyClash (MultiKeys.batch (MultiTable.protocols rows) mode)
    (MultiKeys.initial (MultiTable.protocols rows) initial simInitial) k d
    (entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)

def programmingEvent (mode : Nat → World) (k : Nat) (d : Draw Unit Bytes State Seed) : Prop :=
  ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)

set_option hygiene false in
local notation "ke" => keyEvent rows fallback entry side initial simInitial cost charges serialize exposed env C
set_option hygiene false in
local notation "pe" => programmingEvent rows fallback entry side initial simInitial cost charges serialize exposed env C

def programmingCharge (k : Nat) : ℚ :=
  (L).mass (pe (cutoff (k+1)) k) + 2 * (L).mass (pe (cutoff k) k)

def exceptionCharge (k : Nat) : ℚ :=
  (L).mass (fun d => ke (cutoff (k+1)) k d ∨ pe (cutoff (k+1)) k d) +
    2 * (L).mass (fun d => ke (cutoff k) k d ∨ pe (cutoff k) k d)

set_option hygiene false in
local notation "kc" => ManySpend.Arithmetic.keyTerm n PTOP.CallLawPivot.K
  (initial.nonces.length + simInitial.nonces.length)
set_option hygiene false in
local notation "pc" => programmingCharge rows fallback entry side initial simInitial cost charges serialize exposed env n rest C
set_option hygiene false in
local notation "ec" => exceptionCharge rows fallback entry side initial simInitial cost charges serialize exposed env n rest C

/-- The common-law coordinate key charge, including both initial stores. -/
theorem campaign_key_bound
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (k : Nat) (hk : k < n) (mode : Nat → World) :
    (L).mass (ke mode k) ≤ kc := by
  have core := MultiCampaign.key_union_bound (MultiTable.protocols rows)
    (MultiCampaign.commonCarrier (MultiTable.protocols rows) RP env n rest
      (PublicCampaign.walletLaw mu nu side.keys) (candU rows fallback entry side initial simInitial cost charges serialize exposed env n rest C) C)
    n rest mu nu side.keys ⟨k,hk⟩ (fun _ => mode)
    initial simInitial (fun _ d => entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)
    (fun _ d j r x h => logHorizon mode d j r x h)
  refine le_trans ?_ core
  apply HonestCall.RevPublic.mass_mono
  intro d h
  exact ⟨0,h⟩

/-- Exact unrounded sum before bounding programming failure. -/
def keysBound (calls : Nat) : ℚ :=
  calls * (ManySpend.Arithmetic.oneLoss (Q1 : ℚ) (Q2 : ℚ) + 8*epsChk) +
    3 * calls * kc + sumCalls pc calls

/-- Distinct-statement campaign privacy with genuine one-call discharge and
key charge; only ProgrammingBad masses remain in this intermediate bound. -/
theorem privacy_keys
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (app : Applicability rows fallback entry side initial simInitial cost charges serialize exposed env n rest C Q1 Q2)
    (b : Budget) (horizon : b.calls ≤ n)
    (budget : CampaignBudget (RP).base env () L b .real C)
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    distributionDistance
      ((L).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((L).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      keysBound rows fallback entry side initial simInitial cost charges serialize exposed env n rest C Q1 Q2 b.calls := by
  have one := schedule_oneCall rows fallback entry side initial simInitial cost charges serialize exposed env n rest C Q1 Q2 distinct app
  have composed := MultiTable.many_schedule_charge rows fallback entry side initial simInitial cost charges
    serialize exposed env L _ ec C n one b horizon budget test
  have termwise : ∀ k, k < b.calls → ec k ≤ pc k + 3 * kc := by
    intro k hk
    have hkn : k < n := Nat.lt_of_lt_of_le hk horizon
    have u1 := HonestCall.RevPublic.mass_union L (ke (cutoff (k+1)) k) (pe (cutoff (k+1)) k)
    have u2 := HonestCall.RevPublic.mass_union L (ke (cutoff k) k) (pe (cutoff k) k)
    have k1 := campaign_key_bound rows fallback entry side initial simInitial cost charges serialize exposed env n rest C logHorizon k hkn (cutoff (k+1))
    have k2 := campaign_key_bound rows fallback entry side initial simInitial cost charges serialize exposed env n rest C logHorizon k hkn (cutoff k)
    unfold exceptionCharge programmingCharge
    linarith
  have summed := PublicCut.sumCalls_le_below ec (fun k => pc k + 3 * kc) b.calls termwise
  have split : ∀ j, sumCalls (fun k => pc k + 3 * kc) j = sumCalls pc j + 3 * j * kc := by
    intro j
    induction j with
    | zero => simp [sumCalls]
    | succ j ih => simp only [sumCalls,ih]; push_cast; ring
  rw [split] at summed
  rw [PublicCut.sumCalls_const_q] at composed
  unfold keysBound
  linarith

end ManySpend.MultiCut
end
#print axioms ManySpend.MultiCut.campaign_key_bound
#print axioms ManySpend.MultiCut.privacy_keys
