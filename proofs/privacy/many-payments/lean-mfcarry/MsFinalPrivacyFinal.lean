import MsFinalPrivacyKeys
import MsFinalProgBound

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
open PTOP.AspisPrivacyCertificate55fP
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
variable (Q1 Q2 : Nat)
set_option hygiene false in
local notation "replyOf" => fun r : ManySpend.Request => MultiFullPublication.reply Ps a serialize r.publicInput
set_option hygiene false in
local notation "ob" => CutObserver.observerRA RP env (addressUnion a) outside Q1 Q2 kF.val d0 C () replyOf test


set_option hygiene false in
local notation "L" => campaignLaw W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C (PublicCampaign.walletLaw mu nu side.keys)


set_option hygiene false in
local notation "epsP" => ManySpend.SimFresh.epsPProved
set_option hygiene false in
local notation "epsC" => ManySpend.SimCons.epsCProved
set_option hygiene false in
local notation "pc" => programmingCharge W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C
set_option hygiene false in
local notation "Bound" => ManySpend.Arithmetic.manyPaymentBound b.calls n PTOP.CallLawPivot.K
  (initial.nonces.length + simInitial.nonces.length) Q1 Q2 epsChk epsP epsC T

/-- Actual distinct-statement campaign, with key and programming charges
both discharged. Named residuals are path capacities, patch cover, budget,
log horizon and oracle-footprint capacity. View excludes the attempt count. -/
theorem privacy_unrounded
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (app : Applicability W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C Q1 Q2)
    (b : Budget) (horizon : b.calls ≤ n)
    (budget : CampaignBudget (RP).base env () L b .real C)
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (T : ℚ)
    (prefixFootprint : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (MsFinal.Prog.front W rows fallback entry side rel initial simInitial cost charges serialize exposed env C (cutoff m) j d).final).length : ℚ) + 1 ≤ T)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    distributionDistance
      ((L).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((L).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ Bound := by
  have key := privacy_keys W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C Q1 Q2 distinct app b horizon budget logHorizon test
  have pb : ∀ m k, (L).mass (programmingEvent W rows fallback entry side rel initial simInitial cost charges serialize exposed env C (cutoff m) k) ≤ n * (T * epsP + epsC) := by
    intro m k
    exact MsFinal.Prog.pb_mass W rows fallback entry side rel initial simInitial cost charges serialize exposed env C _ n rest T m (prefixFootprint m)
      (fun d j r x h => logHorizon (cutoff m) d j r x h) k
  have terms : ∀ k, k < b.calls → pc k ≤ 3 * n * (T * epsP + epsC) := by
    intro k _
    have h1 := pb (k+1) k
    have h2 := pb k k
    unfold programmingCharge
    linarith
  have summed := PublicCut.sumCalls_le_below pc (fun _ => 3 * n * (T * epsP + epsC)) b.calls terms
  rw [PublicCut.sumCalls_const_q] at summed
  have localEq : (b.calls : ℚ) * (ManySpend.Arithmetic.oneLoss (Q1 : ℚ) (Q2 : ℚ) + 8*epsChk) =
      ManySpend.Arithmetic.localTotal b.calls ((b.calls : ℚ)*Q1) ((b.calls : ℚ)*Q2) + 8*b.calls*epsChk := by
    unfold ManySpend.Arithmetic.oneLoss ManySpend.Arithmetic.localTotal
    ring
  unfold keysBound at key
  rw [localEq] at key
  unfold ManySpend.Arithmetic.manyPaymentBound ManySpend.Arithmetic.progTerm
  linarith

/-- The same arbitrary-view-test theorem in the named work contract range. -/
theorem privacy_contract
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (app : Applicability W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C Q1 Q2)
    (b : Budget) (horizon : b.calls ≤ n)
    (budget : CampaignBudget (RP).base env () L b .real C)
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (T : ℚ)
    (prefixFootprint : ∀ (m j : Nat) (d : Draw Unit Bytes State Seed),
      ((ManySpend.ProgBad.footprint (MsFinal.Prog.front W rows fallback entry side rel initial simInitial cost charges serialize exposed env C (cutoff m) j d).final).length : ℚ) + 1 ≤ T)
    (work : Nat) (callsCeiling : b.calls ≤ 2^32) (countedCalls : b.calls ≤ work)
    (prefixQuerySum : (b.calls : ℚ) * Q1 ≤ ManySpend.Arithmetic.repeatedBudget b.calls work)
    (continuationQuerySum : (b.calls : ℚ) * Q2 ≤ ManySpend.Arithmetic.repeatedBudget b.calls work)
    (arith : 8*b.calls*epsChk + 3*b.calls*ManySpend.Arithmetic.keyTerm n PTOP.CallLawPivot.K
        (initial.nonces.length + simInitial.nonces.length) +
      ManySpend.Arithmetic.progTerm b.calls n T epsP epsC ≤ (work : ℚ)/2^101)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    distributionDistance
      ((L).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((L).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤ (work : ℚ)/2^100 := by
  exact (privacy_unrounded W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C Q1 Q2 distinct app b horizon budget logHorizon T prefixFootprint test).trans
    (ManySpend.Arithmetic.manyPaymentBound_le b.calls n PTOP.CallLawPivot.K
      (initial.nonces.length + simInitial.nonces.length) Q1 Q2 work epsChk epsP epsC T
      callsCeiling countedCalls prefixQuerySum continuationQuerySum arith)

end ManySpend.MsFinal.Cut
end
