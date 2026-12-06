import MsFinalOneCall
import MultiKeyCharge
import ManyPaymentBoundNamed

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

def keyEvent (mode : Nat → World) (k : Nat) (d : Draw Unit Bytes State Seed) : Prop :=
  HonestCall.RevPublic.KeyClash (MultiKeys.batch (WireMulti.protocols rows) mode)
    (MultiKeys.initial (WireMulti.protocols rows) initial simInitial) k d
    (entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)

def programmingEvent (mode : Nat → World) (k : Nat) (d : Draw Unit Bytes State Seed) : Prop :=
  ProgrammingBad k (auxOf (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal)

set_option hygiene false in
local notation "ke" => keyEvent W rows fallback entry side rel initial simInitial cost charges serialize exposed env C
set_option hygiene false in
local notation "pe" => programmingEvent W rows fallback entry side rel initial simInitial cost charges serialize exposed env C

def programmingCharge (k : Nat) : ℚ :=
  (L).mass (pe (cutoff (k+1)) k) + 2 * (L).mass (pe (cutoff k) k)

def exceptionCharge (k : Nat) : ℚ :=
  (L).mass (fun d => ke (cutoff (k+1)) k d ∨ pe (cutoff (k+1)) k d) +
    2 * (L).mass (fun d => ke (cutoff k) k d ∨ pe (cutoff k) k d)

set_option hygiene false in
local notation "kc" => ManySpend.Arithmetic.keyTerm n PTOP.CallLawPivot.K
  (initial.nonces.length + simInitial.nonces.length)
set_option hygiene false in
local notation "pc" => programmingCharge W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C
set_option hygiene false in
local notation "ec" => exceptionCharge W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C

/-- The common-law coordinate key charge, including both initial stores. -/

private theorem key_union_bound_poly {Pub : Type}
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest P)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (keys : PTOP.AspisPrivacyCertificate55fP.KeysProduct55 (_root_.Equiv.refl PC50)
      PTOP.AspisPrivacyCertificate62.nonceKey63 mu 190 nu)
    (k : Fin n) (modes : Fin 2 → Nat → HonestCall.World) (initial simInitial : WalletStore)
    (logs : Fin 2 → HonestCall.Draw Unit Bytes State (MultiCampaign.Seed P) →
      HonestCall.Log (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Pub)
        (Q := Bytes) (A := State) (Ctx := Unit))
    (horizon : ∀ t d j r x, HonestCall.Entry.event (.request j r x) ∈ logs t d → j < n) :
    (MultiCampaign.law P D n rest (PublicCampaign.walletLaw mu nu keys)).mass
      (fun d => ∃ t, HonestCall.RevPublic.KeyClash
        (MultiKeys.batch P (modes t))
        (MultiKeys.initial P initial simInitial)
        k.val d (logs t d)) ≤
      (2 * (n-1) * PTOP.CallLawPivot.K * PTOP.CallLawPivot.K +
        2 * PTOP.CallLawPivot.K * (initial.nonces.length + simInitial.nonces.length) : Nat) /
          (2 : ℚ)^190 := by
  have bound := HonestCall.RevPublic.keyClash_mass
    (MultiCampaign.law P D n rest (PublicCampaign.walletLaw mu nu keys))
    n PTOP.CallLawPivot.K k.val k.isLt
    (fun t d i a' => MultiKeys.coins P (modes t) d i (a', .nonce))
    (initial.nonces.map Prod.snd ++ simInitial.nonces.map Prod.snd) logs horizon
    (1 / (2 : ℚ)^190)
    (by
      intro t j hj a' b
      have jlt := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
      have ne : (⟨j, jlt⟩ : Fin n) ≠ k := by
        intro eq
        exact (Finset.mem_erase.mp hj).1 (congrArg Fin.val eq)
      exact MultiCampaign.law_cross_key_atom P
        D n rest mu nu keys k ⟨j, jlt⟩ ne (modes t) a' b)
    (by
      intro t a' b
      exact MultiCampaign.law_initial_key_atom P
        D n rest mu nu keys k (modes t) a' _)
  unfold MultiKeys.batch MultiKeys.initial
  simpa only [List.length_append, List.length_map, div_eq_mul_inv, one_mul] using bound

theorem campaign_key_bound
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (k : Nat) (hk : k < n) (mode : Nat → World) :
    (L).mass (ke mode k) ≤ kc := by
  have core := key_union_bound_poly (WireMulti.protocols rows)
    (WireMulti.Campaign.commonCarrier (WireMulti.protocols rows) RP env n rest
      (PublicCampaign.walletLaw mu nu side.keys) (candU W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C) C)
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
    (app : Applicability W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C Q1 Q2)
    (b : Budget) (horizon : b.calls ≤ n)
    (budget : CampaignBudget (RP).base env () L b .real C)
    (logHorizon : ∀ (mode : Nat → World) (d : Draw Unit Bytes State Seed) (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP env mode () C d).journal → j < n)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    distributionDistance
      ((L).mass (fun d => test (pobservation (pexecution RP env .real () C d))))
      ((L).mass (fun d => test (pobservation (pexecution RP env .simulated () C d)))) ≤
      keysBound W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C Q1 Q2 b.calls := by
  have one := schedule_oneCall W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C Q1 Q2 distinct app
  have composed := MsFinal.many_schedule_charge W rows fallback entry side rel initial simInitial cost charges
    serialize exposed env L _ ec C n one b horizon budget test
  have termwise : ∀ k, k < b.calls → ec k ≤ pc k + 3 * kc := by
    intro k hk
    have hkn : k < n := Nat.lt_of_lt_of_le hk horizon
    have u1 := HonestCall.RevPublic.mass_union L (ke (cutoff (k+1)) k) (pe (cutoff (k+1)) k)
    have u2 := HonestCall.RevPublic.mass_union L (ke (cutoff k) k) (pe (cutoff k) k)
    have k1 := campaign_key_bound W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C logHorizon k hkn (cutoff (k+1))
    have k2 := campaign_key_bound W rows fallback entry side rel initial simInitial cost charges serialize exposed env n rest C logHorizon k hkn (cutoff k)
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

end ManySpend.MsFinal.Cut
end
