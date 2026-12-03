import MsFinalCover
import MsFinalCamp
import MsFinalPrivacyFinal
import CampOwnArithmetic

/-! Environment-generic, relation-generic, wire-generic privacy core with
independent simulator initial store `simStart`. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MsFinal

open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.MsFinal.Multi2 V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

local notation "Pw" => ManySpend.Capacity.providerReadCap

/-- Monotonicity of `manyPaymentBound` in initial-store length (from `AnyPayStore`). -/
theorem manyPaymentBound_mono_init (calls n K a b Q1 Q2 : Nat) (epsChk epsP epsC T : ℚ)
    (h : a ≤ b) :
    ManySpend.Arithmetic.manyPaymentBound calls n K a Q1 Q2 epsChk epsP epsC T ≤
      ManySpend.Arithmetic.manyPaymentBound calls n K b Q1 Q2 epsChk epsP epsC T := by
  have hnat : 2 * (n-1) * K * K + 2 * K * a ≤ 2 * (n-1) * K * K + 2 * K * b :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  have hq : ((2 * (n-1) * K * K + 2 * K * a : Nat) : ℚ) ≤
      ((2 * (n-1) * K * K + 2 * K * b : Nat) : ℚ) := Nat.cast_le.mpr hnat
  have hk : ManySpend.Arithmetic.keyTerm n K a ≤ ManySpend.Arithmetic.keyTerm n K b := by
    unfold ManySpend.Arithmetic.keyTerm
    exact div_le_div_of_nonneg_right hq (by positivity)
  have h2 : (0 : ℚ) ≤ 3 * (calls : ℚ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hk h2
  unfold ManySpend.Arithmetic.manyPaymentBound
  linarith

section MsFinalCore

variable (W : ManySpend.WireMulti.OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable (st0 simStart : WalletStore) (cost : ManySpend.Request → CallCost)
variable (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
variable (exposed : W.Wire → List Bytes)
variable (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit
  (WireMulti.Seed rows))
variable (q k n p : Nat)
variable (rest : MultiCampaign.Rest (WireMulti.protocols rows))
variable (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)

theorem multiOwn_unrounded_of_env_simStart
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side0 : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (hV : ∀ pub H, ManySpend.FiniteTree.queries H (env.verify pub) ≤ 1111)
    (hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (env.ownProve ctx pub w seed) ≤ Pw)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request W.Wire Bytes State Unit) → Prop) :
    let RP0 := MsFinal.provider W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
    let L0 := MsFinal.Cut.campaignLaw W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
      env n rest C (PublicCampaign.walletLaw mu nu side0.keys)
    distributionDistance
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .real () C d))))
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .simulated () C d)))) ≤
      ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K
        (st0.nonces.length + simStart.nonces.length)
        (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
        ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
        (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) := by
  intro RP0 L0
  have hB : ManySpend.CampaignBound.CBounded C (q + p * Pw) k n p :=
    ManySpend.CampaignBound.cbounded_mono C q k n p (q + p * Pw) k n p hclass
      (Nat.le_add_right q (p * Pw)) le_rfl le_rfl le_rfl
  have budgets := ManySpend.CampOwn.endpoint_budgets RP0 env Pw hO () L0 C q k n p hclass
  have app : MsFinal.Cut.Applicability W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
      env n rest C (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro kF _ other outside h
      exact ManySpend.CampaignBound.prefix_capacity RP0 env 1111 Pw Pw hV hO
        (fun world d i x r st ss H s => multi_call_reads W rows fallback entry side0 rel st0 simStart
          cost charges serialize exposed world d i x r st ss H s)
        _ _ _ _ _ _ _ _ hB _
    · intro kF _ other outside h obs
      exact ManySpend.CampaignBound.after_capacity RP0 env 1111 Pw Pw hV hO
        (fun world d i x r st ss H s => multi_call_reads W rows fallback entry side0 rel st0 simStart
          cost charges serialize exposed world d i x r st ss H s)
        _ _ _ _ _ _ _ _ hB _ _ _ _ _
    · exact multi_coverSim W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
        env n rest C distinct
    · intro kF _ other outside h r deliver next st ss j o _ σ tape
      exact ManySpend.CampaignBound.after_capacity RP0 env 1111 Pw Pw hV hO
        (fun world d i x r st ss H s => multi_call_reads W rows fallback entry side0 rel st0 simStart
          cost charges serialize exposed world d i x r st ss H s)
        _ _ _ _ _ _ _ _ hB _ _ _ _ _
  have logH : ∀ (mode : Nat → World) (d : Draw Unit Bytes State (WireMulti.Seed rows))
      (j : Nat) (r : ManySpend.Request) x,
      Entry.event (.request j r x) ∈ entries (HonestCall.RevPublic.canonicalExecution RP0 env mode () C d).journal →
        j < n := by
    intro mode d j r x hm
    exact ManySpend.CampaignBound.bounded_horizon RP0 env mode () C d (q + p * Pw) k n p hB j r x hm
  have pf : ∀ (m j : Nat) (d : Draw Unit Bytes State (WireMulti.Seed rows)),
      ((ManySpend.ProgBad.footprint (MsFinal.Prog.front W rows fallback entry side0 rel st0 simStart cost charges
        serialize exposed env C (cutoff m) j d).final).length : ℚ) + 1 ≤
        ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p) := by
    intro m j d
    have h := multi_front_footprint W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
      env C 1111 Pw hV hO (q + p * Pw) k n p hB (cutoff m) j d
    have h1 := Nat.succ_le_succ h
    unfold ManySpend.CampOwn.footprintT
    exact_mod_cast h1
  exact MsFinal.Cut.privacy_unrounded W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
    env n rest C (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p)
    distinct app (ManySpend.CampOwn.budget Pw q k n p) (Nat.le_refl n) budgets.1 logH
    (ManySpend.CampOwn.footprintT 1111 Pw p (ManySpend.CampOwn.budget Pw q k n p)) pf test

theorem multiOwn_emptySim_bounded_of_env
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side0 : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (hblank : simStart.nonces = [])
    (hV : ∀ pub H, ManySpend.FiniteTree.queries H (env.verify pub) ≤ 1111)
    (hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (env.ownProve ctx pub w seed) ≤ Pw)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request W.Wire Bytes State Unit) → Prop) :
    let RP0 := MsFinal.provider W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
    let L0 := MsFinal.Cut.campaignLaw W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
      env n rest C (PublicCampaign.walletLaw mu nu side0.keys)
    distributionDistance
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .real () C d))))
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .simulated () C d)))) ≤
      (ManySpend.CampOwn.work q k n p : ℚ) / 2^100 := by
  intro RP0 L0
  have h0 := multiOwn_unrounded_of_env_simStart W rows fallback entry st0 simStart cost charges
    serialize exposed env q k n p rest C side0 rel distinct hV hO hclass test
  have hlen : st0.nonces.length + simStart.nonces.length ≤ st0.nonces.length + st0.nonces.length := by
    rw [hblank, List.length_nil]; omega
  exact (h0.trans (manyPaymentBound_mono_init _ _ _ _ _ _ _ _ _ _ _ hlen)).trans
    (ManySpend.CampOwn.arithmetic q k n p st0.nonces.length hn1 hn hstore)

theorem multiOwn_emptySim_unbounded_of_env
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side0 : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    (hblank : simStart.nonces = [])
    (hV : ∀ pub H, ManySpend.FiniteTree.queries H (env.verify pub) ≤ 1111)
    (hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (env.ownProve ctx pub w seed) ≤ Pw)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request W.Wire Bytes State Unit) → Prop) :
    let RP0 := MsFinal.provider W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
    let L0 := MsFinal.Cut.campaignLaw W rows fallback entry side0 rel st0 simStart cost charges serialize exposed
      env n rest C (PublicCampaign.walletLaw mu nu side0.keys)
    distributionDistance
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .real () C d))))
      (L0.mass (fun d => test (pobservation (pexecution RP0 env .simulated () C d)))) ≤
      (ManySpend.CampOwn.work q k n p : ℚ) / 2^100 +
        96 * (n : ℚ) * (st0.nonces.length : ℚ) / 2^190 := by
  intro RP0 L0
  have h0 := multiOwn_unrounded_of_env_simStart W rows fallback entry st0 simStart cost charges
    serialize exposed env q k n p rest C side0 rel distinct hV hO hclass test
  have hlen : st0.nonces.length + simStart.nonces.length ≤ st0.nonces.length + st0.nonces.length := by
    rw [hblank, List.length_nil]; omega
  exact (h0.trans (manyPaymentBound_mono_init _ _ _ _ _ _ _ _ _ _ _ hlen)).trans
    (ManySpend.CampOwn.arithmetic_unbounded q k n p st0.nonces.length hn1 hn)

end MsFinalCore

end ManySpend.MsFinal
end
