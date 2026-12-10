import R2LPAllArith
import R2LPAllDiverge
import MsFinalCandidates
import MsFinalCamp
import WireMultiCarrier
import ProgramFoldBudget
import ProgrammedMaskedObserver

/-! RETIRED pole-mass machinery (HVZK pin, step 3).  The emitted prover no longer refuses at poles, so
`hasAllSlotsPoleTrace` is the constant `false` (`R2LPAllAttempt`) and the per-call event `PoleAt` is empty.
`inner_pole_average_le` and `one_call_poleAt_mass_le` keep their earlier statements (the redirect-resistance
modules and the publication-fix modules still name them) and are now proved by emptiness of the event; the
mass is `0`, below `allSlotsCallExtra`.  No privacy headline depends on this module. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical
open scoped BigOperators

attribute [-instance] Subtype.instDecidableEq

namespace ManySpend.Quick.AllSlots

open PTOP PTOP.Quick PTOP.R2L PTOP.R2L.Repair PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.MsFinal
open ManySpend.FiniteLaw ManySpend.FiniteTree ManySpend.PublicSampler ManySpend.CampaignSplice
open ManySpend.PrefixCandidates ManySpend.TraceFold
open V1Close
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.T1AssemblyPivot (indicator)
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

local notation "Pw" => ManySpend.Capacity.providerReadCap

/-! ## 1. Inner average bound (the event is empty) -/

theorem inner_pole_average_le
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
    (a : I → AspisData pivot F E) {R : Type} {Q1 : Nat}
    (sel : R → I) (d : TwoPhase (AU a) State Bool R Q1 0)
    (hafter : ∀ o r, d.after o r = .done o)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) 0)
    (wallet : HonestCall.Law PC50) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63
      (fun c => wallet.mass (· = c)) 190 nu)
    (instF : Fintype (AU a → State)) :
    @average (AU a → State) instF (fun inside : AU a → State =>
      expectation wallet (fun c => indicator
        (let i := stmtOf sel d inside
         let s := withCoins50 (a i).s c
         let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
         hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
           (canonicalRep22 (a i).base (a i).words (a i).tower)
           (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true))) ≤
      allSlotsCallExtra Q1 := by
  have hz : (fun inside : AU a → State => expectation wallet (fun c => indicator
        (let i := stmtOf sel d inside
         let s := withCoins50 (a i).s c
         let H : Hash := fun b => inside (addressIn a i (enc57 (a i).s (a i).store b))
         hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
           (canonicalRep22 (a i).base (a i).words (a i).tower)
           (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true))) =
      fun _ => (0 : ℚ) := by
    funext inside
    simp [hasAllSlotsPoleTrace, indicator, expectation, listExpect]
  rw [hz]
  unfold allSlotsCallExtra average
  simp only [Finset.sum_const_zero, zero_div]
  positivity

/-! ## 2. Per-call `PoleAt` event (empty) -/

def PoleAt (W : ManySpend.WireMulti.OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (st0 simStart : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : W.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    {n : Nat} (kF : Fin n) (d : Draw Unit Bytes State (WireMulti.Seed rows)) : Prop :=
  let RPd := MsFinal.provider W rows fallback entry side rel st0 simStart cost charges serialize exposed
  ∃ r deliver next st' ss' j' o',
    ((seek RPd env (fun _ => .real) kF.val d C () st0 simStart 0 0 0).runFrom
      d.oracle OracleState.empty).result = .selected () r deliver next st' ss' kF.val j' o' ∧
    Allowed (Multi.schedulePolicy rows entry) r ∧
    let s := MsFinal.Candidates.dataAt rows fallback ⟨Multi.scheduleFamily rows entry r.note, r.publicInput, st'⟩
    hasAllSlotsPoleTrace s.pre s.index s.variant (canonicalRep22 s.base s.words s.tower)
      (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s d.oracle)
        (guarded33 (withCoins50 s.s (d.samplerCoins kF.val).realCoins) s.store)) = true

theorem poleAt_false (W : ManySpend.WireMulti.OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (st0 simStart : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : W.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    {n : Nat} (kF : Fin n) (d : Draw Unit Bytes State (WireMulti.Seed rows)) :
    ¬ PoleAt W rows fallback entry side rel st0 simStart cost charges serialize exposed env C kF d := by
  unfold PoleAt
  rintro ⟨r, deliver, next, st', ss', j', o', _, _, h⟩
  simp [hasAllSlotsPoleTrace] at h

/-! ## 3. Per-call `PoleAt` mass (zero) -/

theorem one_call_poleAt_mass_le
    (W : ManySpend.WireMulti.OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (distinct : Function.Injective (fun i => (rows i).publicInput))
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu 0)
    (rel : RelSpec rows entry)
    (st0 simStart : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : Serializer8) (exposed : W.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (q k n p : Nat) (rest : MultiCampaign.Rest (WireMulti.protocols rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    (hV : ∀ pub H, ManySpend.FiniteTree.queries H (env.verify pub) ≤ 1111)
    (hO : ∀ ctx pub w seed H, ManySpend.FiniteTree.queries H (env.ownProve ctx pub w seed) ≤ Pw)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (Dbig : Finset Bytes) (kF : Fin n)
    (hcover :
      let RPd := MsFinal.provider W rows fallback entry side rel st0 simStart cost charges serialize exposed
      let wallet := PublicCampaign.walletLaw mu nu side.keys
      ∀ other ∈ support (tapeLaw (Multi.tableSeedLaw (WireMulti.protocols rows) wallet) n),
        addressUnion (fun i : Candidate (prefixProgram RPd env kF.val
            (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C ()) =>
          MsFinal.Candidates.dataAt rows fallback
            (startRA RPd env kF.val
              (MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside) C ()
              (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback) i)) ⊆ Dbig) :
    let wallet := PublicCampaign.walletLaw mu nu side.keys
    (MultiCampaign.law (WireMulti.protocols rows) Dbig n rest wallet).mass
      (PoleAt W rows fallback entry side rel st0 simStart cost charges serialize exposed env C kF) ≤
      allSlotsCallExtra (ManySpend.CampOwn.phase q k n p) := by
  intro wallet
  have h0 := law_mass_mono (MultiCampaign.law (WireMulti.protocols rows) Dbig n rest wallet)
    (PoleAt W rows fallback entry side rel st0 simStart cost charges serialize exposed env C kF)
    (fun _ => False) (fun d hd => poleAt_false W rows fallback entry side rel st0 simStart cost charges
      serialize exposed env C kF d hd |>.elim)
  have h1 : (MultiCampaign.law (WireMulti.protocols rows) Dbig n rest wallet).mass (fun _ => False) = 0 := by
    unfold HonestCall.Law.mass
    simp
  rw [h1] at h0
  refine h0.trans ?_
  unfold allSlotsCallExtra
  positivity

#print axioms inner_pole_average_le
#print axioms poleAt_false
#print axioms one_call_poleAt_mass_le

end ManySpend.Quick.AllSlots
end
