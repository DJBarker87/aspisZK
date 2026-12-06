import WireMultiCover
import MsFinalCandidates

/-! Exact discharge of the `coverSim` field of `MsFinal.Cut.Applicability`. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq

noncomputable section
open Classical

namespace ManySpend.MsFinal.Multi2
open ManySpend.WireMulti ManySpend.MsFinal

open V1Close ManySpend.PublicSampler ManySpend.AdaptivePublic ManySpend.FiniteLaw
open ManySpend.LocalReservation ManySpend.CampaignSplice ManySpend.FiniteTree ManySpend.PrefixCandidates
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.TraceFold
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.PrivacyGame.Chain.Adaptive
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- Discharge of the `coverSim` field of `MsFinal.Cut.Applicability`. -/
theorem multi_coverSim
    (W : ManySpend.WireMulti.OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : MsFinal.RelSpec rows entry)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : W.Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit (WireMulti.Seed rows))
    (n : Nat) (rest : MultiCampaign.Rest (WireMulti.protocols rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
    (distinct : Function.Injective (fun i => (rows i).publicInput)) :
    let RP := MsFinal.provider W rows fallback entry side rel initial simInitial cost charges serialize exposed
    ∀ (kF : Fin n)
      (_test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := W.Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
      (other : Fin n → WireMulti.Seed rows) (outside : Bytes → State),
      let d0 := MultiCampaign.drawOracle (WireMulti.protocols rows) n rest other rest.outside
      let p := prefixProgram RP env kF.val d0 C ()
      let start := startRA RP env kF.val d0 C () (Multi.scheduleFamily rows entry) (MsFinal.Candidates.fallbackStart rows fallback)
      let a := fun i : Candidate p => MsFinal.Candidates.dataAt rows fallback (start i)
      let Ps := fun i : Candidate p => MsFinal.Candidates.protocolAt rows fallback (start i)
      ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
        (next : Option (Reply W.Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request W.Wire Bytes State Unit)
        (st ss : WalletStore) (j o : Nat),
        (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
        ∀ (σ : PC50) tape e,
          e ∈ outputReads62 (MultiFullPublication.draw Ps a
            (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
            ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)
            (MultiFullPublication.encode Ps a) tape) →
          e.1 ∈ addressUnion a := by
  intro RP kF _test other outside d0 p start a Ps h r _deliver _next _st _ss _j _o _hsel σ tape e he
  exact ManySpend.WireMulti.Multi2.coverSim_of_mixed_statements
    Ps
    (fun i => (rows (Multi.lookup rows fallback (start i).publicInput)).aw)
    (fun i => (rows (Multi.lookup rows fallback (start i).publicInput)).ae)
    (fun i => (start i).witness)
    (fun i => (start i).publicInput)
    (fun i => (start i).wallet)
    epsChk
    (fun i => MsFinal.Candidates.prefix_hypotheses W rows fallback entry distinct side rel initial simInitial
      cost charges serialize exposed env kF.val d0 C i)
    (select p (some (evalProgram (extendTable (addressUnion a) outside h) p)))
    σ
    ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)
    tape e he

end ManySpend.MsFinal.Multi2
end
