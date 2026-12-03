import CoverSimFinal
import MultiOneCall

/-! Discharge the `coverSim` field of `ManySpend.MultiCut.Applicability`
for the statement-indexed Multi provider by applying the per-candidate
pointwise AD57 coverage lemma `ManySpend.Cover.candidate_draw_AD57` at the
selected candidate's protocol row. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq

noncomputable section
open Classical

namespace ManySpend.Multi2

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

/-- Pointwise `addressUnion` coverage for a heterogeneous finite family of
candidates with per-candidate protocol records `P i`. Because `candidate_draw_AD57`
is pointwise in the candidate and polymorphic in the publisher map `publish0`,
row-by-row coverage composes directly into the mixed `addressUnion`. -/
theorem coverSim_of_mixed_statements
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
    (P : I → PublicProtocol pivot F E)
    (aw : I → OpeningMaterial21 → E5 → Bool) (ae : I → Vector5 256 → Bool)
    (w : I → ManySpend.Witness F) (x : I → AspisRR.Public) (st : I → WalletStore) (epsChk : ℚ)
    (hstmt : ∀ i : I, StatementHypotheses (candidateData (P i) (aw i) (ae i) (w i) (x i) (st i)) epsChk)
    (i : I) (pc : PC50) (pv : State)
    (tape : MultiFullPublication.PublicTape P i) (e : Bytes × State)
    (he : e ∈ outputReads62 (MultiFullPublication.draw P
      (fun j => candidateData (P j) (aw j) (ae j) (w j) (x j) (st j))
      i pc pv
      (MultiFullPublication.encode P (fun j => candidateData (P j) (aw j) (ae j) (w j) (x j) (st j)))
      tape)) :
    e.1 ∈ addressUnion (fun j => candidateData (P j) (aw j) (ae j) (w j) (x j) (st j)) := by
  unfold MultiFullPublication.draw at he
  have hmem := ManySpend.Cover.candidate_draw_AD57 (P i) (aw i) (ae i) (w i) (x i) (st i) epsChk
    (hstmt i) pc pv _ tape e he
  unfold addressUnion
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩

/-- Exact discharge of the `coverSim` field of `ManySpend.MultiCut.Applicability`
for the statement-indexed Multi provider. -/
theorem multi_coverSim
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
    (exposed : Wire → List Bytes)
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit (MultiTable.Seed rows))
    (n : Nat) (rest : MultiCampaign.Rest (MultiTable.protocols rows))
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (distinct : Function.Injective (fun i => (rows i).publicInput)) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    ∀ (kF : Fin n)
      (_test : CutObserver.Observation (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit) → Bool)
      (other : Fin n → MultiTable.Seed rows) (outside : Bytes → State),
      let d0 := MultiCampaign.drawOracle (MultiTable.protocols rows) n rest other rest.outside
      let p := prefixProgram RP env kF.val d0 C ()
      let start := startRA RP env kF.val d0 C () (Multi.scheduleFamily rows entry) (MultiCandidates.fallbackStart rows fallback)
      let a := fun i : Candidate p => MultiCandidates.dataAt rows fallback (start i)
      let Ps := fun i : Candidate p => MultiCandidates.protocolAt rows fallback (start i)
      ∀ (h : AU a → State) (r : ManySpend.Request) (deliver : Bool)
        (next : Option (Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
        (st ss : WalletStore) (j o : Nat),
        (evalProgram (extendTable (addressUnion a) outside h) p).result = .selected () r deliver next st ss kF.val j o →
        ∀ (σ : PC50) tape e,
          e ∈ outputReads62 (MultiFullPublication.draw Ps a
            (select p (some (evalProgram (extendTable (addressUnion a) outside h) p))) σ
            ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)
            (MultiFullPublication.encode Ps a) tape) →
          e.1 ∈ addressUnion a := by
  intro RP kF _test other outside d0 p start a Ps h r _deliver _next _st _ss _j _o _hsel σ tape e he
  exact coverSim_of_mixed_statements
    Ps
    (fun i => (rows (Multi.lookup rows fallback (start i).publicInput)).aw)
    (fun i => (rows (Multi.lookup rows fallback (start i).publicInput)).ae)
    (fun i => (start i).witness)
    (fun i => (start i).publicInput)
    (fun i => (start i).wallet)
    epsChk
    (fun i => MultiCandidates.prefix_hypotheses rows fallback entry distinct side initial simInitial
      cost charges serialize exposed env kF.val d0 C i)
    (select p (some (evalProgram (extendTable (addressUnion a) outside h) p)))
    σ
    ((extendTable (addressUnion a) outside h) r.publicInput.pubBytes)
    tape e he

end ManySpend.Multi2
end
#print axioms ManySpend.Multi2.coverSim_of_mixed_statements
#print axioms ManySpend.Multi2.multi_coverSim
