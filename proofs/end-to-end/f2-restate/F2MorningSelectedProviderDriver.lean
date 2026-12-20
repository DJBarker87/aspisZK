import F2MorningResolvedProvider

/-! Replace the counted driver's table lookup by its publicly selected
row on the real public-answer function, retaining every KDF branch. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2
open AspisRR.RealWitnessGame
open AspisE2E.F2Count AspisE2E.F2Reduction
open ManySpend ManySpend.Multi ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate50P
open PVSim.Causal
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E] {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Row pivot K E) (fallback : Fin m) (entry : Nat → Fin m) (serialize : Serializer8)

private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev ProviderOf {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (rows : Fin m → Row pivot K E) :=
  ProgProvider Unit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
    WalletStore WalletStore (MultiTable.Seed rows) PC50 (MultiTable.SimSample rows)

/-- The sampler supplies the original wallet coin and row tape family.
Only one selected coordinate is read by the code. -/
def selectedProvider (RP : ProviderOf rows) : ProviderOf rows :=
  {RP with simulateP :=
    { sampler := fun _ _ _ _ st seed => .done ((seed.simCoins,seed.tapes),st)
      code := fun _ _ r x sample st _ =>
        let j := entry r.note
        let row := rows j
        publicCode row.protocol row.ready serialize x st sample.1 (sample.2 j) }}

theorem compileJ_selected_provider (RP : ProviderOf rows)
    (hPhase : RP.simulateP = MultiRpl.phases rows fallback serialize)
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (hRoute : ∀ r, RP.base.allowed () r → Allowed (schedulePolicy rows entry) r)
    (env : Environment AspisRR.Public (ManySpend.Witness K) Pub Bytes State Unit (MultiTable.Seed rows))
    (v : WView Bytes State (MultiTable.Seed rows)) (x0 : AspisRR.Public)
    (O : Unit × Request → Option AspisRR.Public)
    (hO : ∀ r, RP.base.allowed () r → O ((),r) = some r.publicInput)
    (p : Explicit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit)
    (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State) :
    (compileJ RP env v x0 p () st ss i j o s).toKQ O =
      (compileJ (selectedProvider rows entry serialize RP) env v x0 p () st ss i j o s).toKQ O := by
  apply compileJ_resolved_congr RP (selectedProvider rows entry serialize RP) env rfl
  rintro i ⟨⟩ r ss h
  rw [hO r h]
  exact simPhaseCall_selected rows fallback entry hdistinct serialize i r ss (hRoute r h) RP hPhase
    (v.simSamplerCoins i) (v.simCodeCoins i)

/-- The actual table provider already supplies both hypotheses for
the counted replacement, through its admission and public-answer fields. -/
theorem compileJ_selected_table
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : Pub → List Bytes)
    (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (env : Environment AspisRR.Public (ManySpend.Witness K) Pub Bytes State Unit (MultiTable.Seed rows))
    (v : WView Bytes State (MultiTable.Seed rows)) (x0 : AspisRR.Public)
    (p : Explicit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit)
    (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State) :
    let RP := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let O := Function.uncurry (pubOracle RP.base ())
    (compileJ RP env v x0 p () st ss i j o s).toKQ O =
      (compileJ (selectedProvider rows entry serialize RP) env v x0 p () st ss i j o s).toKQ O := by
  intro RP O
  apply compileJ_selected_provider rows fallback entry serialize RP rfl hdistinct (fun _ h => h)
  intro r hr
  letI := RP.base.allowedDecidable () r
  change (if @decide (RP.base.allowed () r) (RP.base.allowedDecidable () r) = true
      then some (RP.base.publicOf () () r) else none) = some r.publicInput
  rw [ite_eq_left (decide_eq_true hr)]
  rfl

#print axioms compileJ_selected_provider
#print axioms compileJ_selected_table
end AspisE2E.F2Morning.Probe
