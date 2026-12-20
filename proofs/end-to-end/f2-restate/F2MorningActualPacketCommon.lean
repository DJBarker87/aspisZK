import F2MorningDriverCommonLaw
import F2MorningCommonCampaignLaw

/-! Apply the common tape replacement inside the original MultiRpl
draw law, retaining its SHA table and explicit off-domain response. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2
open AspisRR.RealWitnessGame AspisRR.RealSwap AspisRR.TableEnv
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open ManySpend ManySpend.Multi ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate50P
open PVSim.Causal
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1
open PTOP.T1AssemblyPivot (indicator)

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E] {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Row pivot K E) (fallback : Fin m) (entry : Nat → Fin m) (serialize : Serializer8)
private abbrev Pub := ManySpend2.AspisPublication.Publication
private abbrev Script (K : Type) := Explicit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
private abbrev Receipt := PRun AspisRR.Public Request Pub Bytes State Unit (Bool × WalletStore × WalletStore)

def tableBase (dom : Finset Bytes) (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (H : ↥dom → State) :
    WView Bytes State (MultiTable.Seed rows) :=
  ⟨fun q => if h : q ∈ dom then H ⟨q,h⟩ else rest.outside q,
    fun _ => rest.tailSeed, fun _ => rest.tailSeed, fun _ => rest.tailSeed⟩

theorem restoreView_eq_withReplayCoins (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (H : ↥dom → State)
    (t : Fin n → ReplayCoin (MultiTable.protocols rows)) :
    restoreView (MultiTable.protocols rows) dom n rest H t =
      withReplayCoins rows (tableBase rows dom rest H) n t := rfl

/-- The original independent SHA table and normalized simulator draws
give the exact same packet law as the independent common random tape.
The out-of-domain function is retained on both sides. -/
theorem actual_draw_common_expectation {D : Nat} [Nonempty (Fin D)]
    (cover : ∀ j, (rowDraw ((MultiTable.protocols rows) j)).Covered D)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : Pub → List Bytes) (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public) (F : Point → WitnessHardnessN1.Key) (p : Script K)
    (dom : Finset Bytes) (n : Nat) (hCalls : CallsBelow n (forget F p))
    (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50)
    (test : (Receipt × List AspisRR.Public) × List Point → ℚ) :
    let P := MultiTable.protocols rows
    let RP := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let env := modelEnvT (F := K) (MultiTable.Seed rows) dec parse
    let O := Function.uncurry (pubOracle RP.base ())
    let runView := fun v =>
      let q := (advTree RP env () x0 v p).toKQ O
      test (run F q,qs F q)
    expectation (MultiRpl.lawInd P dom n rest wallet) (fun d => runView (wview d)) =
      expectation (uniformLaw (↥dom → State)) (fun H =>
        expectation (tapeLaw (commonOrdinalLaw D wallet) n)
          (fun seed => runView (withReplayCoins rows (tableBase rows dom rest H) n
            (fun i => fromCommonOrdinals P cover (seed i))))) := by
  intro P RP env O runView
  have hNormalize (d : Draw Unit Bytes State (MultiTable.Seed rows)) :
      runView (wview d) = runView (normalizeView P rest.tailSeed (wview d)) := by
    dsimp only [runView]
    rw [advTree_normalizeView rows fallback entry side initial simInitial cost charges serialize exposed
      dec parse (wview d) rest.tailSeed x0 p]
  simp only [hNormalize]
  rw [normalizedView_law]
  apply congrArg (expectation (uniformLaw (↥dom → State)))
  funext H
  unfold runView advTree
  exact driver_common_expectation rows fallback entry serialize RP env cover rfl hdistinct (fun _ h => h)
    (tableBase rows dom rest H) x0 O (fun r hr => by
      letI := RP.base.allowedDecidable () r
      change (if @decide _ (RP.base.allowedDecidable () r) = true then some (RP.base.publicOf () () r)
        else none) = some r.publicInput
      rw [ite_eq_left (decide_eq_true hr)]
      rfl) F wallet n p hCalls RP.base.initial RP.base.simInitial OracleState.empty test

/-- The exact packet law used by the combined probe bound. This basis
draw contains only the retained SHA table and common ordinal coins. -/
theorem actual_draw_common_mass {D : Nat} [Nonempty (Fin D)]
    (cover : ∀ j, (rowDraw ((MultiTable.protocols rows) j)).Covered D)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : Pub → List Bytes) (hdistinct : Function.Injective (fun j => (rows j).publicInput))
    (dec : LiteralByteProtocol.Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (x0 : AspisRR.Public) (F : Point → WitnessHardnessN1.Key) (p : Script K)
    (dom : Finset Bytes) (n : Nat) (hCalls : CallsBelow n (forget F p))
    (rest : MultiCampaign.Rest (MultiTable.protocols rows)) (wallet : Law PC50)
    (test : (Receipt × List AspisRR.Public) × List Point → Prop) :
    let P := MultiTable.protocols rows
    let RP := MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let env := modelEnvT (F := K) (MultiTable.Seed rows) dec parse
    let O := Function.uncurry (pubOracle RP.base ())
    let packet := fun v =>
      let q := (advTree RP env () x0 v p).toKQ O
      (run F q,qs F q)
    let common := bind (uniformLaw (↥dom → State)) (fun H =>
      push (tapeLaw (commonOrdinalLaw D wallet) n) (Prod.mk H))
    (MultiRpl.lawInd P dom n rest wallet).mass (fun d => test (packet (wview d))) =
      common.mass (fun t => test (packet (withReplayCoins rows (tableBase rows dom rest t.1) n
        (fun i => fromCommonOrdinals P cover (t.2 i))))) := by
  intro P RP env O packet common
  rw [mass_expectation, mass_expectation]
  simp only [common, expectation_bind, expectation_push]
  exact actual_draw_common_expectation rows fallback entry serialize cover side initial simInitial
    cost charges exposed hdistinct dec parse x0 F p dom n hCalls rest wallet (fun d => indicator (test d))

#print axioms actual_draw_common_expectation
#print axioms actual_draw_common_mass
end AspisE2E.F2Morning.Probe
