import F2MorningWitnessPacket
import MultiRplLaw

/-! Replacing only outside-table answers gives exactly the same draw law
with the replacement outside function in the existing rest record. -/

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisRR.RealWitnessGame AspisRR.RealCoupling AspisRR.RealDeliveredB AspisRR.RealSimSplit
open AspisE2E.F2Count AspisE2E.F2Reduction AspisE2E.F2WitnessIdeal AspisE2E.IdealKeyRecovery
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisR1.OraclePortStoredExperimentC4 (Input)
open ManySpend ManySpend.Multi ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate50P V1Close

def fixedOutside (dom : Finset Bytes) (outside H : Bytes → State) : Bytes → State :=
  fun q => if q ∈ dom then H q else outside q

theorem fixedOutside_agree (dom : Finset Bytes) (outside H : Bytes → State)
    (q : Bytes) (hq : q ∈ dom) : fixedOutside dom outside H q = H q := if_pos hq

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E] {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot K E)

private theorem drawOfInd_fixedOutside (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest P) (outside : Bytes → State)
    (table : ↥dom → State) (real sim : Fin n → MultiRpl.Seed P) :
    let d := MultiRpl.drawOfInd P dom n rest table real sim
    {d with oracle := fixedOutside dom outside d.oracle} =
      MultiRpl.drawOfInd P dom n {rest with outside := outside} table real sim := by
  intro d
  have hOracle : fixedOutside dom outside d.oracle =
      (MultiRpl.drawOfInd P dom n {rest with outside := outside} table real sim).oracle := by
    funext q
    by_cases hq : q ∈ dom <;>
      simp only [fixedOutside, d, MultiRpl.drawOfInd, MultiCampaign.drawOf, hq,
        if_true, if_false, dif_pos, dif_neg, not_false_eq_true]
  exact congrArg (fun H => {d with oracle := H}) hOracle

theorem lawInd_mass_fixedOutside (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest P) (wallet : Law PC50) (outside : Bytes → State)
    (test : Draw Unit Bytes State (MultiRpl.Seed P) → Prop) :
    (MultiRpl.lawInd P dom n rest wallet).mass
      (fun d => test {d with oracle := fixedOutside dom outside d.oracle}) =
    (MultiRpl.lawInd P dom n {rest with outside := outside} wallet).mass test := by
  rw [mass_expectation, mass_expectation, MultiRpl.lawInd_expectation, MultiRpl.lawInd_expectation]
  simp only [drawOfInd_fixedOutside]

private abbrev Pub := ManySpend2.AspisPublication.Publication

theorem originalWitnessTest_fixedOutside {Store SimStore Sample SimSample : Type}
    (RP : ProgProvider Unit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
      Store SimStore (MultiRpl.Seed P) Sample SimSample)
    (env : Environment AspisRR.Public (ManySpend.Witness K) Pub Bytes State Unit (MultiRpl.Seed P))
    (p : Explicit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit)
    (x0 : AspisRR.Public) (toIn : Pub → Input) (dec : LiteralByteProtocol.Decoder)
    (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
    (hok : InterpOK interp) (coins : Bank.Coins)
    (dom : Finset Bytes) (n : Nat)
    (rest : MultiCampaign.Rest P) (wallet : Law PC50) (outside : Bytes → State) :
    let test := originalWitnessTest RP env toIn dec interp hok coins () x0 p
    let replaced := MultiRpl.lawInd P dom n {rest with outside := outside} wallet
    (MultiRpl.lawInd P dom n rest wallet).mass test ≤ replaced.mass test +
      replaced.mass (campaignEscapes RP env () (forget realKDF p) dom) := by
  intro test replaced
  have h := originalWitnessTest_sha_charge RP env toIn dec interp hok coins () x0 p
    (MultiRpl.lawInd P dom n rest wallet) dom (fun d => fixedOutside dom outside d.oracle)
    (fun d => fixedOutside_agree dom outside d.oracle)
  exact h.trans_eq (congrArg₂ (· + ·)
    (lawInd_mass_fixedOutside P dom n rest wallet outside test)
    (lawInd_mass_fixedOutside P dom n rest wallet outside
      (campaignEscapes RP env () (forget realKDF p) dom)))

#print axioms lawInd_mass_fixedOutside
#print axioms originalWitnessTest_fixedOutside
end AspisE2E.F2Morning.Probe
