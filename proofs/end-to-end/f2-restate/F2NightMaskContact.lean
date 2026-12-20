import F2NightMaskTape
import F2NightPackContact

/-! Run the fixed-width tape at the original first-contact gate. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Night

open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealWitnessGame
open AspisRR.RealSimSplit AspisRR.RealAssemble AspisWX
open AspisE2E.F2Count (Journal)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R15.ExactTowerBase (M31Exact)
open AspisR1 AspisRRFastDec M31RetryOutputFiber
open AspisPool.AlgorithmicCircleDecoderV7 AspisWideTower

def maskPreparedAt (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact)
    (coins : Bank.Coins) : (DensePreparedOutput × Nat) × MaskWork × WidePackWork :=
  match parsed with
  | none => (((⟨.ret none, 0, 0, 0, 0, 0⟩, fun _ => 0, 0), 0),
      MaskWork.ofTests 0, WidePackWork.ofPacks 0)
  | some decoded =>
    let tape := maskTape 21377328 coins
    ((samplerPreparedSome charge sym decoded W tape.1.1, tape.1.2), tape.2)

attribute [local irreducible] samplerPreparedSome maskTape meteredTowerTape

theorem maskPreparedAt_spec (charge : BasisCharge) (sym : EncoderCharge)
    (parsed : Option (R0P.Public M31Exact)) (W : Fin 29 → InitialWord WideExact) (coins : Bank.Coins) :
    maskPreparedAt charge sym parsed W coins =
      let prior := towerPreparedAt charge sym parsed W coins
      (prior.1, MaskWork.ofTests prior.2.1, prior.2.2) := by
  cases parsed with
  | none => rfl
  | some decoded => simp only [maskPreparedAt, towerPreparedAt, maskTape_eq]

variable {Secrets Public Witness Request Publication Store SimStore Seed Sample SimSample Ctx : Type}
variable {Statement Nullifier : Type}
variable (V : PublicParser Public Statement Nullifier)
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx
  Store SimStore Seed Sample SimSample)
variable (toIn : Publication → Input) (D : LiteralByteProtocol.Decoder) (coins : Bank.Coins)

def maskContact (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (DenseContactResult Public × Nat) × MaskWork × WidePackWork :=
  let missed := ((⟨(.ret [], (0, 0), 0, 0, 0), fun _ => 0, 0⟩, 0),
    MaskWork.ofTests 0, WidePackWork.ofPacks 0)
  match firstContactPos RP.base V (entries z.1.journal) with
  | none => missed
  | some pos =>
    match (entries z.1.journal)[pos]? with
    | some (.event (.submitted _ pub true)) =>
      let parsed := SemanticPublicWire.parsePublic (toIn pub).statement.pubBytes
      let W := recoveredWords toIn D (cTbl z.1.journal (pos + 1)) pub
      let measured := maskPreparedAt charge sym parsed W coins
      ((renderSamplerContact RP pub measured.1.1, measured.1.2), measured.2)
    | _ => missed

attribute [local irreducible] maskPreparedAt towerPreparedAt recoveredWords SemanticPublicWire.parsePublic

theorem maskContact_spec (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    maskContact V RP toIn D coins charge sym z =
      let prior := towerContact V RP toIn D coins charge sym z
      (prior.1, MaskWork.ofTests prior.2.1, prior.2.2) := by
  unfold maskContact towerContact
  cases h : firstContactPos RP.base V (entries z.1.journal) with
  | none => rfl
  | some pos =>
    obtain ⟨_, pub, _, hx, _⟩ := firstContactPos_spec RP.base V (entries z.1.journal) pos h
    simp only [hx, maskPreparedAt_spec]

attribute [local irreducible] maskContact towerContact retryContact samplerContact denseContact

theorem maskContact_dense (charge : BasisCharge) (sym : EncoderCharge)
    (z : Journal Public Request Publication Bytes State Ctx Store SimStore × List Public) :
    (maskContact V RP toIn D coins charge sym z).1.1 = denseContact V RP toIn D coins charge sym z := by
  rw [maskContact_spec, towerContact_spec,
    (retryContact_spec V RP toIn D coins charge sym z).1,
    (samplerContact_spec V RP toIn D coins charge sym z).1]

#print axioms maskPreparedAt_spec
#print axioms maskContact_spec
#print axioms maskContact_dense

end AspisE2E.F2Night
