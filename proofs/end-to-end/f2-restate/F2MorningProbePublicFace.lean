import F2MorningCountedPublicFace
import F2MorningFirstContactKdfProbe

/-! The KDF-only first-contact scan observes only the publication's
public statement and the replay packet, not the provider's private fields. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisWX
open AspisRR.RealStatement
open AspisE2E.F2Count
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1 AspisWideTower CompPoly AspisRRFastDec
open AspisR1.OraclePortStoredExperimentC4 (Input)

variable {Secrets Witness Req Pub Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
variable (RP RP' : ProgProvider Secrets AspisRR.Public Witness Req Pub Bytes State Ctx
    Store SimStore Seed Sample SimSample)
variable (V : PublicParser AspisRR.Public Statement Nullifier)
variable (toIn : Pub → Input) (D : LiteralByteProtocol.Decoder)
variable (interp : Array (WideExact × WideExact) → Option (CBivariate WideExact))
variable (hok : InterpOK interp) (coins : Bank.Coins)

/-- Every query and refusal of the exact probe is unchanged. -/
theorem contactExt_public_face
    (hf : RP.base.publicationStatement = RP'.base.publicationStatement)
    (packet : Journal AspisRR.Public Req Pub Bytes State Ctx Store SimStore × List AspisRR.Public) :
    contactExt V toIn D interp hok coins RP packet =
      contactExt V toIn D interp hok coins RP' packet := by
  unfold contactExt contactScan
  rw [firstContactPos_eq_of_pubStmt RP.base V RP'.base hf]

#print axioms contactExt_public_face
end AspisE2E.F2Morning.Probe
