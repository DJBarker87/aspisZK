import model4.Translated
import model4.Recorded
import model4.Ledger

noncomputable section
namespace V2Model.Model4
open V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security V2.Sound.Geom V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire V2.SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {h m n Q k U : ℕ}
    {d : Schedule h m}
    {build : Public h m → Live.Plan I V n Q k}
    {ownerMeter : Meter h m k (Live.Tape n Q)}
    {nfMeter : WorkMeter (Keys h × Live.Tape n Q) NullifierPair}
    {saltMeter : WorkMeter (Keys h × Live.Tape n Q) SaltCollisionPair}
    (S : Live.Setting d build)
    (W : Live.WorkAccounting d build (Live.derivedLedgerOfTape S) S.dupClaim
      ownerMeter nfMeter saltMeter U)
    (keyLaw : PMF (Keys h))
    (C : Live.CryptoAssumptions v2FaerieSaltSpec ownerMeter nfMeter saltMeter)
include W C

theorem runningMarginal (M : Live.RunningModellingPremises d build S.honestData keyLaw) :
    Close ((Live.runningCampaign keyLaw d build S.honestData M.seedLaw).map Prod.snd)
      ((Live.simCampaign keyLaw d build).map Prod.snd) (Joint.campaignBound n Q 0 0) := by
  rw [← Live.pin3PrivacyBound_eq]
  exact Close.map (V2Model.secure S W keyLaw M C).2.2.1 Prod.snd

theorem sourceMarginal (M : Live.SourceModellingPremises d build S.honestData keyLaw) :
    Close ((Live.sourceCampaign keyLaw d build S.honestData M.srcLaw M.actual).map Prod.snd)
      ((Live.simCampaign keyLaw d build).map Prod.snd) (Joint.campaignBound n Q 0 0) := by
  rw [← Live.pin3PrivacyBound_eq]
  exact Close.map (V2Model.secure_source S W keyLaw M C).2.2.1 Prod.snd

#print axioms runningMarginal
#print axioms sourceMarginal
#print axioms V2Model.secure
#print axioms V2Model.secure_source
#print axioms V2Model.secure_translated
#print axioms Withdrawal.traceValid
#print axioms Withdrawal.singlePayment
#print axioms Withdrawal.recordedPrivacy
#print axioms Withdrawal.ledgerIff
#print axioms Withdrawal.initialBinding
#print axioms Withdrawal.fullFormat
#print axioms Withdrawal.acceptance
#print axioms Faerie.wire
end V2Model.Model4
