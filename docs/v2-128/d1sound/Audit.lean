import model4.Redirect3
import d1sound.Enclosure
import d1sound.Links
import model4.Wire

noncomputable section
namespace V2Model
open V2.Sound V2.Sound.IOP V2.ZK3
open scoped Classical V2.Sound.Concrete

theorem privacyD1_96 :
    let x := pin3PrivacyBound (2 ^ 20) (2 ^ 96) 0 0
    620900 / 10 ^ 45 < x ∧ x < 620901 / 10 ^ 45 ∧ x < 1 / (2 : ℝ)^130 := by
  rw [Live.pin3PrivacyBound_eq]
  obtain ⟨lo,hi⟩ := V2.ZK3.Campaign.Seeded.Online.Wire.Joint.zeroAllowancesD1
  exact ⟨lo,hi,hi.trans (by norm_num)⟩

#print axioms privacyD1_96
#print axioms Redirect3.d1Payments

theorem liveMasksD1 :
    1023 + 2 * (((List.range 1024).filter V2.ZK3.Concrete.inactive).length - 1) = 2643 := by
  rw [V2.ZK3.Concrete.inactiveSize]

#print axioms Faerie.wire
#print axioms Faerie.rejectOld

#print axioms liveMasksD1
#print axioms V2.ZK3.Concrete.sizeFree
#print axioms V2.ZK3.Concrete.activeSize
#print axioms Pin3.layout
#print axioms Pin3.traceAtNodes
#print axioms Pin3.helperAtNodes
#print axioms Pin3.dAtNodes
#print axioms Pin3.campaign
#print axioms Payment.Pin3.compareBound
#print axioms Payment.Pin3.numeratorBound
#print axioms Payment.Pin3.validD1_iff
#print axioms Payment.Pin3.extractTrace
#print axioms Bridge.derivedSalts
#print axioms Bridge.spendOfAir
#print axioms Bridge.entry_valid
#print axioms V2.Campaign.Pin3.runCost
#print axioms V2.Campaign.Pin3.recoverBatch
#print axioms Live.allBatches
#print axioms Live.replayValid
#print axioms Live.explained_valid
#print axioms Live.general_diverted_hit
#print axioms V2.MultiRho3.runningPrivacy
#print axioms Redirect3.Pin.privacy
#print axioms Redirect3.Pin.simulate
#print axioms Redirect3.Pin.ledgerValid
#print axioms Redirect3.Pin.sound
#print axioms secureD1Adaptive
#check @secureD1Adaptive
end V2Model
