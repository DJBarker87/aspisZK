import model4.Chronology
noncomputable section
namespace V2Model.Withdrawal
open V2 V2.ZK3 V2.SimSound3 V2.MultiRho3 V2.Sound.RO
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
attribute [local irreducible] realArith wTraceLog frozenLog observer

/-- Before the single payment the client asks all the recorded keys. -/
def logged := record observer [] []
local notation "E" => Cost2.v2EquivF_comp
def recordedRun {V : Type} {q : ℕ} (c : Client Unit V 1 q) :=
  runWith traceOrder E family honest c (productLaw (universeFor traceOrder E family honest c) 1)

theorem forClient {V : Type} {q : ℕ} (c : Client Unit V 1 q) :
    Close (recordedRun c) (interact E family c start) (V2Model.pin3PrivacyBound 1 q 0 0) := by
  rw [Live.pin3PrivacyBound_eq]
  exact runningPrivacy E family honest c (productLaw _ 1) rfl q 0 0
    (by omega) (fun i => (real i).1)

theorem recordedPrivacy :
    Close (recordedRun logged) (interact E family logged start) (V2Model.pin3PrivacyBound 1 1287 0 0) :=
  forClient logged

#print axioms recordedPrivacy
end V2Model.Withdrawal
