import d1inst.WClient
import d1inst.TClient
import d1inst.Deposit

noncomputable section
namespace V2Model.D1Inst
open V2 V2.Redirect V2.Redirect2 V2.ZK3 V2.Sound V2.Sound.RO
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2.MultiRho3 V2.SimSound3 V2.Helper3
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

def family : Bool → PublicPayment
  | false => W.request
  | true => T.request

def data : Live.HonestData family
  | false => W.honest ()
  | true => T.honest ()

def x : Keys 1 := fun _ => Chain.dig Chain.sk

def disclosure : Bool → Redirect3.Disclosure
  | false => ⟨W.request,none⟩
  | true => ⟨T.request,some (Bridge.noteSalt T.wTraceLog 444,
      Exchange.Strict.Run.encodeWords (Chain.dig Chain.recipient) ++
      Exchange.le32 600 ++ Exchange.le32 77)⟩

local notation "E" => Cost2.v2EquivF_comp
variable {V : Type} {n r : ℕ} (c : Redirect3.Dialogue Bool V n r)
def client := record (Redirect3.compile disclosure c) [] []
def actual := Live.jointCampaign (PMF.pure x) fun _ =>
  runWith traceOrder E family data (client c)
    (W.productLaw (universeFor traceOrder E family data (client c)) n)
def simulation := Live.jointCampaign (PMF.pure x) fun _ =>
  interact E family (client c) start

theorem privacy : Close (actual c) (simulation c) (pin3PrivacyBound n r 0 0) := by
  rw [Live.pin3PrivacyBound_eq]
  unfold actual simulation Live.jointCampaign
  rw [PMF.pure_bind,PMF.pure_bind]
  refine Close.map (runningPrivacy E family data (client c) (W.productLaw _ n)
    rfl r 0 0 (by omega) ?_) (fun out => (x,out))
  intro i
  cases i
  · exact (W.real ()).1
  · exact (T.real ()).1

def dialogue : Redirect3.Dialogue Bool (Redirect3.Disclosure × Wire.Result) 1 1 :=
  .ask [] fun h => .pay (decide (h.val % 2 = 0)) fun d z => .done (PMF.pure (d,z))

theorem oneRequest : Close (actual dialogue) (simulation dialogue) (pin3PrivacyBound 1 1 0 0) :=
  privacy dialogue

#print axioms privacy
#print axioms oneRequest
end V2Model.D1Inst
