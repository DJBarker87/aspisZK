import model4.Normal
import model4.Source

noncomputable section
namespace V2Model.Withdrawal
open V2 V2.Sound V2.Sound.RO V2.ZK3 V2.ZK3.Honest
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2.MultiRho3
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

def envelope : Exchange.Strict.Run.Envelope := ⟨1, fun _ => 187, ⟨0, by decide⟩⟩

def request : PublicPayment where
  data := pay
  valid := publicValid
  envelope := envelope
  fingerprints := fun _ => 0

def family : Unit → PublicPayment := fun _ => request
def acts : Unit → ActiveFn := fun _ =>
  Helper3.rustActOf (statement request).statement (coeffWitness wTraceLog)

local notation "E" => Cost2.v2EquivF_comp
attribute [local irreducible] wTraceLog realArith

def honest : ∀ i, V2.ZK3.Campaign.Seeded.Online.Witness (statement (family i)) :=
  fun _ => ⟨Geom.v2Geometry, ⟨wTraceLog, normalValid⟩,
    fun _ _ _ _ => ⟨0,0,0,((0,0),(0,0)),0,0,0⟩,
    realArith E (statement request) (coeffWitness wTraceLog) (acts ())⟩

theorem real : RealWitnesses E family honest acts := by
  intro i
  cases i
  refine ⟨⟨wTraceCoeff_normal,rfl⟩,?_⟩
  exact Helper3.validPayment_of_valid_rustSkipOnPole (statement request) Geom.v2Geometry
    ⟨wTraceLog,normalValid⟩

def once : Client Unit Wire.Result 1 0 :=
  .pay () fun result => .done (PMF.pure result)

def draws := universeFor traceOrder E family honest once
def oneRun := runWith traceOrder E family honest once (productLaw draws 1)

theorem singlePayment : V2.ZK3.Close oneRun (interact E family once start)
    (campaignBound 1 0 0 0) :=
  runningPrivacy E family honest once (productLaw draws 1) rfl 0 0 0 (by decide)
    (fun i => (real i).1)

#print axioms real
#print axioms singlePayment
end V2Model.Withdrawal
