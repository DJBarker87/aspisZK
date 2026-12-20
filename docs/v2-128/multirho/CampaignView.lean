import Helper
import Example

noncomputable section
namespace V2.MultiRho
open PMF ZK Sound.RO Sound.RO.Exchange ZK.Hybrid ZK.Hybrid.Lazy
open ZK.Campaign ZK.Campaign.Deferred ZK.Campaign.Seeded ZK.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

open Wire Joint ProverRefine3 ProverRefine2 ZK.P15
variable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)

/-- The running counter starts at zero in each attempt. In particular both
samplers read the very same hash function at each consumed counter. -/
theorem traceFromSeed (p : Forest.Derivation.Public) (d s : Digest) (H : Hash) (i : Fin 8) :
    collect 8250 (Forest.tapes ((permSeed traceOrder e p d H s).expansion i)).2.1 =
      rustRunningTape 8250 16500 (by decide)
        (fun k : Fin (8250*2) => H (noise ++ octets (tagWord H p d s (i,0)) ++ Forest.Derivation.Extended.Schedule.le64 k.val)) := by
  let x : Observer.Expansion := fun j => expansionWord H p d s (i,j)
  refine (traceOrderLaw x).trans ?_
  suffices flattenPairs 8250 (Forest.tapes x).2.1 =
      (fun k : Fin (8250*2) => H (noise ++ octets (tagWord H p d s (i,0)) ++ Forest.Derivation.Extended.Schedule.le64 k.val)) by rw [this]
  funext k
  obtain ⟨j,rfl⟩ := (finProdFinEquiv (m := 8250) (n := 2)).surjective k
  rw [flattenPairs,Equiv.symm_apply_apply]
  have eq : (finProdFinEquiv j).val = counter j :=
    show j.2.val + 2*j.1.val = 2*j.1.val + j.2.val by omega
  rw [eq]
  rfl

variable (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
  (t : Client I V n r)

theorem runningJoint (law : PMF (Randomness (universeFor traceOrder e family w (recordAll t [])) n))
    (entropy : CSPRNGUniform law) (Q : ℕ) (budget : r ≤ Q) :
    ZK.Close (runWith traceOrder e family w (recordAll t []) law)
      (freshOn e family w (recordAll t []) (universeFor traceOrder e family w (recordAll t [])))
      (seedCost n Q 0 0) :=
  reorderDistance traceOrder e family w _ law entropy Q 0 0 (by omega)

local notation "E" => fieldEncoding
local notation "W" => wRustWitness fieldEncoding

/-- The pointwise source condition has an instance for the same adaptive
two-payment observer, with the running schedule and the P15 withdrawal. -/
theorem twoPaymentSource :
    ∃ (μ : PMF (SourceCoins E wFamily observer W))
      (actual : SourceCoins E wFamily observer W → PMF Observation),
      CSPRNGUniform μ ∧ RefinesUntilFailure E wFamily observer W actual ∧
      ZK.Close (μ.bind actual) (interact E wFamily observer start) (campaignBound 2 2 0 0) := by
  let μ : PMF (SourceCoins E wFamily observer W) := productLaw _ _
  let actual := fun z : SourceCoins E wFamily observer W =>
    executeWith traceOrder E (Deferred.oracle _ start z.1) (calls wFamily W observer) z.2
  have ok : RefinesUntilFailure E wFamily observer W actual :=
    fun z => monitoredRuns E wFamily observer W _ z.2 False
  exact ⟨μ,actual,rfl,ok,sourcePrivacy E wFamily observer W μ rfl actual ok 2 0 0 (by decide)
    (fun i => (wRustRealWitnesses E i).1)⟩

#print axioms traceFromSeed
#print axioms runningJoint
#print axioms twoPaymentSource
end V2.MultiRho
