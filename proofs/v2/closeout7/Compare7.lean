import Seeds7
noncomputable section
namespace V2.Coupling.Seven
open Fifteen
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Twelve Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire Wire.Joint Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000


def distance (n r : ℕ) : ℝ := campaignBound n r 0 0 + R3.cost 0 (8*n)

theorem distance_single : distance 1 0 ≤ 620901 / 10^45 + 1 / 2^211 := by
  refine add_le_add ((campaignBound_mono ?_ ?_ ?_ ?_).trans owner_campaignBound_enclosure.2.le) ?_
  all_goals norm_num [R3.cost, radix]

variable {K I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
  (π : Equiv.Perm Observer.Expansion)
variable [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → PublicPayment)
    (valid : ∀ x j, ValidTrace (Payment.Pin3.relation (statement (pay x j)).statement D))
    (client : K → Client I V n r) (U : K → Finset Bytes)
local notation "W" => Twelve.payment e D pay valid
local notation "R" => (fun x => requests (pay x) (W x))
local notation "C" => (fun x => coins (U x) n)

-- The model hypothesis is discharged for each conditional payment family.
theorem balanced7
    (cover : ∀ x, universeFor π e (pay x) (W x) (client x) ⊆ U x) :
    Close (balanced e π keys U C R client) (simulation e keys pay client) (campaignBound n r 0 0) := by
  apply PrivateDraws.constant
  intro x
  have b := larger π e (pay x) (W x) (client x) (U x) (cover x) (C x) rfl
    r 0 0 (by simp) (fun j =>
      realArith_isRealMasked e (statement (pay x j)) _ (R3.Witness.normalised
        (rows D pay valid x j)) (rustActOf (statement (pay x j)).statement _))
  intro test
  have a := b (fun z => test (x,z))
  simp only [seededRun,PMF.bind_bind] at a
  simp only [PMF.bind_bind,PMF.bind_map,reference_eq,simulation_eq]
  exact a

local notation "T" => (fun x => mark (client x) True)
def walletTable (extra : K → Finset Bytes) (x : K) :=
  (R3.available (universeFor π e (pay x) (W x) (T x) ∪ extra x)).choose

variable (extra : K → Finset Bytes) (rust : K → I → InputPair) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result)
local notation "S" => walletTable e π D pay valid client extra

theorem comparison (pool : ∀ x z, Pool (Fourteen.Adaptive.oracle S x (n := n) z) (rust x) lo hi)
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    Close (threaded lo hi other keys S R rust client pool)
      (simulation e keys pay client)
      (campaignBound n r 0 0 + (R3.cost 0 (8*n) + Fourteen.Adaptive.mismatch keys e π lo hi S R rust client)) := by
  refine compared keys e π lo hi other large small S R rust client pool ?_ _ _
    (transfer e π keys S R pay client _ ?_)
  · exact fun x => (R3.available (universeFor π e (pay x) (W x) (T x) ∪ extra x)).choose_spec.2
  · exact balanced7 e π keys D pay valid T S
      (fun x => Finset.subset_union_left.trans (R3.available (universeFor π e (pay x) (W x) (T x) ∪ extra x)).choose_spec.1)


#print axioms distance_single
#print axioms comparison
end V2.Coupling.Seven
