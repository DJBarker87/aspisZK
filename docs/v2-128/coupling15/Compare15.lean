import Domain15
import Client14
noncomputable section
namespace V2.Coupling.Fifteen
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

variable {K I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
  (π : Equiv.Perm Observer.Expansion) (H : MultiRho3.Hash)
  (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))

def requests (j : I) := Online.request (w j)

attribute [local irreducible] permSeed Online.fill MultiRho3.logOf Wire.serialise

theorem reference_eq (t : Client I V n r) (s : Fin n → Digest) :
    reference e π H (requests family w) t s = executeWith π e H (calls family w t) s := by
  unfold calls
  induction t with
  | done => rfl
  | ask key k ih => exact ih _ _
  | pay j k ih =>
    rw [Fourteen.Adaptive.reference,Wire.client,instantiate,executeWith,visitEq]
    exact ih _ _

theorem simulation_eq (t : Client I V n r) (h : Store) :
    Fourteen.Adaptive.ideal e family t h = interact12 e family t h := by
  induction t generalizing h with
  | done => rfl
  | ask b k ih => simp only [Fourteen.Adaptive.ideal,interact12,ih]
  | pay j k ih =>
    rw [Fourteen.Adaptive.ideal,interact12]
    apply congrArg (PMF.bind _)
    funext z
    exact ih _ _

variable [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → PublicPayment)
    (valid : ∀ x j, ValidTrace (Payment.Pin3.relation (statement (pay x j)).statement D))
    (client : K → Client I V nMax r) (U : K → Finset Bytes)
local notation "W" => Twelve.payment e D pay valid
local notation "R" => (fun x => requests (pay x) (W x))
local notation "C" => (fun x => coins (U x) nMax)

-- The model hypothesis is discharged for each conditional payment family.
theorem balancedBound (budget : r ≤ rMax)
    (cover : ∀ x, universeFor π e (pay x) (W x) (client x) ⊆ U x) :
    Close (balanced e π keys U C R client) (simulation e keys pay client) (620901/10^45) := by
  apply PrivateDraws.constant
  intro x
  have b := larger π e (pay x) (W x) (client x) (U x) (cover x) (C x) rfl
    (2^96) nMax nMax budget (fun j =>
      realArith_isRealMasked e (statement (pay x j)) _ (R3.Witness.normalised
        (rows D pay valid x j)) (rustActOf (statement (pay x j)).statement _))
  intro test
  have a := (b (fun z => test (x,z))).trans owner_campaignBound_enclosure.2.le
  simp only [seededRun,PMF.bind_bind] at a
  simp only [PMF.bind_bind,PMF.bind_map,reference_eq,simulation_eq]
  exact a

local notation "T" => (fun x => mark (client x) True)
def table (extra : K → Finset Bytes) (x : K) :=
  (R3.available (universeFor π e (pay x) (W x) (T x) ∪ extra x)).choose

variable (extra : K → Finset Bytes) (rust : K → I → InputPair) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result)
local notation "S" => table e π D pay valid client extra

theorem wallet (pool : ∀ x z, Pool (Fourteen.Adaptive.oracle S x (n := nMax) z) (rust x) lo hi)
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi)) (budget : r ≤ rMax) :
    Close (threaded lo hi other keys S R rust client pool)
      (simulation e keys pay client)
      (620901/10^45 + (1 / 2^211 + Fourteen.Adaptive.mismatch keys e π lo hi S R rust client)) := by
  refine walletBound e π keys S R pay client rust lo hi other pool large small ?_ rfl ?_
  · exact fun x => (R3.available (universeFor π e (pay x) (W x) (T x) ∪ extra x)).choose_spec.2
  · exact balancedBound e π keys D pay valid T S budget
      (fun x => Finset.subset_union_left.trans (R3.available (universeFor π e (pay x) (W x) (T x) ∪ extra x)).choose_spec.1)

#print axioms reference_eq
#print axioms simulation_eq
#print axioms balancedBound
#print axioms wallet
end V2.Coupling.Fifteen
