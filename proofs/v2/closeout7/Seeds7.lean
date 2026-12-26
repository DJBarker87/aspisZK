import ClientTenBound15

noncomputable section
namespace V2.Coupling.Seven
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open R3 R3.Stop12 AspisV2Prover f5w24_prover
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2.Coupling.Fourteen.Adaptive
variable {K : Type} [Fintype K] (keys : PMF K)
variable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)
    (π : Equiv.Perm Observer.Expansion) (H : MultiRho3.Hash) (request : I → Request)
    (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi))

variable (U : K → Finset Bytes) (req : K → I → Request) (rust : K → I → InputPair)
    (client : K → Wire.Client I V n r)
    (pool : ∀ x z, Pool (oracle U x (n := n) z) (rust x) lo hi)
set_option quotPrecheck false
local notation "C" => (fun x => coins (U x) n)
local notation "S" => (fun x z => sampled e π (oracle U x z) (req x) (client x) z.2)
local notation "B" => (fun x z => (reference e π (oracle U x z) (req x) (client x) z.2).map (fun y => (x,y)))
local notation "W" => (fun x z => (wallet (oracle U x z) (req x) (rust x) lo hi other (client x) z.2 []).map (fun y => (x,y)))

include large small in
/-- Charge the eight attempt seeds for each requested payment. -/
theorem compared (inc : ∀ x, Covers (U x)) (d : ℝ)
    (sim : PMF (K × V)) (bound : Close (flagged keys C S B) (sim.map some) d) :
    Close (threaded lo hi other keys U req rust client pool) sim
      (d + (R3.cost 0 (8*n) + mismatch keys e π lo hi U req rust client)) := by
  rw [add_comm]
  refine Close.trans ?_ (continuation keys C S B W sim _ bound)
  unfold threaded patched mismatch
  simp only [serialise]
  rw [← Wire.constantMean keys (R3.cost 0 (8*n))]
  simp only [avg,← Finset.sum_add_distrib,← mul_add]
  apply mixture
  intro x
  let clear := fun z : MultiRho3.Randomness (U x) n => clearSeeds ∅ (slotsOf (oracle U x z) z.2)
  have charge : Honest.chance (coins (U x) n) (fun z => ¬clear z) ≤ R3.cost 0 (8*n) := by
    unfold clear Fourteen.Adaptive.oracle
    rw [allAttempts (U x) (inc x),Finset.card_empty]
    exact unionBound _ _
  refine Close.mono ?_ (add_le_add_left charge _)
  simp only [Honest.chance,avg,← Finset.sum_add_distrib,← mul_add]
  apply mixture
  intro z
  by_cases hc : clear z
  · simp only [hc,not_true_eq_false,ite_false,zero_add]
    by_cases hs : S x z
    · simp only [hs,ite_true,true_and]
      split
      · exact Close.one _ _
      next ok =>
        have fit := sufficient e π (oracle U x z) (req x) (rust x) lo hi other large small
          (client x) z.2 [] [] rfl
          (toClean _ _ _ _ _ _ _ _ _ List.nodup_nil (safe _ _ _ _ _ _ _ _ _ hc)) (not_not.mp ok)
        rw [equal e π _ _ _ _ _ _ large small _ _ _ fit]
        exact Close.same _
    · simp only [hs,ite_false,false_and]
      exact Close.same _
  · simp only [hc,not_false_eq_true,ite_true]
    exact (Close.one _ _).mono (by split <;> norm_num)

#print axioms compared
end V2.Coupling.Seven
