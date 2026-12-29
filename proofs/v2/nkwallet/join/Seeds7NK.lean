import nkwallet.join.Bound15NK

noncomputable section
namespace V2.Coupling.NK.Seven
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open R3 R3.Stop12 AspisV2Prover f5w24_prover
open V2.Coupling.NK V2.Coupling.NK.Fourteen V2.Coupling.NK.Fourteen.Adaptive V2.Coupling.NK.Fifteen
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {K : Type} [Fintype K] (keys : PMF K)
variable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)
    (π : Equiv.Perm Observer.Expansion) (H : MultiRho3.Hash) (request : I → Request)
    (lo hi : SharedLoPoints) (other : Retry5.NK.Output → Wire.Result)
    (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))

variable (U : K → Finset Bytes) (req : K → I → Request) (rust : K → I → InputPair)
    (client : K → Wire.Client I V n r)
    (pool : ∀ x z, Pool (oracle U x (n := n) z) (rust x) lo hi)
set_option quotPrecheck false
local notation "C" => (fun x => coins (U x) n)
local notation "S" => (fun x z => sampled e π (oracle U x z) (req x) (client x) z.2)
local notation "B" => (fun x z => (reference e π (oracle U x z) (req x) (client x) z.2).map (fun y => (x, y)))
local notation "W" => (fun x z => (wallet (oracle U x z) (req x) (rust x) lo hi other (client x) z.2 []).map (fun y => (x, y)))

include large small in
/-- Charge the eight attempt seeds for each requested payment for arbitrary `n` and `r`.
Mirrors `V2.Coupling.Seven.compared` (`closeout7/Seeds7.lean`). -/
theorem compared (inc : ∀ x, Covers (U x)) (d : ℝ)
    (sim : PMF (K × V)) (bound : Close (flagged keys C S B) (sim.map some) d) :
    Close (threaded lo hi other keys U req rust client pool) sim
      (d + (R3.cost 0 (8 * n) + mismatch keys e π lo hi U req rust client)) := by
  rw [add_comm]
  refine Close.trans ?_ (continuation keys C S B W sim _ bound)
  unfold threaded patched mismatch
  simp only [serialise]
  rw [← Wire.constantMean keys (R3.cost 0 (8 * n))]
  simp only [avg, ← Finset.sum_add_distrib, ← mul_add]
  apply mixture
  intro x
  let clear := fun z : MultiRho3.Randomness (U x) n => clearSeeds ∅ (slotsOf (oracle U x z) z.2)
  have charge : Honest.chance (coins (U x) n) (fun z => ¬clear z) ≤ R3.cost 0 (8 * n) := by
    unfold clear Fourteen.Adaptive.oracle
    rw [allAttempts (U x) (inc x), Finset.card_empty]
    exact unionBound _ _
  refine Close.mono ?_ (add_le_add_left charge _)
  simp only [Honest.chance, avg, ← Finset.sum_add_distrib, ← mul_add]
  apply mixture
  intro z
  by_cases hc : clear z
  · simp only [hc, not_true_eq_false, ite_false, zero_add]
    by_cases hs : S x z
    · simp only [hs, ite_true, true_and]
      split
      · exact Close.one _ _
      next ok =>
        have fit := sufficient e π (oracle U x z) (req x) (rust x) lo hi other large small
          (client x) z.2 [] [] rfl
          (toClean _ _ _ _ _ _ _ _ _ List.nodup_nil (safe _ _ _ _ _ _ _ _ _ hc)) (not_not.mp ok)
        rw [equal e π _ _ _ _ _ _ large small _ _ _ fit]
        exact Close.same _
    · simp only [hs, ite_false, false_and]
      exact Close.same _
  · simp only [hc, not_false_eq_true, ite_true]
    exact (Close.one _ _).mono (by split <;> norm_num)

/-- General-`n, r` real client campaign comparison without fixing `n = 2^20`. -/
theorem campaign_any
    (pay : K → I → Wire.PublicPayment)
    (req : K → I → Request)
    (hpub : ∀ x j, (req x j).publicInput = (Wire.statement (pay x j)).bytes)
    (rows : K → I → Coupling.R3.Witness.Rows)
    (a : ∀ x, MultiRho3.Randomness (U x) n → Client.Hooks I)
    (calls : ∀ x z, ∃ jobs ok,
      Client.built (a x z) (pay x) (rows x) (rust x) ∧
      Client.linked (oracle U (n := n) x z) (a x z) (rust x) lo hi jobs ∧
      Client.stored (oracle U (n := n) x z) (a x z) ok)
    (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (inc : ∀ x, Covers (U x))
    (d : ℝ)
    (bound : Close (balanced e π keys U C req (fun x => mark (client x) True))
      (simulation e keys pay (fun x => mark (client x) True)) d) :
    Close (keys.bind fun x => (coins (U x) n).bind fun z =>
      (Client.drive (oracle U (n := n) x z) (a x z) other (client x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (d + (R3.cost 0 (8 * n) + discrepancy e π keys req client U rust lo hi)) := by
  choose jobs ok build link store using calls
  let pool' : ∀ x z, Pool (oracle U (n := n) x z) (rust x) lo hi :=
    fun x z => ⟨jobs x z, (a x z).plans, fun j s d' i => (link x z j s d' i).2⟩
  have h := compared keys e π lo hi other large small U req rust client pool'
    inc d (simulation e keys pay client)
    (transfer e π keys U req pay client d bound)
  unfold threaded at h
  simp only [Fourteen.Adaptive.serialise] at h
  have eq : ∀ x z, Client.drive (oracle U (n := n) x z) (a x z) other (client x) z.2 [] =
      Fourteen.Adaptive.wallet (oracle U (n := n) x z) (req x) (rust x) lo hi other (client x) z.2 [] :=
    fun x z => Client.adapt _ _ _ (req x) (hpub x) _ _ _ _ _ _ _ (build x z) (link x z) (store x z)
      _ _ _ (store x z).1
  simp only [eq]
  intro test
  exact (h test).trans
    (add_le_add_right (add_le_add_right (estimate e π keys req client U rust lo hi) _) _)

/-- For any `n ≤ 2^20`, the seed collision charge `R3.cost 0 (8 * n)` is bounded by
`seedCollisionLossNK = 1 / 2^211`. -/
theorem cost_le_seedCollisionLossNK {n : ℕ} (hn : n ≤ 2 ^ 20) :
    R3.cost 0 (8 * n) ≤ V2Model.NK.Privacy.seedCollisionLossNK := by
  unfold R3.cost V2Model.NK.Privacy.seedCollisionLossNK
  have hrad : (radix : ℝ) = (2 : ℝ) ^ 256 := by unfold radix; norm_num
  rw [hrad]
  have h8 : (8 * n : ℝ) ≤ (8 * 2 ^ 20 : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 8 hn
  have h0 : (0 : ℝ) ≤ (8 * n : ℝ) := by positivity
  have hnum : (8 * n : ℝ) * 0 + (8 * n : ℝ) * ((8 * n : ℝ) - 1) / 2 ≤
      (8 * 2 ^ 20 : ℝ) * (8 * 2 ^ 20) / 2 := by nlinarith
  have hden : (0 : ℝ) < (2 : ℝ) ^ 256 := by positivity
  calc (((8 * n : ℕ) : ℝ) * ((0 : ℕ) : ℝ) + ((8 * n : ℕ) : ℝ) * (((8 * n : ℕ) : ℝ) - 1) / 2) / (2 : ℝ) ^ 256
      = ((8 * n : ℝ) * 0 + (8 * n : ℝ) * ((8 * n : ℝ) - 1) / 2) / (2 : ℝ) ^ 256 := by push_cast; rfl
    _ ≤ ((8 * 2 ^ 20 : ℝ) * (8 * 2 ^ 20) / 2) / (2 : ℝ) ^ 256 := div_le_div_of_nonneg_right hnum hden.le
    _ ≤ 1 / (2 : ℝ) ^ 211 := by norm_num

#print axioms compared
#print axioms campaign_any
#print axioms cost_le_seedCollisionLossNK
end V2.Coupling.NK.Seven
