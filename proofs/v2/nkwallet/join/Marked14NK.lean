import nkwallet.join.Parallel14NK

noncomputable section
namespace V2.Coupling.NK.Fourteen.Adaptive
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open R3 R3.Stop12 AspisV2Prover f5w24_prover
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

-- Any continuation at the exceptional mark costs nothing beyond the
-- comparison with an ideal distribution supported on some.
variable {K A : Type} [Fintype K] {Z : K → Type} [∀ x, Fintype (Z x)]
  (keys : PMF K) (laws : ∀ x, PMF (Z x)) (ok : ∀ x, Z x → Prop)
  (a b : ∀ x, Z x → PMF A)

def flagged := keys.bind fun x => (laws x).bind fun z =>
  if ok x z then (a x z).map some else PMF.pure none

def patched := keys.bind fun x => (laws x).bind fun z =>
  if ok x z then a x z else b x z

theorem continuation (sim : PMF A) (d : ℝ)
    (h : Close (flagged keys laws ok a) (sim.map some) d) :
    Close (patched keys laws ok a b) sim d := by
  intro test
  let check (v : Bool) (y : Option A) := y.elim (PMF.pure v) test
  have bound (v : Bool) := h (check v)
  simp only [PMF.bind_map,Function.comp_def,check,Option.elim_some] at bound
  have bracket :
      yes ((flagged keys laws ok a).bind (check false)) ≤
        yes ((patched keys laws ok a b).bind test) ∧
      yes ((patched keys laws ok a b).bind test) ≤
        yes ((flagged keys laws ok a).bind (check true)) := by
    unfold flagged patched
    simp only [PMF.bind_bind,yes_bind]
    constructor <;> apply Wire.meanMono <;> intro x <;> apply Wire.meanMono <;> intro z
    · by_cases hz : ok x z
      · simp [hz,PMF.bind_map,Function.comp_def,check]
      · simp only [hz,ite_false,PMF.pure_bind,check,Option.elim_none]
        simp [yes]
    · by_cases hz : ok x z
      · simp [hz,PMF.bind_map,Function.comp_def,check]
      · simp only [hz,ite_false,PMF.pure_bind,check,Option.elim_none]
        simpa [yes] using SimSound3.yes_le_one ((b x z).bind test)
  exact abs_le.mpr ⟨(abs_le.mp (bound false)).1.trans (sub_le_sub_right bracket.1 _),
    (sub_le_sub_right bracket.2 _).trans (abs_le.mp (bound true)).2⟩

variable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)
    (π : Equiv.Perm Observer.Expansion) (H : MultiRho3.Hash) (request : I → Request)
    (lo hi : SharedLoPoints) (other : Retry5.NK.Output → Wire.Result)
    (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))

def sampled : {n r : ℕ} → Wire.Client I V n r → (Fin n → Digest) → Prop
  | _,_,.done _,_ => True
  | _,_,.ask k f,s => sampled (f (H k)) s
  | _,_,.pay j f,s =>
    let ans := model e π H request j (s 0)
    ans ≠ .failedSeed ∧ sampled (f ans) (Fin.tail s)

variable (U : K → Finset Bytes) (req : K → I → Request) (rust : K → I → InputPair)
    (client : K → Wire.Client I V n r)
    (pool : ∀ x z, Pool (oracle U x (n := n) z) (rust x) lo hi)
set_option quotPrecheck false
local notation "C" => (fun x => coins (U x) n)
local notation "S" => (fun x z => sampled e π (oracle U x z) (req x) (client x) z.2)
local notation "B" => (fun x z => (reference e π (oracle U x z) (req x) (client x) z.2).map (fun y => (x,y)))
local notation "W" => (fun x z => (wallet (oracle U x z) (req x) (rust x) lo hi other (client x) z.2 []).map (fun y => (x,y)))
local notation "P" => (fun x z => accurate e π (oracle U x z) (req x) (rust x) lo hi (client x) z.2)

def mismatch := avg keys fun x => Honest.chance (coins (U x) n) fun z => S x z ∧ ¬P x z

include large small in
theorem composed (inc : ∀ x, Covers (U x)) (size : n = 2^20)
    (sim : PMF (K × V)) (d : ℝ) (bound : Close (flagged keys C S B) (sim.map some) d) :
    Close (threaded lo hi other keys U req rust client pool) sim
      (d + (1 / 2^211 + mismatch keys e π lo hi U req rust client)) := by
  rw [add_comm]
  refine Close.trans ?_ (continuation keys C S B W sim _ bound)
  unfold threaded patched mismatch
  simp only [serialise]
  rw [← Wire.constantMean keys (1/2^211)]
  simp only [avg,← Finset.sum_add_distrib,← mul_add]
  apply mixture
  intro x
  let clear := fun z : MultiRho3.Randomness (U x) n => clearSeeds ∅ (slotsOf (oracle U x z) z.2)
  have charge : Honest.chance (coins (U x) n) (fun z => ¬clear z) ≤ 1/2^211 := by
    unfold clear oracle
    rw [allAttempts (U x) (inc x),Finset.card_empty]
    refine (unionBound _ _).trans ?_
    rw [size]
    exact emptyCampaign.le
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

#print axioms continuation
#print axioms composed
end V2.Coupling.NK.Fourteen.Adaptive
