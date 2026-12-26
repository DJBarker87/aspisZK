import Log7
noncomputable section
namespace V2.Coupling.R3
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000


open AspisV2Prover f5w24_prover Wire.Joint
variable {I V : Type} {n r : ℕ}
  (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
  (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))
  (input : I → InputPair) (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
  (H : MultiRho3.Hash)

-- Test only reached payments. Each comparison concerns one translated trial
-- and the same tape and log as the monitored client.
def passing : {n r : ℕ} → Client I V n r → Masters n → Prop
  | _,_,.done _,_ => True
  | _,_,.ask k f,s => passing (f (H k)) s
  | _,_,.pay j f,s =>
    let c := Online.request (w j)
    let b := bundle π e H c (s 0)
    let z := Wire.serialise (visit e H c b 7 le_rfl)
    AtLive e b (MultiRho3.logOf e H c b) (trial H (input j).pub (input j).trace (s 0) lo hi) ∧
      (z ≠ .failedSeed → passing (f z) (Fin.tail s))

variable (t : Client I V n r) (s : Masters n)
  (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
  (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))

theorem allPass (steps : Local π e family w input lo hi) :
    passing π e family w input lo hi H t s := by
  induction t with
  | done => trivial
  | ask _ _ ih => exact ih _ _
  | pay _ _ ih => rw [passing]; exact ⟨steps _ _ _,fun _ => ih _ _⟩

include hl hh in
theorem branchPath (good : passing π e family w input lo hi H t s) :
    executeWith π e H (calls family w (monitor t False)) s =
      (play input other H t s).map some ∨
    executeWith π e H (calls family w (monitor t False)) s = PMF.pure none := by
  unfold calls
  induction t with
  | done => left; simp only [monitor,client,instantiate,executeWith,ite_false,play]
  | ask k f ih =>
    simp only [monitor,client,instantiate,executeWith,play]
    exact ih _ _ good
  | pay j f ih =>
    rw [passing] at good
    let c := Online.request (w j)
    let b := bundle π e H c (s 0)
    let z := Wire.serialise (visit e H c b 7 le_rfl)
    have m : Matches z (driver H (input j).pub (input j).trace (s 0)) := by
      unfold z
      rw [visitEq]
      exact stopped _ _ _ _ good.1 _ (running _ _ _ _ lo hi hl hh)
    simp only [monitor,client,instantiate,executeWith,play,false_or]
    change executeWith π e H (calls family w (monitor (f z) (z = .failedSeed))) _ =
      _ ∨ executeWith π e H (calls family w (monitor (f z) (z = .failedSeed))) _ = _
    by_cases bad : z = .failedSeed
    · right
      rw [propext (iff_true_intro bad)]
      exact marked π e family w H (f z) (Fin.tail s)
    have eq := (project other z _ m).resolve_right bad
    rw [propext (iff_false_intro bad),← eq]
    exact ih _ _ (good.2 bad)

variable (z : Ledger) (S : Finset Bytes)
local notation "repeatAt" => repeatSeed family input lo hi other t z S
local notation "realAt" => runWallet family input lo hi other t z S
local notation "markedAt" => markedRun π e family w input lo hi other t z S

def residual (u : MultiRho3.Randomness S n) :=
  ¬ repeatAt u ∧ checked π e family w t S u ≠ PMF.pure none ∧
    ¬ passing π e family w input lo hi (Deferred.oracle S start u.1) t u.2

local notation "miss" => residual π e family w input lo hi other t z S

theorem zeroResidual (steps : Local π e family w input lo hi) : chance (coins S n) miss = 0 := by
  simp only [chance,residual,allPass π e family w input lo hi _ t _ steps,not_true_eq_false,
    and_false,ite_false,constantMean]

include hl hh in
theorem walletDriver (old : z.Nodup) (inc : Covers S) :
    Close ((coins S n).bind realAt)
      ((coins S n).bind fun u => play input other (Deferred.oracle S start u.1) t u.2)
      (birthday (reserved z).card (8*n)) := by
  refine Close.mono ?_ (reservationBound family input lo hi other t z S inc)
  apply mixture
  intro u
  split
  · exact Close.one _ _
  next good =>
    have ok := toClean input _ lo hi other _ t u.2 z old (not_not.mp good)
    unfold runWallet
    rw [agree _ _ _ _ _ _ hl hh t _ _ ok]
    exact Close.same _

include hl hh in
theorem separate (old : z.Nodup) (inc : Covers S) (sub : universeFor π e family w t ⊆ S)
    (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) (mask : Masked e family w) :
    Close ((coins S n).bind realAt) (interact e family t start)
      (campaignBound n q k p + birthday (reserved z).card (8*n) + chance (coins S n) miss) := by
  let both := fun u => if miss u then PMF.pure none else markedAt u
  have ok (u) : both u = (realAt u).map some ∨ both u = PMF.pure none := by
    unfold both markedRun
    split
    · exact .inr rfl
    next h =>
      split
      · exact .inr rfl
      next nr =>
        by_cases privateFailure : checked π e family w t S u = PMF.pure none
        · exact .inr privateFailure
        have cleanRun := toClean input _ lo hi other _ t u.2 z old (not_not.mp nr)
        unfold runWallet
        rw [agree _ _ _ _ _ _ hl hh t _ _ cleanRun]
        exact branchPath π e family w input lo hi other _ t u.2 hl hh
          (by by_contra fail; exact h ⟨nr,privateFailure,fail⟩)
  apply replaceFailure _ _ _ _ _ ok
  rw [add_comm,add_comm (campaignBound n q k p)]
  refine Close.trans (q := (coins S n).bind markedAt) ?_ (Close.trans ?_
    (comparable π e family w t S sub q k p budget mask))
  · apply mixture
    intro u
    unfold both
    split
    · exact Close.one _ _
    · exact Close.same _
  · refine Close.mono ?_ (reservationBound family input lo hi other t z S inc)
    apply mixture
    intro u
    unfold markedRun
    split
    · exact Close.one _ _
    · exact Close.same _

#print axioms allPass
#print axioms branchPath
#print axioms zeroResidual
#print axioms walletDriver
#print axioms separate
end V2.Coupling.R3
