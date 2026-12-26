import LedgerLaw
import Charge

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
attribute [local irreducible] scope

variable {I V : Type} {n r : ℕ} (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
  (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))
  (input : I → InputPair) (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
  (t : Client I V n r) (z : Ledger) (S : Finset Bytes)

def digestAt (H : MultiRho3.Hash) (j : I) := H (List.ofFn (statement (family j)).bytes.bytes)

def repeatSeed (u : MultiRho3.Randomness S n) :=
  let H := Deferred.oracle S start u.1
  ¬ noRepeat input (digestAt family H) lo hi other H t u.2 z

theorem reservationBound (inc : Covers S) :
    chance (coins S n) (repeatSeed family input lo hi other t z S) ≤
      birthday (reserved z).card (8*n) := by
  rw [← allAttempts S inc]
  apply meanMono
  intro u
  split_ifs with h h'
  · exact le_rfl
  · exact False.elim (h (safe _ _ _ _ _ _ _ _ _ (not_not.mp h')))
  all_goals norm_num

def runWallet (u : MultiRho3.Randomness S n) :=
  let H := Deferred.oracle S start u.1
  execute input (digestAt family H) lo hi other H t u.2 z

def checked (u : MultiRho3.Randomness S n) :=
  executeWith π e (Deferred.oracle S start u.1) (calls family w (monitor t False)) u.2

def markedRun (u : MultiRho3.Randomness S n) :=
  if repeatSeed family input lo hi other t z S u then PMF.pure none else checked π e family w t S u

def RefinesUntilFailure (real : MultiRho3.Randomness S n → PMF V) :=
  ∀ u, markedRun π e family w input lo hi other t z S u = (real u).map some ∨
    markedRun π e family w input lo hi other t z S u = PMF.pure none

theorem extendMonitor (old : z.Nodup)
    (hl : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (steps : Local π e family w input lo hi) :
    RefinesUntilFailure π e family w input lo hi other t z S
      (runWallet family input lo hi other t z S) := by
  intro u
  unfold markedRun
  split
  · exact Or.inr rfl
  next h =>
    let H := Deferred.oracle S start u.1
    have ok := toClean input (digestAt family H) lo hi other H t u.2 z old (not_not.mp h)
    unfold runWallet
    rw [agree _ _ _ _ _ _ hl hh t _ _ ok]
    exact adaptive π e family w input other lo hi hl hh steps H t u.2

theorem comparable (sub : universeFor π e family w t ⊆ S)
    (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) (mask : Masked e family w) :
    Close ((coins S n).bind (checked π e family w t S))
      ((interact e family t start).map some) (campaignBound n q k p) := by
  let u := monitor t False
  let g := compileWith π e (calls family w u)
  let D := universeFor π e family w u
  have foot : scope g ⊆ D := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have inc : D ⊆ S := by unfold D u; rw [sameDomain]; exact sub
  let run := fun U => (coins U n).bind (checked π e family w t U)
  have equal (U : Finset Bytes) (hu : scope g ⊆ U) :
      run U = ((uniformOfFintype (Table U)).bind fun a =>
        Secret.real [] g (emptyHistory (Deferred.oracle U start a))) := by
    have h := shared U g hu (a := 0) Fin.elim0 start (by intro k; simp [start,Seen])
    unfold g at h
    simp only [fixedWith] at h
    simp only [run,checked,coins,PMF.bind_bind,PMF.pure_bind]
    exact h
  have eq := (equal S (foot.trans inc)).trans ((Wire.restrict D S g foot inc).trans (equal D foot).symm)
  rw [← simMonitor,show (coins S n).bind (checked π e family w t S) = run D from eq]
  exact privacyWith π e family w u _ rfl q k p budget mask

theorem transfer (inc : Covers S) (sub : universeFor π e family w t ⊆ S)
    (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) (mask : Masked e family w)
    (real : MultiRho3.Randomness S n → PMF V)
    (refines : RefinesUntilFailure π e family w input lo hi other t z S real) :
    Close ((coins S n).bind real) (interact e family t start)
      (campaignBound n q k p + birthday (reserved z).card (8*n)) := by
  apply replaceFailure _ _ _ _ _ refines
  rw [add_comm]
  refine Close.trans ?_ (comparable π e family w t S sub q k p budget mask)
  refine Close.mono ?_ (reservationBound family input lo hi other t z S inc)
  apply mixture
  intro u
  unfold markedRun
  split
  · exact Close.one _ _
  · exact Close.same _

#print axioms reservationBound
#print axioms extendMonitor
#print axioms comparable
#print axioms transfer
end V2.Coupling.R3
