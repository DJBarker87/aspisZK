import Branch7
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
  (t : Client I V n r) (z : Ledger) (S : Finset Bytes)

local notation "marked" => markedRun π e family w input lo hi other t z S

def failure (u : MultiRho3.Randomness S n) :=
  repeatSeed family input lo hi other t z S u ∨ checked π e family w t S u = PMF.pure none

theorem markedIff (u : MultiRho3.Randomness S n) :
    marked u = PMF.pure none ↔ failure π e family w input lo hi other t z S u := by
  unfold markedRun failure
  split <;> simp_all

variable (inc : Covers S) (sub : universeFor π e family w t ⊆ S)
  (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) (mask : Masked e family w)

include inc sub budget mask in
theorem monitoredDistance :
    Close ((coins S n).bind marked) ((interact e family t start).map some)
      (campaignBound n q k p + birthday (reserved z).card (8*n)) := by
  rw [add_comm]
  refine Close.trans ?_ (comparable π e family w t S sub q k p budget mask)
  refine Close.mono ?_ (reservationBound family input lo hi other t z S inc)
  apply mixture
  intro u
  unfold markedRun
  split
  · exact Close.one _ _
  · exact Close.same _

include inc sub budget mask in
theorem failureMass :
    chance (coins S n) (failure π e family w input lo hi other t z S) ≤
      campaignBound n q k p + birthday (reserved z).card (8*n) := by
  let test : Option V → PMF Bool := fun o => PMF.pure o.isNone
  have h := (abs_le.mp (monitoredDistance π e family w input lo hi other t z S
    inc sub q k p budget mask test)).2
  have empty (a : PMF V) : yes ((a.map some).bind test) = 0 := by
    rw [PMF.bind_map]
    simp [test,yes]
  rw [empty,sub_zero,PMF.bind_bind,yes_bind] at h
  refine le_trans ?_ h
  apply meanMono
  intro u
  split
  next bad =>
    rw [(markedIff π e family w input lo hi other t z S u).mpr bad,PMF.pure_bind]
    simp [test,yes]
  · exact ENNReal.toReal_nonneg

theorem disjoint (u : MultiRho3.Randomness S n)
    (bad : residual π e family w input lo hi other t z S u) :
    ¬failure π e family w input lo hi other t z S u :=
  fun h => h.elim bad.1 bad.2.1

#print axioms disjoint
#print axioms markedIff
#print axioms monitoredDistance
#print axioms failureMass
end V2.Coupling.R3
