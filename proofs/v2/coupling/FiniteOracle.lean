import Join

noncomputable section
namespace V2.Coupling
open PMF Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid ZK3.Hybrid.Lazy MultiRho3
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
attribute [local irreducible] scope

variable {I V : Type} {n r : ℕ} (o : Order) (e : Fin orderF ≃ Sound.F)
  (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))
  (input : I → InputPair) (other : Retry5.Output → Wire.Result) (t : Client I V n r)

def onDomain (S : Finset Bytes) :=
  (coins S n).bind fun z => executeWith o.perm e (Deferred.oracle S start z.1) (calls family w t) z.2

def onDriver (S : Finset Bytes) :=
  (coins S n).bind fun z => play input other (Deferred.oracle S start z.1) t z.2

theorem larger (S : Finset Bytes) (inc : universeFor o.perm e family w t ⊆ S) :
    onDomain o e family w t S = model o.perm e family w t := by
  let g := compileWith o.perm e (calls family w t)
  let R := universeFor o.perm e family w t
  have sub : scope g ⊆ R := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have equal (U : Finset Bytes) (hu : scope g ⊆ U) :
      onDomain o e family w t U =
      ((uniformOfFintype (Table U)).bind fun u =>
        Secret.real [] g (emptyHistory (Deferred.oracle U start u))) := by
    have h := shared U g hu (a := 0) Fin.elim0 start (by intro k; simp [start,Seen])
    unfold g at h
    simp only [fixedWith] at h
    simp only [onDomain,coins,PMF.bind_bind,PMF.pure_bind]
    exact h
  exact (equal S (sub.trans inc)).trans ((Wire.restrict R S g sub inc).trans (equal R sub).symm)

theorem largerDistance (lib : Prover11.Pinned11)
    (pay : ∀ j, Payment (family j) (input j)) (reached : Reached o e family w input lib)
    (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) (mask : Masked e family w)
    (S : Finset Bytes) (inc : universeFor o.perm e family w t ⊆ S) :
    Close (onDriver input other t S) (model o.perm e family w t) (campaignBound n q k p) ∧
    Close (onDriver input other t S) (interact e family t start) (campaignBound n q k p) := by
  let u := monitor t False
  have sub : universeFor o.perm e family w u ⊆ S := by
    unfold u
    rw [sameDomain]
    exact inc
  have close : Close (onDomain o e family w u S) ((interact e family t start).map some)
      (campaignBound n q k p) := by
    rw [larger o e family w u S sub,← simMonitor]
    exact privacyWith o.perm e family w u _ rfl q k p budget mask
  have h := fun z : MultiRho3.Randomness S n =>
    adaptive o.perm e family w input other _ _ (tables lib).readyLo (tables lib).readyHi
      (fromAttempts o e family w input lib pay reached) (Deferred.oracle S start z.1) t z.2
  rw [← larger o e family w t S inc]
  refine ⟨markedDistance _ _ _ _ _ _ h ?_ close, replaceFailure _ _ _ _ _ h close⟩
  intro z
  exact monitoredRunsFor o.perm e family t w (Deferred.oracle S start z.1) z.2 False

#print axioms larger
#print axioms largerDistance
end V2.Coupling
