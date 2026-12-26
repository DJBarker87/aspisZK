import Model12
noncomputable section
namespace V2.Coupling.Fifteen
open PMF ZK3 Sound.RO Sound.RO.Exchange ZK3.Hybrid ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule MultiRho3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

open Wire Joint Attempted Helper3
variable {I V : Type} {n r : ℕ} (π : Equiv.Perm Observer.Expansion)
  (e : Fin orderF ≃ Sound.F) (family : I → PublicPayment)
  (w : ∀ i, Online.Witness (statement (family i))) (t : Client I V n r)
  (U : Finset Bytes) (sub : universeFor π e family w t ⊆ U)
  (law : PMF (Randomness U n))

def seededRun := law.bind fun z =>
  executeWith π e (Deferred.oracle U start z.1) (calls family w t) z.2

-- Generalise the private hybrid to any larger table. Every read, including
-- an earlier unanswered query, still refers to the same random function.
include sub in
theorem reorder (entropy : CSPRNGUniform law) (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) :
    ZK3.Close (seededRun π e family w t U law)
      (freshOn e family w t U) (seedCost n q k p) := by
  let g := compileWith π e (calls family w t)
  have keysIn : scope g ⊆ U := fun _ h =>
    sub (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have eq := shared U g keysIn (a := 0) Fin.elim0 start (by intro l; simp [start,Seen])
  unfold g at eq
  simp only [fixedWith] at eq
  unfold seededRun freshOn
  rw [entropy]
  simp only [PMF.bind_bind,PMF.pure_bind]
  rw [eq]
  apply Secret.mix
  intro u
  have size : 0 + Online.charge n r + (n-1)*internal ≤ Seeded.Strict.limit n q k p := by
    unfold Online.charge Seeded.Strict.limit
    rw [Online.count.1]
    unfold internal
    omega
  have z := Secret.erase [] (compileWith π e (calls family w t))
    (Seeded.emptyHistory (Deferred.oracle U start u)) _ size
  rw [countGroups,idealWith,independentEq] at z
  exact z

include sub in
theorem larger (entropy : CSPRNGUniform law) (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p)
    (masked : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    ZK3.Close (seededRun π e family w t U law) (interact12 e family t start)
      (campaignBound n q k p) := by
  have left := reorder π e family w t U sub law entropy q k p budget
  have right := freshToSimulation e family w t U
    (fun b hb => sub (Finset.mem_union_right _ (Classical.choose_spec TrialHash.universeExists b hb)))
    (fun _ h => sub (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))))
    _ (realWitnesses_rustSkipOnPole e family w masked)
  apply (left.trans right).mono
  unfold seedCost Joint.campaignBound
  linarith only [badBound_mono_r (n := n) budget]

#print axioms reorder
#print axioms larger
end V2.Coupling.Fifteen
