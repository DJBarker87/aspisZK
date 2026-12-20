import Reorder
import Privacy

noncomputable section
namespace V2.MultiRho
open PMF ZK Sound.RO Sound.RO.Exchange ZK.Hybrid ZK.Hybrid.Lazy
open ZK.Campaign ZK.Campaign.Deferred ZK.Campaign.Seeded ZK.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

open Wire Joint Attempted ProverRefine2

variable {I V : Type} {n r : ℕ} (π : Equiv.Perm Observer.Expansion)
  (e : Fin orderF ≃ Sound.F) (family : I → PublicPayment)
  (w : ∀ i, Online.Witness (statement (family i))) (t : Client I V n r)

/-- A finite table containing every reachable query for either schedule and
the auxiliary keys used in the publication coupling. -/
def universeFor :=
  scope (compileWith π e (calls family w t)) ∪ keys e family w t ∪
    Classical.choose TrialHash.universeExists

def runWith (law : PMF (Randomness (universeFor π e family w t) n)) :=
  law.bind fun z => executeWith π e (Deferred.oracle _ start z.1) (calls family w t) z.2

def freshOn (U : Finset Bytes) :=
  (uniformOfFintype (Table U)).bind fun u =>
    independent e (Deferred.oracle U start u) (calls family w t)

theorem reorderDistance (law : PMF (Randomness (universeFor π e family w t) n))
    (entropy : CSPRNGUniform law) (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) :
    ZK.Close (runWith π e family w t law)
      (freshOn e family w t (universeFor π e family w t)) (seedCost n q k p) := by
  let U := universeFor π e family w t
  let g := compileWith π e (calls family w t)
  have sub : scope g ⊆ U := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have eq := shared U g sub (a := 0) Fin.elim0 start (by intro l; simp [start,Seen])
  unfold g at eq
  simp only [fixedWith] at eq
  unfold runWith freshOn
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

/-- Compose at the fresh-word distribution in P14. Using the full real-to-simulator
inequality here would charge the private hybrid twice. -/
theorem freshToSimulation (U : Finset Bytes) (complete : TrialHash.complete U)
    (foot : footprint t ⊆ U) (act : I → ActiveFn)
    (real : RealWitnesses e family w act) :
    ZK.Close (freshOn e family w t U) (interact e family t start)
      (badBound n r + (n : ℝ) * Seeded.Strict.loss) := by
  let v := witness8Of e family w act
  let good := GoodIdeal U e family v t
  let changeTape := swapCoins U e family w v t
  have inj : ∀ x y, good x → good y → changeTape x = changeTape y → x = y :=
    fun _ _ => swapCoins_inj U e family w v act t complete real rfl
  obtain ⟨perm,hperm⟩ := extendInjection good changeTape inj
  have middle := compareViews8 U e (statement ∘ family) w v t perm
  rw [← onlineLaw8,← idealLaw8] at middle
  have right := projected8Privacy e U (statement ∘ family) (renderPayment e) v (client t) start
  rw [consistent e family U t start foot] at right
  have left : freshOn e family w t U = integrated U e (calls family w t) start := by
    simp only [freshOn,integrated,independentEq]
  rw [left]
  apply (middle.trans right).mono
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (goodIdeal_compl_bound U e family w v act t rfl)
  apply meanMono
  intro y
  by_cases hy : good y
  · have same := (swapCoins_coupled U e family w v act t complete real rfl hy).1
    simp only [hperm y hy,changeTape,same,ne_eq,not_true_eq_false,ite_false,
      show GoodIdeal U e family v t y from hy,le_refl]
  · simp only [show ¬GoodIdeal U e family v t y from hy,not_false_eq_true,ite_true]
    split <;> norm_num

theorem privacyWith (law : PMF (Randomness (universeFor π e family w t) n))
    (entropy : CSPRNGUniform law) (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p)
    (masked : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    ZK.Close (runWith π e family w t law) (interact e family t start)
      (campaignBound n q k p) := by
  have left := reorderDistance π e family w t law entropy q k p budget
  have right := freshToSimulation e family w t (universeFor π e family w t)
    (fun b hb => Finset.mem_union_right _ (Classical.choose_spec TrialHash.universeExists b hb))
    (fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
    _ (realWitnesses_rustSkipOnPole e family w masked)
  apply (left.trans right).mono
  unfold seedCost Joint.campaignBound
  linarith only [badBound_mono_r (n := n) budget]

theorem runningPrivacy (law : PMF (Randomness (universeFor traceOrder e family w t) n))
    (entropy : CSPRNGUniform law) (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p)
    (masked : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    ZK.Close (runWith traceOrder e family w t law) (interact e family t start)
      (campaignBound n q k p) :=
  privacyWith traceOrder e family w t law entropy q k p budget masked

#print axioms reorderDistance
#print axioms freshToSimulation
#print axioms runningPrivacy
end V2.MultiRho
