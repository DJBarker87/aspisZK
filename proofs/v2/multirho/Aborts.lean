import RunningPrivacy
import Priv.P12.Result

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

open Wire Joint Attempted Honest
variable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)

/-- The simulator can report a scan failure or exhaust its retries. It has
no private sampling failure. -/
theorem noSeedError (a : Online.Input) (z : Outcome)
    (hz : z ∈ (Online.simulate e (renderPayment e a)).support) :
    serialise z ≠ .failedSeed := by
  rw [Online.simulate,mem_support_bind_iff] at hz
  obtain ⟨u,_,hu⟩ := hz
  unfold generate at hu
  generalize 8 = j at hu
  generalize ([] : List Reason) = rs at hu
  induction j generalizing rs with
  | zero =>
    simp only [ZK.retry,simulated,terminal,mem_support_pure_iff] at hu
    subst z
    exact fun h => by cases h
  | succ j ih =>
    rw [ZK.retry,mem_support_bind_iff] at hu
    obtain ⟨i,_,hi⟩ := hu
    split at hi
    · exact ih _ hi
    next opt _ =>
      cases opt with
      | none =>
        simp only [simulated,terminal,mem_support_pure_iff] at hi
        subst z
        exact fun h => by cases h
      | some t =>
        simp only [simulated,terminal,simTape,dummy,mem_support_bind_iff,mem_support_pure_iff] at hi
        obtain ⟨b,_,y,_,rfl⟩ := hi
        simp only [renderPayment,assemble,conclude]
        split <;> exact fun h => by cases h

/-- The monitor keeps every adaptive choice and tags the final view if the
capped model ever encountered a private sampling failure. -/
def monitor : {n r : ℕ} → Client I V n r → Prop → Client I (Option V) n r
  | _,_,.done v,bad => .done (if bad then PMF.pure none else v.map some)
  | _,_,.ask b k,bad => .ask b fun d => monitor (k d) bad
  | _,_,.pay i k,bad => .pay i fun a => monitor (k a) (bad ∨ a = .failedSeed)

variable (family : I → PublicPayment) (t : Client I V n r)

theorem simMonitor (store : Store) :
    interact e family (monitor t False) store = (interact e family t store).map some := by
  induction t generalizing store with
  | done => simp only [monitor,interact,ite_false]
  | ask b k ih =>
    simp only [monitor,interact,PMF.map_bind,ih]
  | pay i k ih =>
    rw [monitor,interact,interact,PMF.map_bind]
    apply bindSame
    intro z hz
    rw [show (False ∨ serialise z = .failedSeed) = False from
      propext (iff_false_intro (fun h => h.elim id (noSeedError e _ _ hz)))]
    exact ih _ _

def testAt (k : V → PMF Bool) (b : Bool) : Option V → PMF Bool
  | none => PMF.pure b
  | some v => k v

/-- On a monitored failure the implementation may produce an arbitrary
conditional distribution, including a new proof or a different error. -/
theorem replaceFailure {X : Type} [Fintype X] (μ : PMF X)
    (capped : X → PMF (Option V)) (actual : X → PMF V) (sim : PMF V) (δ : ℝ)
    (refines : ∀ x, capped x = (actual x).map some ∨ capped x = PMF.pure none)
    (close : ZK.Close (μ.bind capped) (sim.map some) δ) :
    ZK.Close (μ.bind actual) sim δ := by
  intro k
  have limits (b : Bool) := close (testAt k b)
  have bound (b : Bool) :
      |avg μ (fun x => yes ((capped x).bind (testAt k b))) - yes (sim.bind k)| ≤ δ := by
    have h := limits b
    rw [bind_bind,yes_bind,bind_map] at h
    exact h
  have compare (x : X) :
      yes ((capped x).bind (testAt k false)) ≤ yes ((actual x).bind k) ∧
      yes ((actual x).bind k) ≤ yes ((capped x).bind (testAt k true)) := by
    rcases refines x with hx|hx
    · rw [hx,bind_map,bind_map]
      exact ⟨le_rfl,le_rfl⟩
    · rw [hx,pure_bind,pure_bind]
      have upper := ENNReal.toReal_mono ENNReal.one_ne_top (((actual x).bind k).coe_le_one true)
      constructor
      · simp [testAt,yes]
      · simpa [testAt,yes] using upper
  rw [bind_bind,yes_bind]
  apply abs_sub_le_iff.mpr
  constructor
  · refine le_trans ?_ (abs_sub_le_iff.mp (bound true)).1
    exact sub_le_sub (meanMono μ (fun x => (compare x).2)) le_rfl
  · refine le_trans ?_ (abs_sub_le_iff.mp (bound false)).2
    exact sub_le_sub le_rfl (meanMono μ (fun x => (compare x).1))

variable (w : ∀ i, Online.Witness (statement (family i)))

abbrev SourceCoins := Randomness (universeFor traceOrder e family w (monitor t False)) n

def checkedRun (z : SourceCoins e family t w) :=
  executeWith traceOrder e (Deferred.oracle _ start z.1)
    (calls family w (monitor t False)) z.2

/-- A pointwise implementation obligation on the sampled table and master seeds.
No equality is required after a private sampling failure in the capped run. -/
def RefinesUntilFailure (actual : SourceCoins e family t w → PMF V) :=
  ∀ z, checkedRun e family t w z = (actual z).map some ∨
    checkedRun e family t w z = PMF.pure none

theorem monitoredRuns (H : Hash) (x : Fin n → Digest) (bad : Prop) :
    executeWith traceOrder e H (calls family w (monitor t bad)) x =
      (executeWith traceOrder e H (calls family w t) x).map some ∨
    executeWith traceOrder e H (calls family w (monitor t bad)) x = PMF.pure none := by
  unfold calls
  induction t generalizing bad with
  | done => simp only [monitor,client,instantiate,executeWith]; split <;> simp
  | ask b u ih =>
    simp only [monitor,client,instantiate,executeWith]
    exact ih _ x bad
  | pay i u ih =>
    simp only [monitor,client,instantiate,executeWith]
    exact ih _ (Fin.tail x) _

theorem sourcePrivacy (law : PMF (SourceCoins e family t w)) (entropy : CSPRNGUniform law)
    (actual : SourceCoins e family t w → PMF V) (refines : RefinesUntilFailure e family t w actual)
    (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p)
    (masked : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (ProverRefine2.rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1))
      (w i).2.2.2) :
    ZK.Close (law.bind actual) (interact e family t start) (campaignBound n q k p) := by
  apply replaceFailure law _ actual _ _ refines
  rw [← simMonitor e family t]
  exact runningPrivacy e family w (monitor t False) law entropy q k p budget masked

#print axioms noSeedError
#print axioms replaceFailure
#print axioms sourcePrivacy
end V2.MultiRho
