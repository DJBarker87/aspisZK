import Adaptive
import Domain

noncomputable section
namespace V2.Coupling
open PMF Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy MultiRho3
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire Joint Attempted Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 230000

/-- Test for the monitor's failure mark to bound the distance between
two continuations which agree up to private sampling failure. -/
theorem markedDistance {X V : Type} [Fintype X] (μ : PMF X)
    (checked : X → PMF (Option V)) (a b : X → PMF V) (sim : PMF V) (d : ℝ)
    (ha : ∀ x, checked x = (a x).map some ∨ checked x = PMF.pure none)
    (hb : ∀ x, checked x = (b x).map some ∨ checked x = PMF.pure none)
    (close : Close (μ.bind checked) (sim.map some) d) :
    Close (μ.bind a) (μ.bind b) d := by
  let test : Option V → PMF Bool := fun o => PMF.pure o.isNone
  have upper := (abs_le.mp (close test)).2
  have empty (p : PMF V) : yes ((p.map some).bind test) = 0 := by
    rw [bind_map]
    simp [test,yes]
  rw [empty,sub_zero,bind_bind,yes_bind] at upper
  refine (mixture μ a b (fun x => yes ((checked x).bind test)) ?_).mono upper
  intro x
  by_cases bad : checked x = PMF.pure none
  · rw [bad,pure_bind,show yes (test none) = 1 by simp [yes,test]]
    exact Close.one _ _
  have eq := ((ha x).resolve_right bad).symm.trans ((hb x).resolve_right bad)
  have agree : a x = b x := by
    ext v
    simpa [PMF.map_apply] using congrArg (fun p : PMF (Option V) => p (some v)) eq
  rw [agree]
  exact (Close.same _).mono ENNReal.toReal_nonneg

/-- Only masters and the shared table are sampled. -/
def coins (D : Finset Bytes) (n : ℕ) : PMF (MultiRho3.Randomness D n) :=
  (uniformOfFintype (Table D)).bind fun u =>
    (uniformOfFintype (Fin n → Digest)).bind fun s => PMF.pure (u,s)

variable {I V : Type} {n r : ℕ} (o : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
  (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))
  (input : I → InputPair) (other : Retry5.Output → Wire.Result) (t : Client I V n r)

def published :=
  (coins (universeFor o e family w (monitor t False)) n).bind
    (Coupling.actual o e family w input other t)

def model :=
  runWith o e family w t (coins (universeFor o e family w t) n)

def Masked := ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
    (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2

theorem distance (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (hl : AspisV2Prover.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (hh : AspisV2Prover.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (steps : Local o e family w input lo hi)
    (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) (mask : Masked e family w) :
    Close (published o e family w input other t) (model o e family w t) (campaignBound n q k p) ∧
    Close (published o e family w input other t) (interact e family t start) (campaignBound n q k p) := by
  let D := universeFor o e family w (monitor t False)
  let run (U : Finset Bytes) := (coins U n).bind fun z =>
    executeWith o e (Deferred.oracle U start z.1) (calls family w t) z.2
  have same : model o e family w t = run D :=
    congrArg run (sameDomain o e family w t).symm
  have close : Close ((coins D n).bind (checkedRunFor o e family t w)) ((interact e family t start).map some)
      (campaignBound n q k p) := by
    rw [← simMonitor]
    exact privacyWith o e family w (monitor t False) _ rfl q k p budget mask
  have ha := refines o e family w input other lo hi hl hh steps t
  rw [same]
  refine ⟨markedDistance _ _ _ _ _ _ ha ?_ close, replaceFailure _ _ _ _ _ ha close⟩
  intro z
  exact monitoredRunsFor o e family t w (Deferred.oracle D start z.1) z.2 False

#print axioms markedDistance
#print axioms distance
end V2.Coupling
