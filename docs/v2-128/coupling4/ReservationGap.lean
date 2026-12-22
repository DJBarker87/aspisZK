import Capacity
import Priv3.Priv.P14.Owner

noncomputable section
namespace V2.Coupling.Capacity
open PMF ZK3 Sound.RO Sound.RO.Exchange MultiRho3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire Joint Attempted Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {I : Type} (j : I) (π : Equiv.Perm Observer.Expansion)
  (e : Fin orderF ≃ Sound.F) (family : I → PublicPayment)
  (w : ∀ i, Online.Witness (statement (family i)))
  (mask : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
    (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2)

include mask

/-- Even granting the real masked arithmetic in the model, changing the
order of draws cannot account for a finite wallet reservation store. -/
theorem gap (n k : ℕ) (full : k < n) (limit : n ≤ 2^20)
    (steps : SourceCoinsFor π e family (probe j n false) w → Schedule) :
    ¬ RefinesUntilFailureFor π e family (probe j n false) w (observed steps n k) := by
  intro refines
  let t := probe j n false
  let D := universeFor π e family w (monitor t False)
  let μ : PMF (Randomness D n) := (uniformOfFintype (Table D)).bind fun u =>
    (uniformOfFintype (Fin n → Digest)).bind fun s => PMF.pure (u,s)
  have close : Close (μ.bind (observed steps n k)) (interact e family t start)
      (campaignBound n (2^96) (2^20) (2^20)) := by
    apply replaceFailure μ _ _ _ _ refines
    rw [← simMonitor e family t]
    exact privacyWith π e family w (monitor t False) μ rfl _ _ _ (Nat.zero_le _) mask
  have lower := separated j e family steps μ n k full _ close
  have upper := (campaignBound_mono limit le_rfl le_rfl le_rfl).trans_lt owner_campaignBound_bits.2
  exact (not_lt_of_ge lower) (upper.trans (by norm_num [dy]))

theorem emptyStore
    (steps : SourceCoins e family (probe j 65537 false) w → Schedule) :
    ¬ RefinesUntilFailure e family (probe j 65537 false) w (observed steps 65537 65536) :=
  gap j traceOrder e family w mask 65537 65536 (by decide) (by decide) steps

theorem fullStore
    (steps : SourceCoins e family (probe j 1 false) w → Schedule) :
    ¬ RefinesUntilFailure e family (probe j 1 false) w (observed steps 1 0) :=
  gap j traceOrder e family w mask 1 0 (by decide) (by decide) steps

#print axioms gap
#print axioms emptyStore
#print axioms fullStore
end V2.Coupling.Capacity
