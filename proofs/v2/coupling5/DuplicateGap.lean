import CampaignWallet

noncomputable section
namespace V2.Coupling.R3
open AspisV2Prover f5w24_prover Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open Capacity Joint Attempted Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {I : Type} (j : I) (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
  (family : I → PublicPayment) (w : ∀ j, Online.Witness (statement (family j)))
  (mask : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
    (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2)

local notation "T" => (probe j 2 false)
local notation "A" => (SourceCoinsFor π e family T w)
local notation "check" => (checkedRunFor π e family T w)

/- At least one sample escapes the private failure mark. Otherwise even
constant refusal would refine the monitored run, contrary to the model bound. -/
include mask in
theorem unmarked : ∃ a : A, check a ≠ PMF.pure none := by
  by_contra! h
  apply gap j π e family w mask 2 0 (by decide) (by decide) (fun _ _ => none)
  exact fun a => Or.inr (h a)

theorem diagonal (a : A) (good : check a ≠ PMF.pure none) :
    check (a.1,fun _ => a.2 0) = PMF.pure (some false) := by
  let H := Deferred.oracle _ start a.1
  let c := Online.request (w j)
  let b := bundle π e H c (a.2 0)
  let z := Wire.serialise (visit e H c b 7 le_rfl)
  have ok : z ≠ .failedSeed := by
    intro fail
    apply good
    change executeWith π e H (calls family w (monitor T False)) a.2 = _
    simp only [calls,probe,monitor,client,instantiate,executeWith,false_or]
    unfold z b c bundle at fail
    simp only [fail,true_or,ite_true]
  change executeWith π e H (calls family w (monitor T False)) (fun _ => a.2 0) = _
  simp only [calls,probe,monitor,client,instantiate,executeWith,Fin.tail,false_or]
  unfold z b c bundle at ok
  simp only [ok,false_or,ite_false,PMF.pure_map]

include mask in
theorem obstruction (input : I → InputPair) (digest : I → Digest) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result) (refusal : other refused = .failedSeed) (z : Ledger) :
    ¬ RefinesUntilFailureFor π e family T w
      (wallet input digest lo hi other π e family w T z) := by
  intro h
  obtain ⟨a,good⟩ := unmarked j π e family w mask
  have eq := diagonal j π e family w a good
  have test := h (a.1,fun _ => a.2 0)
  rw [eq,wallet,duplicate _ _ _ _ _ _ _ _ _ refusal] at test
  rcases test with t|t
  · have mem : some false ∈ ((PMF.pure true).map some).support := by rw [← t]; simp
    simp at mem
  · have mem : some false ∈ (PMF.pure (none : Option Bool)).support := by rw [← t]; simp
    simp at mem

#print axioms unmarked
#print axioms diagonal
#print axioms obstruction
end V2.Coupling.R3
