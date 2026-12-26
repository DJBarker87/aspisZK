import model4.Offer
noncomputable section
namespace V2Model.Withdrawal
open V2.Redirect2 V2.Campaign V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local irreducible] view offer plan

/-- A singleton in the actual ledger interface requires the ordered replay.
The other wallet keys may use different honest traces and public statements. -/
theorem ledgerIff {build : Public 1 1 → Live.Plan Unit Result 1 1287 1}
    (base : Live.Setting schedule build)
    (atKey : build (publish schedule testKeys) = plan)
    (fresh : base.priorSpends testKeys view = []) :
    (∃ S : Live.Setting schedule build, S.acceptedSpends testKeys view = [0]) ↔ replay := by
  have atOffer : (build (publish schedule testKeys)).submit view 0 = offer := by
    rw [atKey]; unfold plan; rfl
  constructor
  · rintro ⟨S,hs⟩
    apply acceptance.mp
    rw [← atOffer]
    exact S.acceptedSpendsValid _ _ _ (by rw [hs]; exact List.mem_singleton.mpr rfl)
  intro hr
  let selected := fun (x : Keys 1) (v : View Unit) =>
    if x = testKeys ∧ v = view then [(0 : Fin 1)] else []
  have mem (x v i) (m : i ∈ selected x v) : x = testKeys ∧ v = view ∧ i = 0 := by
    unfold selected at m
    split at m
    · rename_i p
      exact ⟨p.1,p.2,List.mem_singleton.mp m⟩
    contradiction
  refine ⟨{ base with
    acceptedSpends := selected
    acceptedSpendsValid := ?_
    acceptedSpendsDistinctNf := ?_
    acceptedSpendsDisjointPrior := ?_ },?_⟩
  · intro x v i hi
    obtain ⟨rfl,rfl,rfl⟩ := mem _ _ _ hi
    rw [atOffer]
    exact acceptance.mpr hr
  · intro x v a b ha hb ne
    have limit : (selected x v).length ≤ 1 := by unfold selected; split <;> decide
    omega
  · intro x v e he i hi
    obtain ⟨rfl,rfl,rfl⟩ := mem _ _ _ hi
    rw [fresh] at he
    contradiction
  change selected testKeys view = [0]
  exact ite_eq_left ⟨rfl,rfl⟩

#print axioms ledgerIff
end V2Model.Withdrawal
