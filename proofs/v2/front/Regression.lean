import front.Adaptive
import front.Lower

noncomputable section
namespace V2Model.D1Route.Concrete
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.SimSound3 V2.Cost2 V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {h k n r : ℕ} {I V α : Type}


/-- A different target at every depth, in an arbitrary order. -/
theorem chainSubset {i d : ℕ} (le : i ≤ d) : nodes (chain i) ⊆ nodes (chain d) := by
  induction le with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (Finset.subset_insert _ _)

theorem sequential (x : Keys 1) (ds : List ℕ) (d : ℕ)
    (last : d ∈ ds) (bound : ∀ i ∈ ds, i ≤ d) :
    (eval (populate x empty (ds.map chain))).2 = 1 + 3*d := by
  have eq : forest (ds.map chain) = nodes (chain d) := by
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨q,hq,hit⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
      exact chainSubset (bound i hi) hit
    · intro p hp
      exact Finset.mem_biUnion.mpr
        ⟨chain d,List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,last,rfl⟩),hp⟩
  rw [(build x _).2.2,eq]
  exact (chainNodes d).1

variable [Fintype I] (g : Game d1 I V h n r k) (W : Wallet g)
    (p : Pin.Pool g) (s : Source h I) (z : Redirect3.Sample h n r)

/-- Even malformed input data cannot erase owner queries. -/
theorem ownersPaid :
    h ≤ Work.charge (start (program g W p s z)).setup := by
  have own := eval_vector (fun j => account (z.1 j)) (owner ∘ z.1) 1 (fun _ => rfl)
  rw [projection]
  simp only [runFront,price_calls,menu,eval_bind,own,Nat.one_mul]
  omega

theorem rejectShort (law : PMF (Keys h)) (f : Step h k α)
    (out : Redirect3.Sample h n r → Option α) (log : Redirect3.Sample h n r → Work.Receipt k)
    (short : (log z).total < (actual g W p s f z).2.total) :
    ¬ runs g W p s law f (Live.simTapeJoint law n r) out log := by
  intro h
  rw [h.2 z] at short
  exact Nat.lt_irrefl _ short

#print axioms sequential
#print axioms ownersPaid
#print axioms rejectShort
end V2Model.D1Route.Concrete
