import front.Cache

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

def roots (s : Finset (Path h)) := s.filter fun p => weight p = 1
def edges (s : Finset (Path h)) := s.filter fun p => weight p = 3

theorem splitWork (s : Finset (Path h)) :
    work s = (roots s).card + 3 * (edges s).card := by
  have cost (p : Path h) : weight p =
      (if weight p = 1 then 1 else 0) + (if weight p = 3 then 3 else 0) := by
    cases p <;> simp [weight]
  unfold work
  rw [Finset.sum_congr rfl (fun p _ => cost p),Finset.sum_add_distrib,
    ← Finset.sum_filter,← Finset.sum_filter]
  simp [roots,edges,Nat.mul_comm]

def chain : ℕ → Path 1
  | 0 => .deposit 0 0
  | d+1 => .output (chain d) 0 false

theorem chainPrice (d : ℕ) : pathCost (chain d) = 1 + 3*d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [chain,pathCost,ih]; omega

theorem chainNodes (d : ℕ) :
    work (nodes (chain d)) = 1 + 3*d ∧ ∀ p ∈ nodes (chain d), pathCost p ≤ 1 + 3*d := by
  induction d with
  | zero => simp [chain,nodes,work,weight,pathCost]
  | succ d ih =>
    have fresh : chain (d+1) ∉ nodes (chain d) := by
      intro h
      have le := ih.2 _ h
      rw [chainPrice] at le
      omega
    have eq : nodes (chain (d+1)) = insert (chain (d+1)) (nodes (chain d)) := rfl
    rw [eq]
    constructor
    · rw [work,Finset.sum_insert fresh,← work,ih.1,chain,weight]
      omega
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | mem
      · exact (chainPrice _).le
      · have := ih.2 _ mem
        omega

theorem repeatedChain (d m : ℕ) (x : Keys 1) :
    (eval (populate x empty (List.replicate (m+1) (chain d)))).2 = 1 + 3*d := by
  rw [(build x _).2.2]
  have same : (List.replicate (m+1) (chain d)).toFinset = {chain d} := by
    ext p
    simp
  rw [forest,same,Finset.singleton_biUnion]
  exact (chainNodes d).1

theorem depthFour (x : Keys 1) :
    (eval (populate x empty (List.replicate (3*2^20) (chain 4)))).2 = 13 ∧
    13 * (3*2^20) > 31 * 2^20 :=
  ⟨repeatedChain 4 (3*2^20-1) x, by decide⟩

#print axioms splitWork
#print axioms chainNodes
#print axioms repeatedChain
#print axioms depthFour
end V2Model.D1Route.Concrete
