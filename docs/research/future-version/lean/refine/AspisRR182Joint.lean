import AspisRR182PublicPhase

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round182
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean fixedLeaf Round174.stagedTable

abbrev Children (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree) :=
  PartialTree.Samples a t l × PartialTree.Samples a t r

def packRoot (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree)
    (c : Children a t l r) (root : State) : PartialTree.Samples a t (.node l r) :=
  (c.1,c.2,root)

def splitRoot (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree) :
    PartialTree.Samples a t (.node l r) ≃ Children a t l r × State where
  toFun := fun s => ((s.1,s.2.1),s.2.2)
  invFun := fun s => packRoot a t l r s.1 s.2
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Separate only the root coordinate; no concrete tree is reduced. -/
theorem root_mean (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree)
    (score : PartialTree.Samples a t (.node l r) → ℚ) :
    mean score = mean (fun root : State => mean (fun c : Children a t l r =>
      score (packRoot a t l r c root))) := by
  rw [← mean_equiv (splitRoot a t l r).symm score]
  change mean (fun x : Children a t l r × State => score (packRoot a t l r x.1 x.2)) = _
  rw [mean_prod (fun (c : Children a t l r) (root : State) => score (packRoot a t l r c root))]
  exact mean_comm _

theorem arbitrary_trees_public_cache_law (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (roots : Fin 2 → State) (tree0 tree1 : Round176.HashTree)
    (left : PartialTree.Samples (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) tree0)
    (right : PartialTree.Samples (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) tree1)
    (score : View Bytes State Unit → ℚ) :
    lazyMean (publicProgram roots)
      (Round167.cacheWrites
        (PartialTree.log (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) tree0 left ++
          PartialTree.log (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) tree1 right)
        (Round174.stagedTable coins salt labels)) score =
      lazyMean (publicProgram roots) emptyTable score := by
  apply public_cache_law PublicAddress _ (public_program_reads roots) _ (staged_public_empty coins salt labels)
  intro entry mem
  apply private_not_public
  rcases List.mem_append.mp mem with leftMem | rightMem
  · exact partial_tree_private salt 0 _ _ left entry leftMem
  · exact partial_tree_private salt 1 _ _ right entry rightMem

def rootsOf (left right : State) : Fin 2 → State := fun i => if i = 0 then left else right

theorem root_pack (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree)
    (c : Children a t l r) (root : State) :
    PartialTree.root a t (.node l r) (packRoot a t l r c root) = root := rfl

/-- Exact joint boundary factorization, including arbitrary scores coupling
private data, both roots, both tree logs and every public read. The independent
reference runs outside all private means. No indicator is normalized away. -/
theorem joint_tree_public_factorization {V : Type} [Fintype V] [Nonempty V]
    (coins : V → Fin Round168.coinCount) (salt : V → Fin Round168.Fixed.N → State)
    (labels : V → Fin Round174.B → State) (l0 r0 l1 r1 : Round176.HashTree)
    (score : (v : V) →
      PartialTree.Samples (fixedLeaf (salt v) 0) (Round174.stagedTable (coins v) (salt v) (labels v)) (.node l0 r0) →
      PartialTree.Samples (fixedLeaf (salt v) 1) (Round174.stagedTable (coins v) (salt v) (labels v)) (.node l1 r1) →
      View Bytes State Unit → ℚ) :
    mean (fun v : V =>
      let t := Round174.stagedTable (coins v) (salt v) (labels v)
      mean (fun s0 : PartialTree.Samples (fixedLeaf (salt v) 0) t (.node l0 r0) =>
        mean (fun s1 : PartialTree.Samples (fixedLeaf (salt v) 1) t (.node l1 r1) =>
          lazyMean (publicProgram (rootsOf
            (PartialTree.root (fixedLeaf (salt v) 0) t (.node l0 r0) s0)
            (PartialTree.root (fixedLeaf (salt v) 1) t (.node l1 r1) s1)))
            (Round167.cacheWrites
              (PartialTree.log (fixedLeaf (salt v) 0) t (.node l0 r0) s0 ++
                PartialTree.log (fixedLeaf (salt v) 1) t (.node l1 r1) s1) t)
            (score v s0 s1)))) =
    mean (fun root0 : State => mean (fun root1 : State =>
      lazyMean (publicProgram (rootsOf root0 root1)) emptyTable (fun publicView =>
        mean (fun v : V =>
          let t := Round174.stagedTable (coins v) (salt v) (labels v)
          mean (fun c0 : Children (fixedLeaf (salt v) 0) t l0 r0 =>
            mean (fun c1 : Children (fixedLeaf (salt v) 1) t l1 r1 =>
              score v (packRoot _ t l0 r0 c0 root0) (packRoot _ t l1 r1 c1 root1) publicView)))))) := by
  simp_rw [arbitrary_trees_public_cache_law]
  simp_rw [root_mean,root_pack]
  simp_rw [mean_comm (fun (c0 : Children _ _ l0 r0) (root1 : State) => _)]
  simp_rw [← lazyMean_mean]
  rw [mean_comm]
  apply mean_congr
  intro root0
  rw [mean_comm]
  apply mean_congr
  intro root1
  exact (lazyMean_mean _ _ _).symm

#print axioms root_mean
#print axioms arbitrary_trees_public_cache_law
#print axioms joint_tree_public_factorization
end AspisRR.Round182
end
