import AspisTreeMembershipTop56
import AspisLanePath57

/-! Round 58, part 4. The deposited leaf's path to the checkpoint's global root: `leaf_membership56` followed by `lane_path57`.

`leaf_to_global58` replaces the anchor of `history56` (the lane root `next.root`) by the global root `G` that the emitted checkpoint
instruction stores: with `Global57 r G` (the emitted combiner over the eight lane roots) and `r lane = next.root`, the authentication path of the second
leaf in its lane tree (`Climb56`, from `leaf_membership56`) continues by the three node hashes of `lane_path57` to `G`.
Premises: those of `leaf_membership56` (canonical `leaf`, `frontier`, `empty`; the success of the emitted append) and the two conjuncts
`Global57 r G` and `r lane = next.root` (the latter ties the lane's decoded tree root to the tree the deposit appended to: not derived here).
This is a composition of two compiled theorems; it does not say that any checkpoint run produced `G`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash58
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open aspis_statement.pool_v1.incremental_merkle
open AspisRefine.PoolHash56 AspisRefine.PoolHash57

theorem leaf_to_global58 (oldRoot leaf : Digest12) (frontier : Frontier12) (empty : EmptyRoots12)
    (lc : CanonicalWords11 leaf) (fc : CanonicalNodes12 frontier) (ec : CanonicalNodes12 empty)
    (next : Tree12) (append : AppendOneV1)
    (app : IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots ⟨1#u64,oldRoot,frontier⟩ leaf empty = .ok (.Ok (next,append)))
    (r : Fin 8 → Digest12) (G : Digest12) (hG : Global57 r G) (lane : Fin 8) (hlane : r lane = next.root) :
    next.next_leaf_index = 2#u64 ∧
    ∃ c, aspis_statement.pool_v1.format.pool_v1_tree_parent (frontier.val[0]'(by simp)) leaf = .ok c ∧
      Climb56 empty 1 c next.root ∧ LanePath57 lane.val next.root G := by
  obtain ⟨idx, c, hc, climb⟩ := leaf_membership56 oldRoot leaf frontier empty lc fc ec next append app
  refine ⟨idx, c, hc, climb, ?_⟩
  have p := lane_path57 r G hG lane
  rw [hlane] at p
  exact p

#print axioms leaf_to_global58
end AspisRefine.PoolHash58
end
