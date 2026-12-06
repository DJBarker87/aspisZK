import poolhash3cert.ChainData3
import AspisPoolHashCoherentConsumers3
import poolhash3cert.Flow00
import poolhash3cert.Flow01
import poolhash3cert.Flow02
import poolhash3cert.Flow03
import poolhash3cert.Flow04
import poolhash3cert.Flow05
import poolhash3cert.Flow06
import poolhash3cert.Flow07
import poolhash3cert.Flow08
import poolhash3cert.Flow09
import poolhash3cert.Flow10
import poolhash3cert.Flow11
import poolhash3cert.Flow12
import poolhash3cert.Flow13
import poolhash3cert.Flow14
import poolhash3cert.Flow15
import poolhash3cert.Flow16
import poolhash3cert.Flow17
import poolhash3cert.Flow18
import poolhash3cert.Flow19
import poolhash3cert.Flow20
import poolhash3cert.Flow21

/-! Consumer of the frozen parent-cell certificate. No tree recurrence or
permutation is reduced in this module. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash3.Cert

theorem checked_chain_cells3 (i : Fin 21) :
    aspis_statement.pool_v1.format.pool_v1_tree_parent (chain3 i.val) (chain3 i.val) = .ok (chain3 (i.val+1)) := by
  rcases i with ⟨i,bound⟩
  interval_cases i
  · simpa only [Nat.reduceAdd,chain_at_00_3,chain_at_01_3] using parent_00_cell3
  · simpa only [Nat.reduceAdd,chain_at_01_3,chain_at_02_3] using parent_01_cell3
  · simpa only [Nat.reduceAdd,chain_at_02_3,chain_at_03_3] using parent_02_cell3
  · simpa only [Nat.reduceAdd,chain_at_03_3,chain_at_04_3] using parent_03_cell3
  · simpa only [Nat.reduceAdd,chain_at_04_3,chain_at_05_3] using parent_04_cell3
  · simpa only [Nat.reduceAdd,chain_at_05_3,chain_at_06_3] using parent_05_cell3
  · simpa only [Nat.reduceAdd,chain_at_06_3,chain_at_07_3] using parent_06_cell3
  · simpa only [Nat.reduceAdd,chain_at_07_3,chain_at_08_3] using parent_07_cell3
  · simpa only [Nat.reduceAdd,chain_at_08_3,chain_at_09_3] using parent_08_cell3
  · simpa only [Nat.reduceAdd,chain_at_09_3,chain_at_10_3] using parent_09_cell3
  · simpa only [Nat.reduceAdd,chain_at_10_3,chain_at_11_3] using parent_10_cell3
  · simpa only [Nat.reduceAdd,chain_at_11_3,chain_at_12_3] using parent_11_cell3
  · simpa only [Nat.reduceAdd,chain_at_12_3,chain_at_13_3] using parent_12_cell3
  · simpa only [Nat.reduceAdd,chain_at_13_3,chain_at_14_3] using parent_13_cell3
  · simpa only [Nat.reduceAdd,chain_at_14_3,chain_at_15_3] using parent_14_cell3
  · simpa only [Nat.reduceAdd,chain_at_15_3,chain_at_16_3] using parent_15_cell3
  · simpa only [Nat.reduceAdd,chain_at_16_3,chain_at_17_3] using parent_16_cell3
  · simpa only [Nat.reduceAdd,chain_at_17_3,chain_at_18_3] using parent_17_cell3
  · simpa only [Nat.reduceAdd,chain_at_18_3,chain_at_19_3] using parent_18_cell3
  · simpa only [Nat.reduceAdd,chain_at_19_3,chain_at_20_3] using parent_19_cell3
  · simpa only [Nat.reduceAdd,chain_at_20_3,chain_at_21_3] using parent_20_cell3

theorem checked_chain_nat3 (i : Nat) (bound : i < 21) :
    aspis_statement.pool_v1.format.pool_v1_tree_parent (chain3 i) (chain3 i) = .ok (chain3 (i+1)) :=
  checked_chain_cells3 ⟨i,bound⟩

theorem checked_mixed_cell3 :
    aspis_statement.pool_v1.format.pool_v1_tree_parent (chain3 19) (chain3 0) = .ok bad_root3 := by
  simpa only [Nat.reduceAdd,chain_at_19_3,chain_at_00_3] using parent_21_cell3

theorem checked_root_different3 : chain3 20 ≠ bad_root3 := by
  intro eq
  have word := congrArg (fun root : Digest12 => root.val[0]!) eq
  rw [chain_at_20_3] at word
  simp only [chain_20,bad_root3,Array.make_val] at word
  change (19381883#u32) = (270331837#u32) at word
  have natural : (19381883 : Nat) = 270331837 := congrArg UScalar.val word
  omega

theorem fixed_table_constructed3 : ∃ empty : EmptyRoots12,
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty ∧
    rootTableConstruction3 (chain3 0) 21 = .ok empty.val ∧
    CanonicalNodes12 empty ∧ EmptyChain3 empty := by
  refine ⟨constructedEmpty3 chain3,pair_table_image3,?_,?_,?_⟩
  · simpa only [constructedEmpty3,Array.make_val] using table_constructs3 chain3 checked_chain_nat3 21 (by decide)
  · exact constructed_empty_canonical3 chain3 chain_canonical3
  · exact constructed_empty_chain3 chain3 checked_chain_nat3

theorem fixed_pair_empty_chain3 : PairEmptyChainGoal3 := by
  obtain ⟨empty,source,construction,canonical,chain⟩ := fixed_table_constructed3
  exact ⟨empty,source,canonical,chain⟩

#print axioms checked_chain_cells3
#print axioms checked_chain_nat3
#print axioms checked_mixed_cell3
#print axioms checked_root_different3
#print axioms fixed_table_constructed3
#print axioms fixed_pair_empty_chain3
end AspisRefine.PoolHash3
end
