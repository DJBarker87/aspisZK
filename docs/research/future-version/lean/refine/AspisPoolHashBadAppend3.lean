import AspisPoolHashBadValidation3

/-! A conditional finite-cell counterexample, discharged by the certificate
consumer. The old append proposition is left unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

theorem bad_append3 (h : Nat → Digest12) (bad oldRoot : Digest12)
    (cells : ∀ i < 20, aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1)))
    (mixed : aspis_statement.pool_v1.format.pool_v1_tree_parent (h 19) (h 0) = .ok bad) :
    ∃ append : AppendOneV1, IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots
      ⟨524287#u64,oldRoot,badFrontier3 h⟩ (h 0) (badEmpty3 h) =
      .ok (.Ok (⟨524288#u64,bad,nextFrontier3 h⟩,append)) := by
  have carry := bad_carry_trace3 h (fun i hi => cells i (by omega))
  have level : index3 19 (by decide) = (19#usize) := by
    apply UScalar.eq_of_val_eq
    simp only [index_val3,UScalar.ofNatCore_val_eq]
  rw [level] at carry
  have reconstruction := bad_append_root3 h bad mixed
  rw [level] at reconstruction
  have rootImage : IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
      ⟨524288#u64,Array.repeat 8#usize (0#u32),nextFrontier3 h⟩ (badEmpty3 h) (19#usize) = .ok (.Ok bad) := by
    rw [reconstruct_root_irrelevant3 (524288#u64) (Array.repeat 8#usize (0#u32)) bad
      (nextFrontier3 h) (badEmpty3 h) (19#usize)]
    exact reconstruction
  obtain ⟨_,update,rfl⟩ := spec_result (Array.update_spec (badFrontier3 h) (19#usize) (h 19) (by scalar_tac))
  change Array.update (badFrontier3 h) (19#usize) (h 19) = .ok (nextFrontier3 h) at update
  obtain ⟨cap,capacity,value⟩ := spec_result capacity3
  have exactCap : cap = (1048576#u64) := by apply UScalar.eq_of_val_eq; simpa using value
  subst cap
  obtain ⟨history,location,_⟩ := root_location_success (524288#u64)
  refine ⟨⟨524287#u64,524288#u64,bad,history⟩,?_⟩
  unfold IncrementalMerkleTreeV1.append_one_to_validated_with_empty_roots append_one_core_v1
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH aspis_core.field.M31.ZERO
  simp only [capacity,show ¬(524287#u64) = 1048576#u64 from by decide,ite_false,
    carry,bind_ok,uncurry_apply_pair,lift,
    show U64.wrapping_add (524287#u64) (1#u64) = 524288#u64 from rfl,
    show ¬(19#usize) = 20#usize from by decide,update,rootImage,location]

theorem tree_append_false_of_cells3 (h : Nat → Digest12) (bad : Digest12)
    (canonical : ∀ i < 20, CanonicalWords11 (h i))
    (cells : ∀ i < 20, aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1)))
    (mixed : aspis_statement.pool_v1.format.pool_v1_tree_parent (h 19) (h 0) = .ok bad)
    (different : h 20 ≠ bad) : ¬TreeAppendGoal12 := by
  intro goal
  obtain ⟨append,actual⟩ := bad_append3 h bad (h 0) cells mixed
  obtain ⟨next,append',success,_,_,_,_,_,_,_,valid⟩ := goal (524287#u64) (h 0) (h 0)
    (badFrontier3 h) (badEmpty3 h) (by scalar_tac) (canonical 0 (by decide))
    (bad_frontier_canonical3 h canonical) (bad_empty_canonical3 h canonical) (bad_initial_shape3 h)
  have pair : (next,append') = ((⟨524288#u64,bad,nextFrontier3 h⟩ : Tree12),append) := by
    have eq := success.symm.trans actual
    simp only [Result.ok.injEq] at eq
    exact core.result.Result.Ok.inj eq
  have tree := congrArg Prod.fst pair
  dsimp only at tree
  rw [tree,bad_validation3 h bad cells different] at valid
  simp only [Result.ok.injEq] at valid
  cases valid

#print axioms bad_append3
#print axioms tree_append_false_of_cells3
end AspisRefine.PoolHash3
end
