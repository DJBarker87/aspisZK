import EndpointCounts10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

theorem counter_zero_budget10 f xs (h : ∀ r, rowCount10 f xs r ≤ 2) :
    CounterBudget10 f xs (Array.repeat 1024#usize 0#u8) := by
  intro r hr
  rw [Array.getElem!_Nat_eq,Array.repeat_val]
  change ((List.replicate 1024 0#u8)[r]!).val + rowCount10 f xs r ≤ 2
  simpa only [List.getElem!_replicate,hr,↓reduceIte,UScalar.ofNatCore_val_eq,Nat.zero_add] using h r

theorem endpoint_counts_total10 (links : Slice PoolV1PairCopyRowLinkV1)
    (safe : EndpointSafe10 links.val) :
    ∃ pc, endpoint_counts links = ok (.Ok pc) := by
  have h : endpoint_counts links ⦃ r => ∃ pc, r = .Ok pc ⦄ := by
    unfold endpoint_counts
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_tc_eq,bind_ok]
    apply endpoint_counts_loop_total10 links safe.1 _ _ _ rfl (by simp)
    · simpa using counter_zero_budget10 (fun x => x.producer_row) links.val (fun r => (safe.2 r).1)
    · simpa using counter_zero_budget10 (fun x => x.consumer_row) links.val (fun r => (safe.2 r).2)
  obtain ⟨r,hr,pc,eq⟩ := spec_return7 _ _ h
  exact ⟨pc,eq ▸ hr⟩

theorem forest_counts_eq_legacy10 (links : Slice PoolV1PairCopyRowLinkV1) :
    aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts links = endpoint_counts links := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts endpoint_counts
    aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts_loop endpoint_counts_loop
    aspis_statement.pool_v1.pair_forest_hiding.endpoint_counts_loop.body endpoint_counts_loop.body
  rfl

#print axioms counter_zero_budget10
#print axioms endpoint_counts_total10
#print axioms forest_counts_eq_legacy10
end I2
