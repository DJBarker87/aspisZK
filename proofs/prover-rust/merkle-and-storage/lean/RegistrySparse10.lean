import RegistryModel10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def finiteCounterSafe10 (f : PoolV1PairCopyRowLinkV1 → U16)
    (xs : List PoolV1PairCopyRowLinkV1) : Prop :=
  ∀ x ∈ xs, rowCount10 f xs (f x).val ≤ 2

theorem count_any_row10 f xs (h : finiteCounterSafe10 f xs) :
    ∀ r, rowCount10 f xs r ≤ 2 := by
  intro r
  by_cases hm : ∃ x ∈ xs, (f x).val = r
  · obtain ⟨x,hx,eq⟩ := hm
    simpa only [eq] using h x hx
  · have hz : rowCount10 f xs r = 0 := by
      clear h
      unfold rowCount10
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have neq : (f x).val ≠ r := by intro he; exact hm ⟨x,by simp,he⟩
        have tail : ¬∃ y ∈ xs, (f y).val = r := by
          rintro ⟨y,hy,he⟩
          exact hm ⟨y,by simp [hy],he⟩
        simp only [List.countP_cons,neq,decide_false,↓reduceIte,Nat.add_zero]
        exact ih tail
    omega

theorem legacy_finite_sparse10 :
    finiteCounterSafe10 (·.producer_row) legacyRows10 ∧
    finiteCounterSafe10 (·.consumer_row) legacyRows10 := by
  unfold finiteCounterSafe10
  decide

theorem legacy_row_bounds10 :
    ∀ x ∈ legacyRows10, x.producer_row.val < 1024 ∧ x.consumer_row.val < 1024 := by
  decide

theorem legacy_endpoint_safe10 : EndpointSafe10 legacyRows10 := by
  refine ⟨legacy_row_bounds10,?_⟩
  intro r
  exact ⟨count_any_row10 _ _ legacy_finite_sparse10.1 r,
    count_any_row10 _ _ legacy_finite_sparse10.2 r⟩

#print axioms count_any_row10
#print axioms legacy_finite_sparse10
#print axioms legacy_row_bounds10
#print axioms legacy_endpoint_safe10
end I2
