import RegistryKindEq10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

theorem first_kind_total10 (platform : I1.PlatformWord64)
    (legacy : Slice PoolV1PairCopyLinkV1) (kind : PoolV1PairCopyRowLinkKindV1)
    (hlen : legacy.val.length ≤ 200)
    (member : ∃ k, ∃ hk : k < legacy.val.length, (legacy.val[k]'hk).kind = kind) :
    ∃ found, first_link_of_kind legacy kind = ok (some found) ∧
      ∃ hb : found.val < legacy.val.length, (legacy.val[found.val]'hb).kind = kind := by
  have total : first_link_of_kind legacy kind ⦃ r => ∃ found, r = some found ∧
      ∃ hb : found.val < legacy.val.length, (legacy.val[found.val]'hb).kind = kind ⦄ := by
    unfold first_link_of_kind first_link_of_kind_loop
    apply loop.spec_decr_nat (fun i => legacy.val.length-i.val)
      (fun i => i.val ≤ legacy.val.length ∧
        ∃ k, ∃ hk : k < legacy.val.length, i.val ≤ k ∧ (legacy.val[k]'hk).kind = kind)
    · intro index ⟨hi,k,hk,hge,hkind⟩
      unfold first_link_of_kind_loop.body
      have hit : index < legacy.len := by change index.val < legacy.val.length; omega
      simp only [hit,↓reduceIte]
      apply spec_bind (Slice.index_usize_spec legacy index (by change index.val < legacy.val.length; omega))
      intro x hx
      rw [native_kind_eq10]
      simp only [bind_tc_eq,bind_ok]
      by_cases heq : x.kind = kind
      · simp only [heq,decide_true,↓reduceIte,spec_ok]
        refine ⟨index,rfl,by change index.val < legacy.val.length; omega,?_⟩
        rw [← hx]
        exact heq
      · simp only [heq,decide_false,Bool.false_eq_true,↓reduceIte,lift,bind_tc_eq,bind_ok,spec_ok]
        have step := wrap_add_small platform index 1#usize (by simp; omega)
        change (index.wrapping_add 1#usize).val = index.val+1 at step
        have neq : k ≠ index.val := by
          intro e
          subst k
          rw [← hx] at hkind
          exact heq hkind
        refine ⟨⟨by rw [step]; omega,k,hk,by rw [step]; omega,hkind⟩,?_⟩
        rw [step]
        omega
    · obtain ⟨k,hk,hkind⟩ := member
      exact ⟨by simp,k,hk,by simp,hkind⟩
  obtain ⟨r,hr,found,eq,hb,hkind⟩ := spec_return7 _ _ total
  subst r
  exact ⟨found,hr,hb,hkind⟩

#print axioms first_kind_total10
end I2
