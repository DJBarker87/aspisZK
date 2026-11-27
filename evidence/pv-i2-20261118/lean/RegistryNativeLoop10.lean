import RegistryNativeStep10
import Mathlib.Data.List.Forall2
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

theorem legacy_registry_loop_total10
    (input : alloc.vec.Vec PoolV1PairCopyRowLinkV1) (hn : input.val.length ≤ 200)
    (shapes : ∀ r ∈ input.val, LegacyRowConsistent10 r) :
    ∃ out, build_pool_v1_pair_copy_registry_v1_loop input (alloc.vec.Vec.new PoolV1PairCopyLinkV1) = ok out ∧
      List.Forall₂ NativeRowImage10 input.val out.val := by
  have total : build_pool_v1_pair_copy_registry_v1_loop input (alloc.vec.Vec.new PoolV1PairCopyLinkV1) ⦃
      out => List.Forall₂ NativeRowImage10 input.val out.val ⦄ := by
    unfold build_pool_v1_pair_copy_registry_v1_loop
    apply loop.spec_decr_nat (fun s => s.1.val.length)
      (fun s => ∃ done, input.val = done ++ s.1.val ∧ List.Forall₂ NativeRowImage10 done s.2.val)
    · rintro ⟨iter,output⟩ ⟨done,heq,old⟩
      dsimp only at heq old ⊢
      cases hit : iter.val with
      | nil =>
        have hnext : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,iter) := by
          unfold alloc.vec.into_iter.IteratorIntoIter.next
          split <;> simp_all
        unfold build_pool_v1_pair_copy_registry_v1_loop.body
        rw [hnext]
        simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry,spec_ok]
        have eq : input.val = done := by simpa [hit] using heq
        simpa only [eq] using old
      | cons scheduled xs =>
        have xb : xs.length ≤ Usize.max := by
          have hb := alloc.vec.Vec.property iter
          rw [hit] at hb
          simp only [List.length_cons] at hb
          omega
        let next : alloc.vec.Vec PoolV1PairCopyRowLinkV1 := alloc.vec.Vec.from xs xb
        have hnext : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some scheduled,next) := by
          unfold alloc.vec.into_iter.IteratorIntoIter.next
          split <;> simp_all [next]
        have hs : LegacyRowConsistent10 scheduled := by
          apply shapes
          rw [heq,hit]
          simp
        have outlen : output.val.length ≤ 200 := by
          have he := congrArg List.length heq
          have ho := old.length_eq
          simp only [List.length_append] at he
          omega
        have cap : output.val.length < Usize.max := by scalar_tac
        apply spec_mono (legacy_registry_body_total10 iter next scheduled output hnext hs cap)
        rintro cf ⟨out,link,rfl,vals,image⟩
        refine ⟨⟨done ++ [scheduled],?_,?_⟩,?_⟩
        · simpa [next,hit,List.append_assoc] using heq
        · rw [vals]
          exact List.rel_append old (.cons image .nil)
        · simp [next]
    · exact ⟨[],by simp,by simp [alloc.vec.Vec.new]⟩
  exact spec_return7 _ _ total

#print axioms legacy_registry_loop_total10
end I2
