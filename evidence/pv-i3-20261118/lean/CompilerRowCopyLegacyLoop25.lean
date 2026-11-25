import CompilerRowCopyLegacy25
namespace I3
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

/-- Row image and tuple model of one legacy registry link. -/
def LegacyImage25 (r : PoolV1PairCopyRowLinkV1) (L : PoolV1PairCopyLinkV1) : Prop :=
  NativeRowImage10 r L ∧ LegacyLink25 r L

theorem legacy_loop25
    (input : alloc.vec.Vec PoolV1PairCopyRowLinkV1) (hn : input.val.length ≤ 200)
    (shapes : ∀ r ∈ input.val, LegacyRowConsistent10 r) :
    ∃ out, build_pool_v1_pair_copy_registry_v1_loop input (alloc.vec.Vec.new PoolV1PairCopyLinkV1) = ok out ∧
      List.Forall₂ LegacyImage25 input.val out.val := by
  have total : build_pool_v1_pair_copy_registry_v1_loop input (alloc.vec.Vec.new PoolV1PairCopyLinkV1) ⦃
      out => List.Forall₂ LegacyImage25 input.val out.val ⦄ := by
    unfold build_pool_v1_pair_copy_registry_v1_loop
    apply loop.spec_decr_nat (fun s => s.1.val.length)
      (fun s => ∃ done, input.val = done ++ s.1.val ∧ List.Forall₂ LegacyImage25 done s.2.val)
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
        apply spec_mono (legacy_body25 iter next scheduled output hnext hs cap)
        rintro cf ⟨out,link,rfl,vals,image,model⟩
        refine ⟨⟨done ++ [scheduled],?_,?_⟩,?_⟩
        · simpa [next,hit,List.append_assoc] using heq
        · rw [vals]
          exact List.rel_append old (.cons ⟨image,model⟩ .nil)
        · simp [next]
    · exact ⟨[],by simp,by simp [alloc.vec.Vec.new]⟩
  exact spec_return7 _ _ total

/-- The legacy registry the compiler builds is the image of `legacyRows10` under the per-kind
model: kind, weight and the two `tuple_cells` equations. -/
theorem legacy_registry_is25 (platform : I1.PlatformWord64) :
    ∃ registry, build_pool_v1_pair_copy_registry_v1 = ok (.Ok registry) ∧
      List.Forall₂ LegacyImage25 legacyRows10 registry.val ∧ registry.val.length = 127 := by
  obtain ⟨out,h,images⟩ := legacy_loop25 legacyVec10 (by decide)
    (by simpa [legacyVec10] using legacy_rows_consistent10)
  change List.Forall₂ LegacyImage25 legacyRows10 out.val at images
  have hlen : out.val.length = 127 := by
    have he := images.length_eq
    rw [legacy_rows_length10] at he
    omega
  refine ⟨out,?_,images,hlen⟩
  unfold build_pool_v1_pair_copy_registry_v1
  rw [legacy_schedule_returns10 platform]
  simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq,bind_ok,alloc.vec.IntoIteratorVec.into_iter,alloc.vec.Vec.with_capacity]
  rw [h]
  simp [alloc.vec.Vec.len,hlen,aspis_statement.pool_v1.pair_tree_hiding.POOL_V1_PAIR_COPY_ROW_LINKS_V1,
    bind_tc_eq,bind_ok]

#print axioms legacy_loop25
#print axioms legacy_registry_is25
end I3
