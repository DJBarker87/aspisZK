import RegistryStages10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_forest_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

def keepScheduled10 (x : PoolV1PairCopyRowLinkV1) : Bool :=
  match x.kind with
  | .PrivatePathCurrent _ | .PrivatePathLeft _ | .PrivatePathRight _ => false
  | _ => true

theorem stripped_schedule_total10 (platform : I1.PlatformWord64)
    (scheduled : Slice PoolV1PairCopyRowLinkV1) (hlen : scheduled.val.length ≤ 200) :
    ∃ out, links_without_private_paths scheduled = ok out ∧
      out.val = scheduled.val.filter keepScheduled10 := by
  have total : links_without_private_paths scheduled ⦃ out =>
      out.val = scheduled.val.filter keepScheduled10 ⦄ := by
    unfold links_without_private_paths links_without_private_paths_loop
    apply loop.spec_decr_nat (fun s => scheduled.val.length-s.2.val)
      (fun s => s.2.val ≤ scheduled.val.length ∧
        s.1.val ++ (scheduled.val.drop s.2.val).filter keepScheduled10 = scheduled.val.filter keepScheduled10)
    · rintro ⟨buf,i⟩ ⟨hi,hbuf⟩
      dsimp only at hi hbuf ⊢
      unfold links_without_private_paths_loop.body
      by_cases hlt : i < scheduled.len
      · have ib : i.val < scheduled.val.length := by simpa [Slice.len] using hlt
        simp only [hlt,↓reduceIte]
        apply spec_bind (Slice.index_usize_spec scheduled i (by simpa [Slice.length] using ib))
        intro x hx
        have dx : scheduled.val.drop i.val = x :: scheduled.val.drop (i.val+1) := by
          rw [List.drop_eq_getElem_cons ib]
          congr 1
          exact hx.symm
        have step := wrap_add_small platform i 1#usize (by simp; omega)
        change (i.wrapping_add 1#usize).val = i.val+1 at step
        have blen : buf.val.length ≤ 200 := by
          have e := congrArg List.length hbuf
          have f := List.length_filter_le keepScheduled10 scheduled.val
          simp only [List.length_append] at e
          omega
        have cap : buf.val.length < Usize.max := by scalar_tac
        rw [dx] at hbuf
        cases x with
        | mk kind pr cr =>
          cases kind <;> simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry,
            Bool.false_eq_true,Bool.true_eq,↓reduceIte] <;>
            simp only [keepScheduled10,List.filter_cons,Bool.false_eq_true,Bool.true_eq,↓reduceIte] at hbuf
          all_goals first
          | (apply spec_bind (alloc.vec.Vec.push_spec buf _ cap)
             intro next hn
             simp only [lift,bind_tc_eq,bind_ok,spec_ok]
             try dsimp only
             refine ⟨⟨by rw [step]; omega,?_⟩,by rw [step]; omega⟩
             rw [hn,step]
             simpa only [List.append_assoc,List.singleton_append] using hbuf)
          | (simp only [lift,bind_tc_eq,bind_ok,spec_ok]
             try dsimp only
             refine ⟨⟨by rw [step]; omega,?_⟩,by rw [step]; omega⟩
             simpa only [step] using hbuf)
      · have ib : ¬i.val < scheduled.val.length := by simpa [Slice.len] using hlt
        simp only [hlt,↓reduceIte,spec_ok]
        have eq : i.val = scheduled.val.length := by omega
        simpa [eq] using hbuf
    · simp [alloc.vec.Vec.new]
  exact spec_return7 _ _ total

#print axioms stripped_schedule_total10
end I2
