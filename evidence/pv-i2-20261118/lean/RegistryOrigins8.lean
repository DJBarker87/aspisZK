import ForestPath7
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_tree_hiding
local instance : Inhabited PoolV1PairCopyRowLinkV1 := ⟨⟨.OwnerOutput,0#u16,0#u16⟩⟩
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def RegistryOrigins8 (legacy : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (schedule : alloc.vec.Vec PoolV1PairCopyRowLinkV1)
    (output : alloc.vec.Vec PoolV1PairCopyLinkV1) : Prop :=
  ∀ link ∈ output.val, ∃ scheduled ∈ schedule.val, ∃ id,
    forest_copy_link (alloc.vec.Vec.deref legacy) scheduled id = ok (.Ok link)

theorem registry_loop_origins8 legacy schedule output failure index out fail
    (old : RegistryOrigins8 legacy schedule output)
    (h : build_pool_v1_pair_forest_copy_registry_v1_loop legacy schedule output failure index = ok (out,fail)) :
    RegistryOrigins8 legacy schedule out := by
  apply I1.loop_return_invariant
    (fun s => build_pool_v1_pair_forest_copy_registry_v1_loop.body legacy schedule s.1 s.2.1 s.2.2)
    (fun s => RegistryOrigins8 legacy schedule s.1)
    (fun s => RegistryOrigins8 legacy schedule s.1) ?_ (output,failure,index) old (out,fail) h
  rintro ⟨buf,failure,index⟩ hi res hh
  dsimp only at hi
  unfold build_pool_v1_pair_forest_copy_registry_v1_loop.body at hh
  dsimp only at hh
  split at hh
  · split at hh
    · obtain ⟨scheduled,hs,hh⟩ := I1.bind_returns _ _ _ hh
      simp only [lift,bind_ok] at hh
      obtain ⟨res,hr,hh⟩ := I1.bind_returns _ _ _ hh
      cases res with
      | Ok link =>
        obtain ⟨pair,hpair,hh⟩ := I1.bind_returns _ _ _ hh
        obtain ⟨next,hpush,hpair⟩ := I1.bind_returns _ _ _ hpair
        cases Result.ok_injective hpair
        try simp only [lift,bind_ok] at hh
        cases Result.ok_injective hh
        change RegistryOrigins8 legacy schedule next
        intro l hl
        rw [vec_push_eq buf next link hpush] at hl
        rcases List.mem_append.mp hl with hold | hnew
        · exact hi l hold
        · have eq : l = link := List.mem_singleton.mp hnew
          subst l
          have smem := (vec_index_read schedule index scheduled hs).2
          have bound := (vec_index_read schedule index scheduled hs).1
          refine ⟨scheduled,?_,_,hr⟩
          rw [smem,List.getElem!_of_getElem? (List.getElem?_eq_getElem bound)]
          exact List.getElem_mem bound
      | Err error =>
        simp only [lift,bind_ok] at hh
        cases Result.ok_injective hh
        exact hi
    · cases Result.ok_injective hh
      exact hi
  · cases Result.ok_injective hh
    exact hi

#print axioms registry_loop_origins8
end I2
