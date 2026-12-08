import RegistryTop8
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

/-- A model of just the row-specialized try_reserve_exact type, NOT of the emitted external. -/
abbrev RowReserve8 := Type → alloc.vec.Vec PoolV1PairCopyRowLinkV1 → Usize →
  Result (core.result.Result Unit alloc.collections.TryReserveError × alloc.vec.Vec PoolV1PairCopyRowLinkV1)

def badScheduled8 : PoolV1PairCopyRowLinkV1 :=
  ⟨.PrivatePathCurrent 255#u8,0#u16,0#u16⟩

def singletonRows8 (x : PoolV1PairCopyRowLinkV1) : alloc.vec.Vec PoolV1PairCopyRowLinkV1 :=
  alloc.vec.Vec.from [x] (by scalar_tac)

def reserveTypeModel8 : RowReserve8 := fun _ input _ =>
  ok (.Ok (), alloc.vec.Vec.from
    (input.val.map fun link => {link with kind := .PrivatePathCurrent 255#u8})
    (by simpa only [List.length_map] using input.property))

def ownerScheduled8 : PoolV1PairCopyRowLinkV1 := ⟨.OwnerOutput,0#u16,0#u16⟩

theorem reserve_model_same_endpoints8 input count :
    ∃ output, reserveTypeModel8 alloc.alloc.Global input count = ok (.Ok (), output) ∧
      output.val.length = input.val.length ∧
      output.val.map (fun link => (link.producer_row,link.consumer_row)) =
        input.val.map (fun link => (link.producer_row,link.consumer_row)) := by
  refine ⟨_,rfl,?_,?_⟩
  · simp [reserveTypeModel8]
  · simp [reserveTypeModel8,List.map_map,Function.comp_def]

/-- The try_reserve_exact TYPE alone does not imply content preservation.
This is not a successful-entry counterexample. -/
theorem reserve_type_not_preserving8 :
    ∃ (reserve : RowReserve8) (input output : alloc.vec.Vec PoolV1PairCopyRowLinkV1),
      reserve alloc.alloc.Global input 72#usize = ok (.Ok (), output) ∧
      input.val = [ownerScheduled8] ∧ output.val = [badScheduled8] ∧
      badScheduled8.kind = .PrivatePathCurrent 255#u8 := by
  exact ⟨reserveTypeModel8,
    singletonRows8 ownerScheduled8,_,rfl,by simp [singletonRows8],
    by simp [singletonRows8,reserveTypeModel8,ownerScheduled8,badScheduled8],rfl⟩

/-- A successful schedule exposes the very try_reserve_exact Ok return subsequently consumed
by loop1; the Err branch returns Err Shape and cannot produce Ok schedule. -/
theorem schedule_reserve_boundary8 schedule
    (h : aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1 = ok (.Ok schedule)) :
    ∃ before reserved count,
      alloc.vec.Vec.try_reserve_exact alloc.alloc.Global before count = ok (.Ok (), reserved) ∧
      aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1_loop1
        reserved none 0#usize = ok (schedule,none) := by
  unfold aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1 at h
  obtain ⟨legacy,hl,h⟩ := I1.bind_returns _ _ _ h
  cases legacy <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h
  case Err e => simp at h
  case Ok legacy =>
    obtain ⟨stripped,hstrip,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨before,hbefore,h⟩ := I1.bind_returns _ _ _ h
    simp only [lift,bind_ok] at h
    obtain ⟨⟨r1,reserved⟩,hr,h⟩ := I1.bind_returns _ _ _ h
    simp only [Aeneas.Std.uncurry] at h
    cases r1 with
    | Err _ => simp at h
    | Ok u =>
      cases u
      obtain ⟨⟨out,failure⟩,ho,h⟩ := I1.bind_returns _ _ _ h
      simp only [Aeneas.Std.uncurry] at h
      cases failure <;> simp only at h
      · split at h
        · simp at h
        · obtain ⟨counts,hc,h⟩ := I1.bind_returns _ _ _ h
          cases counts <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h
          · cases Result.ok_injective h
            exact ⟨before,reserved,_,hr,ho⟩
          · simp at h
      · simp at h

#print axioms reserve_model_same_endpoints8
#print axioms reserve_type_not_preserving8
#print axioms schedule_reserve_boundary8
end I2
