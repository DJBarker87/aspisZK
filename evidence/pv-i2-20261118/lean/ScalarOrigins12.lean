import RegistryLegacyNative10
import RegistryTop8
import I2Closures9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def LegacyScalarShape12 (l : PoolV1PairCopyLinkV1) : Prop :=
  match l.kind with
  | .OwnerOutput => tuple_cells 11#usize 0#usize 8#usize false = ok l.producer ∧ tuple_cells 28#usize 0#usize 8#usize false = ok l.consumer
  | .NullifierKey => tuple_cells 12#usize 0#usize 8#usize false = ok l.producer ∧ tuple_cells 412#usize 0#usize 8#usize false = ok l.consumer
  | .InputSaltHead => tuple_cells 44#usize 2#usize 6#usize false = ok l.producer ∧ tuple_cells 428#usize 0#usize 6#usize false = ok l.consumer
  | .InputSaltTail => tuple_cells 60#usize 0#usize 2#usize false = ok l.producer ∧ tuple_cells 428#usize 6#usize 2#usize false = ok l.consumer
  | _ => True

theorem legacy_scalar_body12 iter output cf
    (old : ∀ l ∈ output.val, LegacyScalarShape12 l)
    (h : build_pool_v1_pair_copy_registry_v1_loop.body iter output = ok cf) :
    match cf with
    | .done out => ∀ l ∈ out.val, LegacyScalarShape12 l
    | .cont (_,out) => ∀ l ∈ out.val, LegacyScalarShape12 l := by
  unfold build_pool_v1_pair_copy_registry_v1_loop.body at h
  obtain ⟨⟨o,next⟩,hn,h⟩ := I1.bind_returns _ _ _ h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact old
  | some scheduled =>
    obtain ⟨⟨it,kind,producer,consumer,weight⟩,hm,h⟩ := I1.bind_returns _ _ _ h
    simp only [lift,bind_ok] at h
    obtain ⟨out,hpush,h⟩ := I1.bind_returns _ _ _ h
    cases Result.ok_injective h
    intro l hl
    rw [vec_push_eq _ _ _ hpush] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact old l hl
    · have he := List.mem_singleton.mp hl
      subst l
      cases hk : scheduled.kind <;> simp only [hk,lift,bind_ok] at hm
      all_goals
        repeat' first
          | (solve | cases Result.ok_injective hm; simp_all [LegacyScalarShape12])
          | (obtain ⟨v,hv,hm⟩ := I1.bind_returns _ _ _ hm)
          | split at hm

theorem legacy_scalar_loop12 iter output out
    (old : ∀ l ∈ output.val, LegacyScalarShape12 l)
    (h : build_pool_v1_pair_copy_registry_v1_loop iter output = ok out) :
    ∀ l ∈ out.val, LegacyScalarShape12 l := by
  apply I1.loop_return_invariant
    (fun s => build_pool_v1_pair_copy_registry_v1_loop.body s.1 s.2)
    (fun s => ∀ l ∈ s.2.val, LegacyScalarShape12 l)
    (fun out => ∀ l ∈ out.val, LegacyScalarShape12 l) ?_ (iter,output) old out h
  rintro ⟨iter,output⟩ old cf hh
  cases cf with
  | done out => exact legacy_scalar_body12 iter output (.done out) old hh
  | cont pair =>
    rcases pair with ⟨next,out⟩
    exact legacy_scalar_body12 iter output (.cont (next,out)) old hh

theorem legacy_scalar_registry12 registry
    (h : build_pool_v1_pair_copy_registry_v1 = ok (.Ok registry)) :
    ∀ l ∈ registry.val, LegacyScalarShape12 l := by
  unfold build_pool_v1_pair_copy_registry_v1 at h
  obtain ⟨schedule,hs,h⟩ := I1.bind_returns _ _ _ h
  cases schedule <;> simp only [core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h
  case Err e =>
    simp [build_pool_v1_pair_copy_registry_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1PoolV1PairTraceErrorV1.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  case Ok schedule =>
    obtain ⟨iter,hi,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨out,ho,h⟩ := I1.bind_returns _ _ _ h
    have shape := legacy_scalar_loop12 iter _ out
      (by intro l hl; simp [alloc.vec.Vec.with_capacity] at hl) ho
    split at h
    · simp at h
    · cases Result.ok_injective h
      exact shape

#print axioms legacy_scalar_body12
#print axioms legacy_scalar_loop12
#print axioms legacy_scalar_registry12
end I2
