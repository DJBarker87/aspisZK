import CarryOrigins12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def LegacyValueShape12 (l : PoolV1PairCopyLinkV1) : Prop :=
  match l.kind with
  | .ValueSource f =>
    tuple_cells (UScalar.cast .Usize l.producer.row) 0#usize 1#usize false = ok l.producer ∧
    tuple_cells (UScalar.cast .Usize l.consumer.row) 10#usize 1#usize false = ok l.consumer ∧
    l.weight = (if f=1#u8 then .PrivateTransferOnly else .One)
  | .ConservationInput => tuple_cells 960#usize 10#usize 1#usize false = ok l.producer ∧ tuple_cells 966#usize 0#usize 1#usize false = ok l.consumer
  | .ConservationRecipient => tuple_cells 962#usize 10#usize 1#usize false = ok l.producer ∧ tuple_cells 966#usize 1#usize 1#usize false = ok l.consumer
  | .ConservationChange => tuple_cells 964#usize 10#usize 1#usize false = ok l.producer ∧ tuple_cells 967#usize 1#usize 1#usize false = ok l.consumer
  | .ConservationPartial => tuple_cells 966#usize 2#usize 1#usize false = ok l.producer ∧ tuple_cells 967#usize 0#usize 1#usize false = ok l.consumer
  | _ => True

theorem legacy_value_body12 iter output cf
    (old : ∀ l ∈ output.val, LegacyValueShape12 l)
    (h : build_pool_v1_pair_copy_registry_v1_loop.body iter output = ok cf) :
    match cf with
    | .done out => ∀ l ∈ out.val, LegacyValueShape12 l
    | .cont (_,out) => ∀ l ∈ out.val, LegacyValueShape12 l := by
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
      case ValueSource f =>
        obtain ⟨prod,hp,hm⟩ := I1.bind_returns _ _ _ hm
        obtain ⟨cons,hc,hm⟩ := I1.bind_returns _ _ _ hm
        change tuple_cells _ _ _ _ = ok cons at hc
        have ep := carry_tuple_row12 _ _ _ _ _ hp
        have ec := carry_tuple_row12 _ _ _ _ _ hc
        by_cases h1 : f=1#u8
        all_goals
          simp only [h1,↓reduceIte,bind_ok] at hm
          cases Result.ok_injective hm
          simp only [LegacyValueShape12,ep,ec,h1,↓reduceIte]
          exact ⟨hp,hc,trivial⟩
      all_goals
        repeat' first
          | (solve | cases Result.ok_injective hm; simp_all [LegacyValueShape12,aux_tuple])
          | (obtain ⟨v,hv,hm⟩ := I1.bind_returns _ _ _ hm)
          | split at hm

theorem legacy_value_loop12 iter output out
    (old : ∀ l ∈ output.val, LegacyValueShape12 l)
    (h : build_pool_v1_pair_copy_registry_v1_loop iter output = ok out) :
    ∀ l ∈ out.val, LegacyValueShape12 l := by
  apply I1.loop_return_invariant
    (fun s => build_pool_v1_pair_copy_registry_v1_loop.body s.1 s.2)
    (fun s => ∀ l ∈ s.2.val, LegacyValueShape12 l)
    (fun out => ∀ l ∈ out.val, LegacyValueShape12 l) ?_ (iter,output) old out h
  rintro ⟨iter,output⟩ old cf hh
  cases cf with
  | done out => exact legacy_value_body12 iter output (.done out) old hh
  | cont pair =>
    rcases pair with ⟨next,out⟩
    exact legacy_value_body12 iter output (.cont (next,out)) old hh

theorem legacy_value_registry12 registry
    (h : build_pool_v1_pair_copy_registry_v1 = ok (.Ok registry)) :
    ∀ l ∈ registry.val, LegacyValueShape12 l := by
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
    have shape := legacy_value_loop12 iter _ out
      (by intro l hl; simp [alloc.vec.Vec.with_capacity] at hl) ho
    split at h
    · simp at h
    · cases Result.ok_injective h
      exact shape


#print axioms legacy_value_body12
#print axioms legacy_value_loop12
#print axioms legacy_value_registry12
end I2
