import CompilerRowFrameLen24
import RegistrySuccessful12
import RegistryWords10
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
local instance : Inhabited PoolV1PairCopyRowLinkV1 := ⟨⟨.OwnerOutput,0#u16,0#u16⟩⟩

/-- Positional record of the registry loop: the `k`-th pushed link is the successful
`forest_copy_link` of the `k`-th scheduled row with id `k`. -/
def RegPos24 (legacy : alloc.vec.Vec PoolV1PairCopyLinkV1) (schedule : alloc.vec.Vec PoolV1PairCopyRowLinkV1)
    (output : alloc.vec.Vec PoolV1PairCopyLinkV1) (n : Nat) : Prop :=
  output.val.length = n ∧ n ≤ schedule.val.length ∧ ∀ k, k < n → ∃ s link,
    schedule.val[k]? = some s ∧ output.val[k]? = some link ∧
      forest_copy_link (alloc.vec.Vec.deref legacy) s (u16n9 k) = ok (.Ok link)

theorem reg_pos_body24 (platform : I1.PlatformWord64) (legacy : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (schedule : alloc.vec.Vec PoolV1PairCopyRowLinkV1)
    (output : alloc.vec.Vec PoolV1PairCopyLinkV1) (failure : Option PoolV1PairTraceErrorV1) (index : Usize)
    (hinv : failure = none → RegPos24 legacy schedule output index.val) :
    I1.Returns (fun r => match r with
      | .cont p => p.2.1 = none → RegPos24 legacy schedule p.1 p.2.2.val
      | .done p => p.2 = none → RegPos24 legacy schedule p.1 schedule.val.length)
      (build_pool_v1_pair_forest_copy_registry_v1_loop.body legacy schedule output failure index) := by
  intro r hr
  unfold build_pool_v1_pair_forest_copy_registry_v1_loop.body at hr
  by_cases hlt : index < alloc.vec.Vec.len schedule
  · simp only [hlt, ↓reduceIte] at hr
    have hlt' : index.val < schedule.val.length := by
      have := (UScalar.lt_equiv index (alloc.vec.Vec.len schedule)).mp hlt
      simpa using this
    cases failure with
    | some e =>
      simp only [core.option.Option.is_none, ite_false, Bool.false_eq_true] at hr
      cases Result.ok_injective hr
      intro h; simp at h
    | none =>
      simp only [core.option.Option.is_none, ite_true] at hr
      have hp := hinv rfl
      obtain ⟨hlen, hle, hk⟩ := hp
      obtain ⟨sc, hsc, hr⟩ := I1.bind_returns _ _ _ hr
      simp only [lift, bind_ok] at hr
      obtain ⟨res, hres, hr⟩ := I1.bind_returns _ _ _ hr
      have hsc' := I2.vec_index_read schedule index sc hsc
      have hid : UScalar.cast .U16 (alloc.vec.Vec.len output) = u16n9 index.val := by
        rw [cast_u16_word10, alloc.vec.Vec.len_val]
        exact congrArg u16n9 hlen
      rw [hid] at hres
      have hsk : schedule.val[index.val]? = some sc := by
        have hg := List.getElem!_of_getElem? (List.getElem?_eq_getElem hlt')
        rw [hsc'.2, hg]
        exact List.getElem?_eq_getElem hlt'
      cases res with
      | Ok link =>
        obtain ⟨pair, hpair, hr⟩ := I1.bind_returns _ _ _ hr
        obtain ⟨next, hpush, hpair⟩ := I1.bind_returns _ _ _ hpair
        cases Result.ok_injective hpair
        try simp only [lift, bind_ok] at hr
        cases Result.ok_injective hr
        have hv := vec_push_eq output next link hpush
        have hs1 := succ_no_wrap24 platform index schedule.val.length (by have := schedule.property; omega) hlt'
        intro _
        refine ⟨?_, ?_, ?_⟩
        · show next.val.length = (Usize.wrapping_add index 1#usize).val
          rw [hv, hs1]; simp [hlen]
        · show (Usize.wrapping_add index 1#usize).val ≤ _
          rw [hs1]; omega
        · intro k hk'
          have hk2 : k < (Usize.wrapping_add index 1#usize).val := hk'
          rw [hs1] at hk2
          by_cases hkk : k < index.val
          · obtain ⟨s, l, h1, h2, h3⟩ := hk k hkk
            refine ⟨s, l, h1, ?_, h3⟩
            rw [hv, List.getElem?_append_left (by omega)]
            exact h2
          · have : k = index.val := by omega
            subst this
            refine ⟨sc, link, hsk, ?_, hres⟩
            rw [hv, List.getElem?_append_right (by omega)]
            simp [hlen]
      | Err e =>
        simp only [lift, bind_ok] at hr
        cases Result.ok_injective hr
        intro h; simp at h
  · simp only [hlt, ↓reduceIte] at hr
    cases Result.ok_injective hr
    intro hf
    have hp := hinv hf
    obtain ⟨hlen, hle, hk⟩ := hp
    have : ¬ index.val < schedule.val.length := by
      intro hh; apply hlt
      rw [UScalar.lt_equiv]; simpa using hh
    have heq : index.val = schedule.val.length := by omega
    rw [← heq]
    exact ⟨hlen, hle, hk⟩

theorem reg_pos_loop24 (platform : I1.PlatformWord64) (legacy : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (schedule : alloc.vec.Vec PoolV1PairCopyRowLinkV1)
    (output out : alloc.vec.Vec PoolV1PairCopyLinkV1) (failure fail : Option PoolV1PairTraceErrorV1) (index : Usize)
    (hinv : failure = none → RegPos24 legacy schedule output index.val)
    (h : build_pool_v1_pair_forest_copy_registry_v1_loop legacy schedule output failure index = ok (out, fail)) :
    fail = none → RegPos24 legacy schedule out schedule.val.length := by
  unfold build_pool_v1_pair_forest_copy_registry_v1_loop at h
  exact I1.loop_return_invariant
    (fun s => build_pool_v1_pair_forest_copy_registry_v1_loop.body legacy schedule s.1 s.2.1 s.2.2)
    (fun s => s.2.1 = none → RegPos24 legacy schedule s.1 s.2.2.val)
    (fun p => p.2 = none → RegPos24 legacy schedule p.1 schedule.val.length)
    (by
      rintro ⟨o, f, i⟩ hs r hr
      have key := reg_pos_body24 platform legacy schedule o f i hs r hr
      cases r <;> exact key)
    (output, failure, index) hinv (out, fail) h

/-- Positional form of the compiler registry: the `k`-th link is the successful `forest_copy_link`
(with id `k`) of the `k`-th scheduled row against the legacy registry, for every `k` (136 of them). -/
theorem registry_positional24 (platform : I1.PlatformWord64) (registry : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (h : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) :
    ∃ legacy schedule,
      aspis_statement.pool_v1.pair_forest_hiding.build_pool_v1_pair_forest_copy_row_schedule_v1 = ok (.Ok schedule) ∧
      build_pool_v1_pair_copy_registry_v1 = ok (.Ok legacy) ∧
      registry.val.length = 136 ∧ schedule.val.length = 136 ∧
      ∀ k, k < 136 → ∃ s link, schedule.val[k]? = some s ∧ registry.val[k]? = some link ∧
        forest_copy_link (alloc.vec.Vec.deref legacy) s (u16n9 k) = ok (.Ok link) := by
  have hlen := registry_success_length12 registry h
  unfold build_pool_v1_pair_forest_copy_registry_v1 at h
  obtain ⟨legacy,hl,h⟩ := I1.bind_returns _ _ _ h
  cases legacy <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h
  case Err e => simp at h
  case Ok legacy =>
    obtain ⟨schedule,hs,h⟩ := I1.bind_returns _ _ _ h
    cases schedule <;> simp only [core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    case Err e =>
      simp [build_pool_v1_pair_forest_copy_registry_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1PoolV1PairTraceErrorV1.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    case Ok schedule =>
      obtain ⟨⟨out,failure⟩,ho,h⟩ := I1.bind_returns _ _ _ h
      have pos := reg_pos_loop24 platform legacy schedule _ out none failure 0#usize
        (fun _ => ⟨by simp [alloc.vec.Vec.with_capacity], by simp, by intro k hk; simp at hk⟩) ho
      cases failure <;> simp only [Aeneas.Std.uncurry] at h
      · split at h
        · simp at h
        · cases Result.ok_injective h
          obtain ⟨p1, p2, p3⟩ := pos rfl
          refine ⟨legacy, schedule, hs, hl, hlen, by omega, ?_⟩
          intro k hk
          obtain ⟨s, link, h1, h2, h3⟩ := p3 k (by omega)
          exact ⟨s, link, h1, h2, h3⟩
      · simp at h

#print axioms reg_pos_body24
#print axioms registry_positional24
end I2
