import TupleConstructor6
import PathBranches6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace
local instance : Inhabited PoolV1PairTupleLimbV1 := ⟨.Zero⟩
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem tuple_cells8_read (platform : I1.PlatformWord64) row start tweak tuple
    (h : aspis_statement.pool_v1.pair_forest_trace.tuple_cells row start 8#usize tweak = ok tuple) :
    ∀ lane : Usize, lane.val < 16 → tuple.limbs[lane.val]! =
      if lane.val < 8 then pathTupleLimb row start tweak (registryBankKind row.val) lane else .Zero := by
  obtain ⟨out,hloop,htuple⟩ := tuple_cells_bank row start 8#usize tweak tuple h
  subst tuple
  apply I1.loop_return_invariant
    (fun p => aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop.body row start 8#usize tweak
      (registryBankKind row.val) p.1 p.2)
    (fun p => p.1.end.val = 8 ∧ p.1.start.val ≤ 8 ∧ ∀ lane : Usize, lane.val < 16 →
      p.2[lane.val]! = if lane.val < p.1.start.val then
        pathTupleLimb row start tweak (registryBankKind row.val) lane else .Zero)
    (fun a => ∀ lane : Usize, lane.val < 16 → a[lane.val]! = if lane.val < 8 then
      pathTupleLimb row start tweak (registryBankKind row.val) lane else .Zero)
    ?_ ({start := 0#usize,«end» := 8#usize},Array.repeat 16#usize .Zero)
    ⟨by simp,by simp,by
      intro lane hl
      dsimp only
      rw [Array.getElem!_Nat_eq,Array.repeat_val]
      simp only [show (16#usize).val = 16 from rfl,show (0#usize).val = 0 from rfl,
        Nat.not_lt_zero,↓reduceIte,List.getElem!_replicate,hl]⟩ out hloop
  rintro ⟨iter,limbs⟩ ⟨he,hs,hinv⟩ res hh
  dsimp only at he hs hinv
  have original := hh
  unfold aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop.body at hh
  obtain ⟨⟨o,iter1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    cases Result.ok_injective hh
    have ee := small_range_none iter iter1 he hs hn
    simpa only [ee] using hinv
  | some i =>
    simp only [lift,bind_ok] at hh
    obtain ⟨⟨iterOut,offset⟩,hoff,hh⟩ := I1.bind_returns _ _ _ hh
    try simp only [lift,bind_ok] at hh
    obtain ⟨out',hu,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    obtain ⟨ei,en,ee,elt⟩ := small_range_some iter iter1 i he hs hn
    have step := tuple_constructor_step platform row start tweak (registryBankKind row.val)
      iter limbs iter1 iterOut i out' (by have v := congrArg UScalar.val ei; omega) hn original
    have eqit := step.1
    subst iterOut
    change iter1.end.val = 8 ∧ iter1.start.val ≤ 8 ∧ _
    refine ⟨by simpa only [ee] using he,by omega,?_⟩
    intro lane hl
    by_cases hil : i = lane
    · subst lane
      have vi := congrArg UScalar.val ei
      rw [if_pos (by omega : i.val < iter1.start.val)]
      exact step.2.1
    · have hne : i.val ≠ lane.val := by intro eq; exact hil (UScalar.eq_of_val_eq eq)
      rw [step.2.2 lane.val hne,hinv lane hl]
      have vi := congrArg UScalar.val ei
      change i.val = iter.start.val at vi
      have same : (lane.val < iter.start.val) ↔ (lane.val < iter1.start.val) := by omega
      simp only [same]

#print I2.StdRangeInclusiveContains
#print I2.stdRangeInclusiveContains_model
#print I2.native_registry_read
#print I2.canonical_tweak_cancel
#print axioms I2.stdRangeInclusiveContains_model
#print axioms I2.path_node_kind_draft
#print axioms I2.initial_node_kind_draft
#print axioms I2.initial_zero_kind_draft
#print axioms I2.path_successor_writer_draft
#print axioms I2.path_initial_writer_draft
#print axioms I2.merge_check_read
#print axioms I2.merged_loop_complement
#print axioms I2.registry_bank_read
#print axioms I2.native_registry_read
#print axioms I2.tuple_cells_bank
#print axioms I2.negative_tweak
#print axioms I2.field_add_value
#print axioms I2.canonical_tweak_cancel
#print axioms I2.tuple_constructor_step
#print axioms tuple_cells8_read
end I2
