import I3PatternValueLoop
import I3PatternOffsets
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

instance instInhabitedCopyPattern : Inhabited aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern :=
  ⟨{ kinds := Array.repeat 16#usize 0#u8, columns := Array.repeat 16#usize 0#u8,
      offsets := Array.repeat 16#usize 0#u32 }⟩

abbrev copyPatterns := aspis_statement.pool_v1.pair_forest_copy_terminal.constants.COPY_PATTERNS

theorem pattern_table_step (platform : I1.PlatformWord64)
    (openings powers : Array aspis_core.field.QM31 16#usize)
    (before after : Array aspis_core.field.QM31 14#usize) (limb last index next : Usize)
    (hi : index.val<14) (co : ∀ q ∈ openings.val, CanonQM31 q) (cp : ∀ q ∈ powers.val, CanonQM31 q)
    (cb : ∀ q ∈ before.val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact) (ep : ∀ j, (p j).eval x=absQM31 openings[j]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body openings powers limb before index=
      ok (.cont (last,after,next))) :
    next.val=index.val+1 ∧ (∀ q ∈ after.val, CanonQM31 q) ∧ ∀ j : Fin 14,
      absQM31 after[j.val]! =if j.val=index.val then (patternPrefixPolynomial p powers copyPatterns[index.val]! 16).eval x
        else absQM31 before[j.val]! := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.pattern_values_literal_loop1.body at success
  have cond : index<aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1 := by
    change index.val<_
    simpa only [aspis_statement.pool_v1.pair_forest_copy_terminal.POOL_V1_PAIR_FOREST_COPY_TERMINAL_PATTERNS_V1,
      show (14#usize).val=14 from rfl] using hi
  simp only [cond,↓reduceIte,lift,bind_ok] at success
  obtain ⟨pattern,hpattern,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨⟨limb1,value⟩,hvalue,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨updated,hupdated,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  have cpattern := I1.array_index_preserves
    (fun pattern : aspis_statement.pool_v1.pair_forest_copy_terminal.CompiledPoolV1PairForestPattern =>
      ∀ q ∈ pattern.offsets.val, CanonM31 q) copyPatterns copy_pattern_offsets_canonical index pattern hpattern
  obtain ⟨hlast,cv,ev⟩ := pattern_value_loop platform openings powers pattern value _ co cp cpattern p x ep hvalue
  refine ⟨?_,array_update_predicate CanonQM31 before after index value cb cv hupdated,?_⟩
  · simpa using I2.wrap_add_small platform index 1#usize (by simp; omega)
  · intro j
    rw [array_update_decode_i3 before after index value hi hupdated j.val,ev,I2.index_read copyPatterns index pattern hpattern]

#print axioms pattern_table_step
end I3
