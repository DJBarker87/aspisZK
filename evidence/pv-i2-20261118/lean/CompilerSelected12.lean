import RawIdentity12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem compile_selected12 (mapRow : StdArrayMapIdentityM31) input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    ∃ records, CopyRecords.new input out rec chg snapshot pub.asset = ok records ∧
      NativeStorage records.w records.p c.trace.stable.c1 c.trace.late c.semantic_c1.c1 ∧
      ∃ d, input_leaf_r records.w records.p = ok d ∧
        d = if input.pair.selected_second then input.pair.pair_leaf.second_commitment else input.pair.pair_leaf.first_commitment := by
  have accepted := h
  obtain ⟨stored,hstored,storage⟩ := compile_storage input out rec chg pub anchor snapshot c accepted
  unfold compile_forest_from_copies at h
  obtain ⟨records,hr,h⟩ := I1.bind_returns _ _ _ h
  have same : stored=records := Result.ok_injective (hstored.symm.trans hr)
  subst stored
  obtain ⟨selected,hs,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨leaf,hl,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨bad,hbad,h⟩ := I1.bind_returns _ _ _ h
  cases bad
  · have ne : core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 selected leaf = ok false := by
      simpa only [core.cmp.impls.PartialEqShared.ne,ProverAspis.Array.Insts.CoreCmpPartialEqArray] using hbad
    have equal := m31_array_ne_false12 selected leaf ne
    unfold CopyRecords.input_leaf at hl
    obtain ⟨d,hd,hl⟩ := I1.bind_returns _ _ _ hl
    have mapped := mapRow d leaf hl
    have dle : leaf=d := by apply Aeneas.Std.Array.ext; exact mapped
    have spec : pair_tree_profile.PoolV1PairLeafWitnessV1.selected_commitment input.pair.pair_leaf input.pair.selected_second =
        ok (if input.pair.selected_second then input.pair.pair_leaf.second_commitment else input.pair.pair_leaf.first_commitment) := by
      cases input.pair.selected_second <;> simp [pair_tree_profile.PoolV1PairLeafWitnessV1.selected_commitment]
    have sel := Result.ok_injective (hs.symm.trans spec)
    exact ⟨records,hr,storage,d,hd,(equal.trans dle).symm.trans sel⟩
  · simp at h

#print axioms compile_selected12
end I2
