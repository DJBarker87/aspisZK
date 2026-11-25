import RecordsFirst12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def RecordsPair12 (input : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestInputNoteWitnessV1) (w : RW) : Prop :=
  w.pair_second = input.pair.pair_leaf.second_commitment ∧
  RecordsFirst12 input.pair.selected_second
    (if input.pair.selected_second then input.pair.pair_leaf.first_commitment else input.pair.pair_leaf.second_commitment) w.bits w.sibs

theorem records_pair12 (platform : I1.PlatformWord64) input out rec chg snapshot asset wp
    (h : records input out rec chg snapshot asset = ok wp) : RecordsPair12 input wp.1 := by
  unfold records at h
  obtain ⟨other,ho,h⟩ := I1.bind_returns _ _ _ h
  have oe : other = if input.pair.selected_second then input.pair.pair_leaf.first_commitment else input.pair.pair_leaf.second_commitment := by
    cases hb : input.pair.selected_second <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at ho ⊢ <;> exact (Result.ok_injective ho).symm
  obtain ⟨⟨bits,sibs⟩,hloop,h⟩ := I1.bind_returns _ _ _ h
  have first := records_first_loop12 platform _ _ _ _ other _ _ (bits,sibs) hloop
  obtain ⟨empty,he,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨sk,hsk,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨salt,hsalt,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨pairFirst,hfirst,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨pairSecond,hsecond,h⟩ := I1.bind_returns _ _ _ h
  have second := raw_identity12 _ _ hsecond
  repeat' first
    | (solve | cases Result.ok_injective h; exact ⟨second,by simpa only [oe] using first⟩)
    | (simp only [lift,bind_ok,Aeneas.Std.uncurry] at h)
    | (obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h)
    | split at h

theorem copy_records_pair12 (platform : I1.PlatformWord64) input out rec chg snapshot asset records
    (h : CopyRecords.new input out rec chg snapshot asset = ok records) : RecordsPair12 input records.w := by
  unfold CopyRecords.new at h
  obtain ⟨⟨w,p⟩,hp,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact records_pair12 platform _ _ _ _ _ _ _ hp

#print axioms records_pair12
#print axioms copy_records_pair12
end I2
