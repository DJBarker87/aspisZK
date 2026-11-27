import CompilerRowValueAux22
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem records_values22 input out rec chg snapshot asset w p
    (h : records input out rec chg snapshot asset = ok (w,p)) :
    w.input_value = input.pair.value ∧ w.output_value = out ∧ w.change_value = chg.value := by
  unfold records at h
  repeat (try dsimp only at h
          obtain ⟨_,_,h⟩ := I1.bind_returns _ _ _ h)
  try dsimp only at h
  have e := Prod.mk.inj (Result.ok_injective h)
  rw [← e.1]
  exact ⟨rfl,rfl,rfl⟩

theorem copy_records_values22 input out rec chg snapshot asset stored
    (h : CopyRecords.new input out rec chg snapshot asset = ok stored) :
    stored.w.input_value = input.pair.value ∧ stored.w.output_value = out ∧ stored.w.change_value = chg.value := by
  unfold CopyRecords.new at h
  obtain ⟨⟨w,p⟩,hr,h⟩ := I1.bind_returns _ _ _ h
  have := Result.ok_injective h
  subst this
  exact records_values22 input out rec chg snapshot asset w p hr

#print axioms records_values22
#print axioms copy_records_values22
end I2
