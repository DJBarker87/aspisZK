import StorageAttachment
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem records_flag12 input out rec chg snapshot asset wp
    (h : records input out rec chg snapshot asset = ok wp) :
    wp.2.transfer = core.option.Option.is_some rec := by
  unfold records at h
  repeat' first
    | (solve | cases Result.ok_injective h; rfl)
    | (simp only [lift,bind_ok,Aeneas.Std.uncurry] at h)
    | (obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h)
    | split at h

theorem copy_records_flag12 input out rec chg snapshot asset records
    (h : CopyRecords.new input out rec chg snapshot asset = ok records) :
    records.p.transfer = core.option.Option.is_some rec := by
  unfold CopyRecords.new at h
  obtain ⟨⟨w,p⟩,hp,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact records_flag12 _ _ _ _ _ _ _ hp

#print axioms records_flag12
#print axioms copy_records_flag12
end I2
