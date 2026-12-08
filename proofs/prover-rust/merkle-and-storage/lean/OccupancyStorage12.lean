import InputChildren12
import VariantStorage12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

def OccupancyStorage12 (c : I1.Compilation) : Prop :=
  ∃ w p, NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1 ∧
    c.trace.variant = (if p.transfer then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer else pair_trace.PoolV1PairTraceVariantV1.Withdrawal) ∧
    ∃ left, children w p 4#usize = ok (left,w.pair_second)

theorem compile_occupancy_storage12 (platform : I1.PlatformWord64)
    input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (same : core.option.Option.is_some rec = core.option.Option.is_some pub.recipient_commitment) :
    OccupancyStorage12 c := by
  obtain ⟨records,hr,hs,d,hd,selected⟩ := compile_selected12 input out rec chg pub anchor snapshot c h
  have pair := copy_records_pair12 platform input out rec chg snapshot pub.asset records hr
  have kids := input_children12 platform input records.w records.p d pair hd selected
  have flag := copy_records_flag12 input out rec chg snapshot pub.asset records hr
  have variant := compile_variant12 input out rec chg pub anchor snapshot c h
  exact ⟨records.w,records.p,hs,by rw [flag,same]; exact variant,kids⟩

theorem transfer_occupancy_storage12 (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    OccupancyStorage12 c := by
  obtain ⟨_, hc⟩ := I1.transfer_to_compile_copies p w ctx s c h
  exact compile_occupancy_storage12 platform _ _ _ _ _ _ _ _ hc (by rfl)

theorem withdrawal_occupancy_storage12 (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    OccupancyStorage12 c := by
  obtain ⟨_, hc⟩ := I1.withdrawal_to_compile_copies p w ctx s c h
  exact compile_occupancy_storage12 platform _ _ _ _ _ _ _ _ hc (by rfl)



#print axioms compile_occupancy_storage12
#print axioms transfer_occupancy_storage12
#print axioms withdrawal_occupancy_storage12
end I2
