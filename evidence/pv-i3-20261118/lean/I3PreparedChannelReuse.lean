import I3SumProductsFullCorrespondence
import I3PreparedQM
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem prepared_channel_body_eq
    (left : Array aspis_core.field.PreparedQm31Multiplier 3#usize) (index : Usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (hp : Array.index_usize left index=ok p)
    (right : Array (Array U32 3#usize) 3#usize) (component : Usize)
    (iter : core.ops.range.Range Usize) (sums : Array (Array U64 3#usize) 3#usize) :
    aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body left index right component iter sums=
      aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body p.components right component iter sums := by
  simp only [aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body,
    aspis_core.field.qm31_accumulate_product_channels_loop0_loop0.body,hp,bind_ok]

theorem prepared_channel_loop_eq
    (left : Array aspis_core.field.PreparedQm31Multiplier 3#usize) (index : Usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (hp : Array.index_usize left index=ok p)
    (right : Array (Array U32 3#usize) 3#usize) (component : Usize)
    (iter : core.ops.range.Range Usize) (sums : Array (Array U64 3#usize) 3#usize) :
    aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0 iter left sums index right component=
      aspis_core.field.qm31_accumulate_product_channels_loop0_loop0 iter sums p.components right component := by
  unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0
    aspis_core.field.qm31_accumulate_product_channels_loop0_loop0
  congr 1
  funext s
  rcases s with ⟨it,b⟩
  exact prepared_channel_body_eq left index p hp right component it b

theorem prepared_component_body_eq
    (left : Array aspis_core.field.PreparedQm31Multiplier 3#usize) (index : Usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (hp : Array.index_usize left index=ok p)
    (right : Array (Array U32 3#usize) 3#usize)
    (iter : core.ops.range.Range Usize) (sums : Array (Array U64 3#usize) 3#usize) :
    aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body left index right iter sums=
      aspis_core.field.qm31_accumulate_product_channels_loop0.body p.components right iter sums := by
  simp only [aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body,
    aspis_core.field.qm31_accumulate_product_channels_loop0.body,prepared_channel_loop_eq left index p hp]

theorem prepared_component_loop_eq
    (left : Array aspis_core.field.PreparedQm31Multiplier 3#usize) (index : Usize)
    (p : aspis_core.field.PreparedQm31Multiplier) (hp : Array.index_usize left index=ok p)
    (right : Array (Array U32 3#usize) 3#usize)
    (iter : core.ops.range.Range Usize) (sums : Array (Array U64 3#usize) 3#usize) :
    aspis_core.field.qm31_sum_products3_prepared_loop0_loop0 iter left sums index right=
      aspis_core.field.qm31_accumulate_product_channels_loop0 iter sums p.components right := by
  unfold aspis_core.field.qm31_sum_products3_prepared_loop0_loop0
    aspis_core.field.qm31_accumulate_product_channels_loop0
  congr 1
  funext s
  rcases s with ⟨it,b⟩
  exact prepared_component_body_eq left index p hp right it b

#print axioms prepared_channel_body_eq
#print axioms prepared_component_loop_eq
end I3
