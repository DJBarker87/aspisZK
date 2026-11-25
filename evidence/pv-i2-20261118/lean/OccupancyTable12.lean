import CarryTable12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096

def OccupancyRow12 (r : PoolV1PairCopyRowLinkV1) : Prop :=
  match r.kind with
  | .InputSelectedSide => r.producer_row.val = 865
  | _ => True

def OccupancyTable12 (l : PoolV1PairCopyLinkV1) : Prop :=
  match l.kind with
  | .InputSelectedSide => l.producer.row.val = 865
  | _ => True

instance (r : PoolV1PairCopyRowLinkV1) : Decidable (OccupancyRow12 r) := by
  unfold OccupancyRow12
  split <;> infer_instance

theorem occupancy_rows12 : ∀ r ∈ legacyRows10, OccupancyRow12 r := by decide

theorem legacy_occupancy_table12 (platform : I1.PlatformWord64) registry
    (h : build_pool_v1_pair_copy_registry_v1 = ok (.Ok registry)) :
    ∀ l ∈ registry.val, OccupancyTable12 l := by
  obtain ⟨out,ho,images,hlen⟩ := legacy_registry_returns10 platform
  have he := core.result.Result.Ok.inj (Result.ok_injective (h.symm.trans ho))
  subst out
  apply forall₂_right12 NativeRowImage10 OccupancyRow12 OccupancyTable12 ?_ images occupancy_rows12
  intro row link ⟨hk,hp,hc⟩ hr
  unfold OccupancyTable12
  rw [hk,hp]
  exact hr

#print axioms occupancy_rows12
#print axioms legacy_occupancy_table12
end I2
