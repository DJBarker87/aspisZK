import CarryTable12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096

def AppendRow12 (r : PoolV1PairCopyRowLinkV1) : Prop :=
  match r.kind with
  | .AppendCurrentLeft n => n.val<20 ∧ r.producer_row.val=16*(33+n.val)+11 ∧ r.consumer_row.val=16*(34+n.val)+12
  | .AppendCurrentRight n => n.val<20 ∧ r.producer_row.val=16*(33+n.val)+11 ∧ r.consumer_row.val=16*(34+n.val)
  | _ => True

def AppendTable12 (l : PoolV1PairCopyLinkV1) : Prop :=
  match l.kind with
  | .AppendCurrentLeft n => n.val<20 ∧ l.producer.row.val=16*(33+n.val)+11 ∧ l.consumer.row.val=16*(34+n.val)+12
  | .AppendCurrentRight n => n.val<20 ∧ l.producer.row.val=16*(33+n.val)+11 ∧ l.consumer.row.val=16*(34+n.val)
  | _ => True

instance (r : PoolV1PairCopyRowLinkV1) : Decidable (AppendRow12 r) := by
  unfold AppendRow12
  split <;> infer_instance

theorem append_rows12 : ∀ r ∈ legacyRows10, AppendRow12 r := by decide

theorem legacy_append_table12 (platform : I1.PlatformWord64) registry
    (h : build_pool_v1_pair_copy_registry_v1 = ok (.Ok registry)) :
    ∀ l ∈ registry.val, AppendTable12 l := by
  obtain ⟨out,ho,images,hlen⟩ := legacy_registry_returns10 platform
  have he := core.result.Result.Ok.inj (Result.ok_injective (h.symm.trans ho))
  subst out
  apply forall₂_right12 NativeRowImage10 AppendRow12 AppendTable12 ?_ images append_rows12
  intro row link ⟨hk,hp,hc⟩ hr
  unfold AppendTable12
  rw [hk,hp,hc]
  exact hr

#print axioms append_rows12
#print axioms legacy_append_table12
end I2
