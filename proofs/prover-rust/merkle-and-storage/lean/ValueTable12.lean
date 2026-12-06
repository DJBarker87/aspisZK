import CarryTable12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096

def valueNumbers12 (f p c : Nat) : Prop :=
  (f,p,c) ∈ [(0,44,960),(1,460,962),(2,508,964)]

def ValueRow12 (r : PoolV1PairCopyRowLinkV1) : Prop :=
  match r.kind with
  | .ValueSource f => valueNumbers12 f.val r.producer_row.val r.consumer_row.val
  | _ => True

def ValueTable12 (l : PoolV1PairCopyLinkV1) : Prop :=
  match l.kind with
  | .ValueSource f => valueNumbers12 f.val l.producer.row.val l.consumer.row.val
  | _ => True

instance (r : PoolV1PairCopyRowLinkV1) : Decidable (ValueRow12 r) := by
  unfold ValueRow12
  split <;> first | (unfold valueNumbers12; infer_instance) | infer_instance

theorem value_rows12 : ∀ r ∈ legacyRows10, ValueRow12 r := by decide

theorem legacy_value_table12 (platform : I1.PlatformWord64) registry
    (h : build_pool_v1_pair_copy_registry_v1 = ok (.Ok registry)) :
    ∀ l ∈ registry.val, ValueTable12 l := by
  obtain ⟨out,ho,images,hlen⟩ := legacy_registry_returns10 platform
  have he := core.result.Result.Ok.inj (Result.ok_injective (h.symm.trans ho))
  subst out
  apply forall₂_right12 NativeRowImage10 ValueRow12 ValueTable12 ?_ images value_rows12
  intro row link ⟨hk,hp,hc⟩ hr
  unfold ValueTable12
  rw [hk,hp,hc]
  exact hr

#print axioms value_rows12
#print axioms legacy_value_table12
end I2
