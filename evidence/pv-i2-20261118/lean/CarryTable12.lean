import RegistryLegacyNative10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096

def carryNumbers12 (f t p c : Nat) : Prop :=
  (f,t,p,c) ∈ [(1,2,27,32),(2,3,43,48),(25,26,411,416),(27,28,443,448),
    (28,29,459,464),(30,31,491,496),(31,32,507,512)]

def CarryRow12 (r : PoolV1PairCopyRowLinkV1) : Prop :=
  match r.kind with
  | .SpongeCarry f t => carryNumbers12 f.val t.val r.producer_row.val r.consumer_row.val
  | _ => True

def CarryTable12 (l : PoolV1PairCopyLinkV1) : Prop :=
  match l.kind with
  | .SpongeCarry f t => carryNumbers12 f.val t.val l.producer.row.val l.consumer.row.val
  | _ => True

instance (r : PoolV1PairCopyRowLinkV1) : Decidable (CarryRow12 r) := by
  unfold CarryRow12
  split <;> first | (unfold carryNumbers12; infer_instance) | infer_instance

theorem carry_rows12 : ∀ r ∈ legacyRows10, CarryRow12 r := by decide

theorem forall₂_right12 {α β : Type} (R : α → β → Prop) (P : α → Prop) (Q : β → Prop)
    (transport : ∀ a b, R a b → P a → Q b) {xs ys} (rel : List.Forall₂ R xs ys)
    (all : ∀ a ∈ xs, P a) : ∀ b ∈ ys, Q b := by
  induction rel with
  | nil => simp
  | @cons a b xs ys hab rest ih =>
    intro c hc
    rcases List.mem_cons.mp hc with he | hm
    · subst c
      exact transport a b hab (all a (by simp))
    · exact ih (fun a ha => all a (by simp [ha])) c hm

theorem legacy_carry_table12 (platform : I1.PlatformWord64) registry
    (h : build_pool_v1_pair_copy_registry_v1 = ok (.Ok registry)) :
    ∀ l ∈ registry.val, CarryTable12 l := by
  obtain ⟨out,ho,images,hlen⟩ := legacy_registry_returns10 platform
  have he := core.result.Result.Ok.inj (Result.ok_injective (h.symm.trans ho))
  subst out
  apply forall₂_right12 NativeRowImage10 CarryRow12 CarryTable12 ?_ images carry_rows12
  intro row link ⟨hk,hp,hc⟩ hr
  unfold CarryTable12
  rw [hk,hp,hc]
  exact hr

#print axioms carry_rows12
#print axioms legacy_carry_table12
end I2
