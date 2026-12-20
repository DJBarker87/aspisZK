import F2AverageSourceIndex

set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Average.Source
open Aeneas Aeneas.Std ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.PublicWitnessW14
open AspisR1 SpendRelation
open F2Night F2Morning Live Provider
open ManySpend.Multi (CompiledPayment)
open AspisV8R15.ExactTowerBase (M31Exact)
open F2CountExt
open WitnessHardnessN1 (Key)
open R0P (poseidonPermutation nullifierHash)
attribute [local irreducible] R0P.poseidonPermutation buildTypedDelivery finishForestSnapshot

attribute [local irreducible] compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
  compile_pool_v1_pair_forest_withdrawal_merged_c1_v1

def updated (q : Input) (d : DeliveryDigest) : Request :=
  match q.request with
  | .transfer t w => .transfer {t with delivery_digest := d} w
  | .withdraw t w => .withdraw {t with delivery_digest := d} w

def sameCall (q : Input) {p : I3.Payment32} {co : I1.Compilation} :
    Invocation p co → Prop
  | .transfer t w ctx s _ _ =>
    updated q t.delivery_digest = .transfer t w ∧ ctx = q.context ∧ s = q.snapshot
  | .withdraw t w ctx s _ _ =>
    updated q t.delivery_digest = .withdraw t w ∧ ctx = q.context ∧ s = q.snapshot

variable (avail : Nat → Fin 16 → Bool)

theorem rebound_call (q : Input) (x : Pending) (h : compile avail q = some x)
    (d : DeliveryDigest) :
    ∃ call : Invocation (bindPayment x.item.payment d) x.item.compiled, sameCall q call := by
  unfold compile at h
  split at h <;> split at h
  · rename_i t w ht _ c he
    cases Option.some.inj h
    have hx := (compile_transfer_delivery t w q.context q.snapshot d).trans (returning he)
    refine ⟨.transfer _ w q.context q.snapshot c hx,?_,rfl,rfl⟩
    simp only [updated,ht]
  · contradiction
  · rename_i t w ht _ c he
    cases Option.some.inj h
    have hx := (compile_withdrawal_delivery t w q.context q.snapshot d).trans (returning he)
    refine ⟨.withdraw _ w q.context q.snapshot c hx,?_,rfl,rfl⟩
    simp only [updated,ht]
  · contradiction

theorem issued_call (H : List U8 → DeliveryDigest) (q : Input) (x : Pending)
    (h : compile avail q = some x) (r : Native.Receipt) (c : CompiledPayment)
    (he : emit H x r = some c) :
    WalletBuilt c.payment ∧ ∃ call : Invocation c.payment c.compiled, sameCall q call := by
  unfold emit at he
  split at he
  · rename_i out ho
    have hw := (published _ _ _ he).2.2.2.1
    refine ⟨hw,?_⟩
    dsimp only [finish] at he
    split at he
    · cases Option.some.inj he
      exact rebound_call avail q x h out.2.2
    · contradiction
  · contradiction

#print axioms rebound_call
#print axioms issued_call
end AspisE2E.F2Average.Source
