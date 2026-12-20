import F2AverageSourceOrigin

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

open AspisR1.PublicByteCodec (Bytes)
open F2WitnessIdeal (run_bind run_map)

theorem full_delivery (a : Sealing) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (f : FieldInputs) (p : I3.Payment32) (hi : 524288 ≤ idx) :
    (buildTypedDelivery poseidonPermutation a.H a.okR a.okC a.finishR a.finishC
      pool domain idx pk nf f p).2 = none := by
  simp only [buildTypedDelivery,run_bind,run_map,sealFields,
    full_prefix a pool domain idx _ _ _ hi]
  rfl

theorem full_execute (a : Sealing) (c : CompiledPayment) (hi : high c)
    (call : Invocation c.payment c.compiled) (k nf : Key) :
    (execute a k nf call).2 = none := by
  have finish (s : PoolV1PairLiveSnapshotV1) (pool domain : Bytes) (f : FieldInputs)
      (p : I3.Payment32) (hs : 524288 ≤ s.next_pair_index.val) :
      (finishForestSnapshot poseidonPermutation s
        (buildTypedDelivery poseidonPermutation a.H a.okR a.okC a.finishR a.finishC
          pool domain s.next_pair_index.val (R0P.ownerKey k) nf f p)).2 = none := by
    generalize hz : buildTypedDelivery _ _ _ _ _ _ _ _ _ _ _ _ _ = z
    have hn := full_delivery a pool domain _ (R0P.ownerKey k) nf f p hs
    rw [hz] at hn
    rcases z with ⟨tr,_|y⟩
    · simp only [finishForestSnapshot]
    · contradiction
  rcases c with ⟨eff,p,co⟩
  dsimp only at call
  cases call with
  | transfer t w ctx s co h =>
    have hs := (compileReturnAt_snapshot (.PrivateTransfer t) s co ⟨w,ctx,h⟩).2
    apply finish
    rw [← hs]
    exact hi
  | withdraw t w ctx s co h =>
    have hs := (compileReturnAt_snapshot (.Withdrawal t) s co ⟨w,ctx,h⟩).2
    apply finish
    rw [← hs]
    exact hi

#print axioms full_delivery
#print axioms full_execute
end AspisE2E.F2Average.Source
