import F2AverageSourcePool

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
open IdealKeyRecovery

private def changePrefix (a : Sealing) (pool domain : Bytes) (idx : Nat)
    (ch : SealOpeningBytes × Key) : PermQ M31Exact (Option ChangeCipher) :=
  match prepareSealContext pool domain (2 * idx) ch.2 with
  | none => .ret none
  | some c => sealCommitment a.okC a.finishC ch.1 c

theorem full_prefix (a : Sealing) (pool domain : Bytes) (idx : Nat)
    (ch : SealOpeningBytes × Key) (op : Option SealOpeningBytes) (cm : Option Key)
    (hi : 524288 ≤ idx) :
    runSealCommitments a.okR a.okC a.finishR a.finishC pool domain idx ch op cm =
      .ret none := by
  have hf (k : Key) : prepareSealContext pool domain (2 * idx) k = none := by
    rw [prepareSealContext, ite_eq_left (Or.inr (Or.inr (Or.inl (by omega))))]
  unfold runSealCommitments
  split
  · rfl
  · cases op <;> cases cm
    · change (changePrefix a pool domain idx ch).map (Option.map fun c => (none, c)) = _
      rw [changePrefix,hf]
      rfl
    · rfl
    · rfl
    · simp only [hf]

theorem full_receipt (a : Sealing) (x : R0P.Public M31Exact) (w : Wspend)
    (hi : 524288 ≤ x.nextPairIndex) :
    forestDeliveryReceipt a.H a.okR a.okC a.finishR a.finishC x w = none := by
  unfold forestDeliveryReceipt sealFields
  rw [full_prefix a _ _ _ _ _ _ hi]
  rfl

theorem full_reject (a : Sealing) (c : CompiledPayment) (hi : high c)
    (call : Invocation c.payment c.compiled) : ¬ receipt a call := by
  rcases c with ⟨eff,p,co⟩
  dsimp only at call
  cases call with
  | transfer t w ctx s co h =>
    change forestDeliveryReceipt _ _ _ _ _ (pubOfTransfer t co) _ ≠ some _
    rw [full_receipt a _ _ (by exact hi)]
    exact nofun
  | withdraw t w ctx s co h =>
    change forestDeliveryReceipt _ _ _ _ _ (pubOfWithdrawal t co) _ ≠ some _
    rw [full_receipt a _ _ (by exact hi)]
    exact nofun

#print axioms full_prefix
#print axioms full_receipt
#print axioms full_reject
end AspisE2E.F2Average.Source
