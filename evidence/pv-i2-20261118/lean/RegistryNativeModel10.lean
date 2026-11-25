import RegistryTupleReturn10
import RegistryModel10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_trace
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

def LegacyRowConsistent10 (r : PoolV1PairCopyRowLinkV1) : Prop :=
  match r.kind with
  | .OwnerOutput => r.producer_row = 11#u16 ∧ r.consumer_row = 28#u16
  | .NullifierKey => r.producer_row = 12#u16 ∧ r.consumer_row = 412#u16
  | .InputSaltHead => r.producer_row = 44#u16 ∧ r.consumer_row = 428#u16
  | .InputSaltTail => r.producer_row = 60#u16 ∧ r.consumer_row = 428#u16
  | .ConservationInput => r.producer_row = 960#u16 ∧ r.consumer_row = 966#u16
  | .ConservationRecipient => r.producer_row = 962#u16 ∧ r.consumer_row = 966#u16
  | .ConservationChange => r.producer_row = 964#u16 ∧ r.consumer_row = 967#u16
  | .ConservationPartial => r.producer_row = 966#u16 ∧ r.consumer_row = 967#u16
  | .InputSecondCommitment => r.producer_row = 64#u16 ∧ r.consumer_row = 969#u16
  | .InputSelectedSide => r.consumer_row = 969#u16
  | .OutputSecondCommitment => r.producer_row = 523#u16 ∧ r.consumer_row = 970#u16
  | .OutputPairFirst => r.producer_row = 475#u16 ∧ r.consumer_row = 540#u16
  | .OutputPairFirstWithdrawal => r.producer_row = 523#u16 ∧ r.consumer_row = 540#u16
  | .OutputPairSecond => r.producer_row = 970#u16 ∧ r.consumer_row = 528#u16
  | _ => True

def NativeRowImage10 (r : PoolV1PairCopyRowLinkV1) (link : PoolV1PairCopyLinkV1) : Prop :=
  link.kind = r.kind ∧ link.producer.row = r.producer_row ∧ link.consumer.row = r.consumer_row

instance legacyRowConsistent10_decidable (r : PoolV1PairCopyRowLinkV1) : Decidable (LegacyRowConsistent10 r) := by
  unfold LegacyRowConsistent10
  split <;> infer_instance

theorem legacy_rows_consistent10 : ∀ r ∈ legacyRows10, LegacyRowConsistent10 r := by
  decide

theorem legacy_tuple_cells_spec10 (row start count : Usize) (hc : count.val ≤ 16) tweak :
    tuple_cells row start count tweak ⦃ t => t.row = UScalar.cast .U16 row ⦄ := by
  obtain ⟨t,ht,hr⟩ := legacy_tuple_cells_total10 row start count hc tweak
  rw [ht]
  simpa using hr

theorem legacy_aux_tuple_spec10 (row start count : Usize) (hc : count.val ≤ 16) :
    aux_tuple row start count ⦃ t => t.row = UScalar.cast .U16 row ⦄ := by
  unfold aux_tuple
  exact legacy_tuple_cells_spec10 row start count hc false

theorem u16_usize_roundtrip10 (x : U16) : UScalar.cast .U16 (UScalar.cast .Usize x) = x := by
  apply UScalar.eq_of_val_eq
  rcases System.Platform.numBits_eq with h | h <;>
    simp [UScalar.cast_val_eq,UScalar.size,UScalarTy.numBits,h] <;> scalar_tac

#print axioms legacy_rows_consistent10
#print axioms legacy_tuple_cells_spec10
#print axioms legacy_aux_tuple_spec10
#print axioms u16_usize_roundtrip10
end I2
