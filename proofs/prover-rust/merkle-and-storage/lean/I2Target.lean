import I1Final
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_trace

/-- Successful reads of the actual emitted tuple functions, not arbitrary wiring. -/
def LinkEqual (t : PoolV1PairForestTraceV1) (l : PoolV1PairCopyLinkV1) : Prop :=
  ∃ v, tuple_value t l.producer = ok v ∧ tuple_value t l.consumer = ok v

/-- Registry existence, exact size, and every enabled link's sixteen limbs. -/
def RegistryPaired (c : I1.Compilation) : Prop :=
  ∃ registry,
    build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry) ∧
    registry.val.length = 136 ∧
    ∀ l ∈ registry.val, ∀ weight,
      copy_weight l.weight c.public_statement.live_snapshot.next_pair_index c.trace.variant = ok weight →
      weight ≠ aspis_core.field.M31.ZERO → LinkEqual c.trace l

/-- Same successful-return domain as I1, including zero change in both entries. -/
def I2Target : Prop :=
  ∀ (_platform : I1.PlatformWord64),
  (∀ p w ctx s c,
    compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c) →
    RegistryPaired c) ∧
  (∀ p w ctx s c,
    compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c) →
    RegistryPaired c)

#print axioms I2Target
end I2
