import CarryFamily12
import VariantStorage12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace

theorem carryClosure12 (std : StdRangeInclusiveContains) : CarryClosure := by
  intro platform
  constructor
  · intro pub witness ctx snapshot c h
    obtain ⟨w,p,hs,hv⟩ := transfer_variant_storage12 pub witness ctx snapshot c h
    exact carry_family12 std platform c ((I1.i1_target platform).1 pub witness ctx snapshot c h) w p hs hv
  · intro pub witness ctx snapshot c h
    obtain ⟨w,p,hs,hv⟩ := withdrawal_variant_storage12 pub witness ctx snapshot c h
    exact carry_family12 std platform c ((I1.i1_target platform).2 pub witness ctx snapshot c h) w p hs hv

#print axioms carryClosure12
end I2
