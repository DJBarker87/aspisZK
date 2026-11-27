import I3PackedWord0
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31

theorem packed_modulus_bound_run :
    aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND=ok 15032385529#u64 := by
  unfold aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND
  simp only [lift,bind_ok]
  have hc : UScalar.cast .U64 aspis_core.field.P=2147483647#u64 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    norm_num [aspis_core.field.P,UScalarTy.numBits]
  rw [hc]
  obtain ⟨v,hv,he⟩ := I2.spec_return7 _ _ (U64.mul_spec (x:=7#u64) (y:=2147483647#u64) (by scalar_tac))
  have ev : v=15032385529#u64 := UScalar.eq_of_val_eq (by simpa using he)
  simpa only [ev] using hv

#print axioms packed_modulus_bound_run
end I3
