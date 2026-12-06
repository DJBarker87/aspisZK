import AspisPoolHashRegistryFinding4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix21 AspisRefine.PoolHash3
open aspis_statement.pool_v1.verifier_registry

def RegistryDelay4 (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64) : RegistryValue21 :=
  ⟨0#u8,bump,master,authority,binding,0#u64,delay⟩

/-- Exact domain split for the mutable registry with nonzero byte bindings. -/
theorem registry_delay_result4 (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64)
    (hm : NonzeroBytes18 master) (ha : NonzeroBytes18 authority) (hb : NonzeroBytes18 binding) :
    validate_verifier_registry_v1 (RegistryDelay4 master authority binding bump delay) =
      .ok (if delay = 0#u64 then .Err PoolV1VerifierRegistryFormatError.InvalidActivationDelay else .Ok ()) := by
  have and0 (x : U8) : (0#u8 &&& x) = 0#u8 := by apply UScalar.eq_of_val_eq; simp
  have paused : POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED = .ok 1#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAG_PAUSED
    rfl
  have immutable : POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE = .ok 2#u8 := by
    unfold POOL_V1_VERIFIER_REGISTRY_FLAG_IMMUTABLE
    rfl
  unfold validate_verifier_registry_v1
  simp [RegistryDelay4,required_binding_is_zero,nonzero_compare3 _ hm,nonzero_compare3 _ ha,
    nonzero_compare3 _ hb,VerifierRegistryV1.is_immutable,and0,
    POOL_V1_VERIFIER_REGISTRY_FLAGS_MASK,paused,immutable,lift,bind_ok,bind_tc_eq]
  split <;> simp_all

theorem registry_largest_domain4 (master authority binding : Array U8 32#usize) (bump : U8) (delay : U64)
    (hm : NonzeroBytes18 master) (ha : NonzeroBytes18 authority) (hb : NonzeroBytes18 binding) :
    validate_verifier_registry_v1 (RegistryDelay4 master authority binding bump delay) = .ok (.Ok ()) ↔
      delay ≠ 0#u64 := by
  rw [registry_delay_result4 _ _ _ _ _ hm ha hb]
  split <;> simp_all

#print axioms registry_delay_result4
#print axioms registry_largest_domain4
end AspisRefine.PoolHash4
end
