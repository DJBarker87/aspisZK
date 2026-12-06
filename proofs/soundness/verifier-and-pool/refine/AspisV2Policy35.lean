import AspisPoolHashPolicyDecode3
import AspisV2Codec35

/-! Round 35. The verifier policy that selects the V2 authentication branch: both immutability flags set
(value 3: registry bit 1, deployment bit 2) and an all-zero registry authority. The emitted policy validator
accepts exactly this shape when the deployment bit is set (flags 2 alone, or flags 3 with a nonzero authority,
is rejected with InvalidAuthorityMode); the encoder and decoder then round-trip it. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix35
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix21
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.format

def PolicyV2_35 (registry binding : Array U8 32#usize) : VerifierPolicyV1 :=
  ⟨3#u8,registry,ZeroKey35,binding⟩

theorem policy_v2_flag35 (registry binding : Array U8 32#usize) :
    (PolicyV2_35 registry binding).flags &&& 2#u8 = 2#u8 := by
  simp [PolicyV2_35]; decide

theorem policy_v2_valid35 (registry binding : Array U8 32#usize)
    (hr : NonzeroBytes18 registry) (hb : NonzeroBytes18 binding) :
    validate_verifier_policy_v1 (PolicyV2_35 registry binding) = .ok (.Ok ()) := by
  have mask : (3#u8 &&& ~~~(3#u8)) = 0#u8 := by decide
  have and1 : (3#u8 &&& 1#u8) = 1#u8 := by decide
  have and2 : (3#u8 &&& 2#u8) = 2#u8 := by decide
  unfold validate_verifier_policy_v1 PolicyV2_35
  simp only [policy_mask3,lift,bind_ok,mask,bne_self_eq_false,Bool.false_eq_true,
    ite_false,nonzero_compare3 _ hr,nonzero_compare3 _ hb,
    policy_registry_flag3,policy_deployment_flag3,and1,and2,ZeroKey35,byte_array_eq3]
  simp

/-- Flags 2 alone (deployment bit without the registry bit) is not a valid policy: the V2 branch cannot be
reached with it. -/
theorem policy_flag2_rejected35 (registry authority binding : Array U8 32#usize)
    (hr : NonzeroBytes18 registry) (hb : NonzeroBytes18 binding) :
    validate_verifier_policy_v1 ⟨2#u8,registry,authority,binding⟩ =
      .ok (.Err PoolV1FormatError.InvalidAuthorityMode) := by
  have mask : (2#u8 &&& ~~~(3#u8)) = 0#u8 := by decide
  have and1 : (2#u8 &&& 1#u8) = 0#u8 := by decide
  have and2 : (2#u8 &&& 2#u8) = 2#u8 := by decide
  unfold validate_verifier_policy_v1
  simp only [policy_mask3,lift,bind_ok,mask,bne_self_eq_false,Bool.false_eq_true,
    ite_false,nonzero_compare3 _ hr,nonzero_compare3 _ hb,
    policy_registry_flag3,policy_deployment_flag3,and1,and2]
  simp

#print axioms policy_v2_flag35
#print axioms policy_v2_valid35
#print axioms policy_flag2_rejected35
end AspisRefine.BorrowFix35
end
