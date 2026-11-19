import AspisPoolHashPageDecode3

/-! Symbolic identity encoder. Fields stay as byte arrays throughout. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.Pool
open aspis_statement.pool_v1.format

 def identityBytes3 (id : PoolIdentityV1) : Array U8 144#usize :=
  Array.make 144#usize
    ([65#u8,83#u8,80#u8,73#u8,1#u8,0#u8,0#u8,0#u8] ++
      id.pool.val ++ id.asset_mint.val ++ id.token_program.val ++
      (core.num.U32.to_le_bytes id.asset_id).val ++ List.replicate 4 (0#u8) ++
      id.deployment_domain.val) (by simp)

@[step] theorem field_bytes3 (x : U32) :
    aspis_core.field.M31.to_le_bytes x ⦃ fun bytes => bytes = core.num.U32.to_le_bytes x ⦄ := by
  simp [aspis_core.field.M31.to_le_bytes,lift,bind_tc_eq]

 theorem replicate_set_head3 {α : Type} (n : Nat) (x y : α) :
    (List.replicate (n+1) x).set 0 y = y :: List.replicate n x := by
  rw [List.replicate_succ]
  rfl

 theorem identity_encode3 (id : PoolIdentityV1) :
    encode_pool_identity_v1 id = .ok (identityBytes3 id) := by
  have hs : encode_pool_identity_v1 id ⦃ fun out => out = identityBytes3 id ⦄ := by
    unfold encode_pool_identity_v1
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [identityBytes3,Array.set_val_eq]
    all_goals simp [-List.reduceReplicate,Array.make,Array.repeat,Array.to_slice,List.setSlice!,
      List.take_append,List.drop_append,List.take_take,List.append_assoc,Array.length_eq,
      POOL_V1_IDENTITY_MAGIC,POOL_V1_IDENTITY_VERSION]
    all_goals simp [-List.reduceReplicate,replicate_set_head3,List.append_assoc]
    all_goals simp only [List.take_of_length_le (by simp : id.pool.val.length ≤ 32),
      List.take_of_length_le (by simp : id.asset_mint.val.length ≤ 32),
      List.take_of_length_le (by simp : id.token_program.val.length ≤ 32),
      List.take_of_length_le (by simp : (core.num.U32.to_le_bytes id.asset_id).val.length ≤ 4),
      List.take_of_length_le (by simp : id.deployment_domain.val.length ≤ 32)]
    all_goals rfl
  obtain ⟨out,he,rfl⟩ := spec_result hs
  exact he

#print axioms field_bytes3
#print axioms replicate_set_head3
#print axioms identity_encode3
end AspisRefine.PoolHash3
end
