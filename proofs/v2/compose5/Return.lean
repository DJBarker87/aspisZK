import compose5.Buffer
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2 AspisV2.r1_pool_adapter_w24
open AspisV2.aspis_statement.pool_v1.f5w24_types
open V2.Funds10.Sample alloc.vec

open V2.Funds2.RuntimeRows24
def binding : B32 := Array.from ((response.val.drop 8).take 32)
  (by rw [List.length_take,List.length_drop,response.property]; rfl)
def candidate : Array U8 848#usize := Array.from (response.val.drop 40)
  (by rw [List.length_drop,response.property]; rfl)
def payBytes : Array U8 316#usize := Array.from (request.val.drop 113)
  (by rw [List.length_drop,request.property]; rfl)

theorem assemble : MAGIC_RESULT_24.val ++ binding.val ++ candidate.val = response.val := by
  have mg : MAGIC_RESULT_24.val = response.val.take 8 := by unfold MAGIC_RESULT_24; rfl
  rw [mg,binding,candidate,Array.from_val,Array.from_val,List.append_assoc,
    show response.val.drop 40 = (response.val.drop 8).drop 32 by rw [List.drop_drop],
    List.take_append_drop,List.take_append_drop]

theorem tree : TREE_STATE_24_BYTES = .ok 848#usize := by
  unfold TREE_STATE_24_BYTES TREE_DEPTH_24 aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  have h := V2.Funds4.NativePoolHandlers24.tree_state_24_bytes_eq
  unfold AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_STATE_24_BYTES
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
    AspisV2Pool.aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES at h
  exact h

private theorem total : TERMINAL_RESULT_24_BYTES = .ok 888#usize := by
  unfold TERMINAL_RESULT_24_BYTES
  rw [usize_add_eq_ok 8#usize 32#usize 40#usize rfl,bind_ok,tree,bind_ok]
  exact usize_add_eq_ok _ _ _ rfl

private theorem first {α : Type} (x y : List α) {n : Nat} (h : x.length = n) :
    (x ++ y).take n = x := by rw [← h,List.take_left]

theorem encode (r : PairForestTerminalRequest24) (domain : B32)
    (dom : PaymentPublic24.deployment_domain r.payment = .ok domain)
    (hash : binding_24 r.verifier_profile r.verifier_release r.pool domain r.output_lane
      r.checkpoint_sequence 1#u64 payBytes = .ok binding) :
    encode_result_w24 r 1#u64 payBytes candidate.to_slice = .ok (.Ok responseVec) := by
  obtain ⟨v,init,hv⟩ := blank 888#usize
  obtain ⟨_,b0,z0,c0,l0,e0⟩ := write v 0#usize 8#usize MAGIC_RESULT_24.to_slice
    (by rw [Array.val_to_slice,Array.property]; rfl) (by rw [hv]; decide)
  obtain ⟨_,b1,z1,c1,l1,e1⟩ := write (b0 MAGIC_RESULT_24.to_slice) 8#usize 40#usize binding.to_slice
    (by rw [Array.val_to_slice,Array.property]; rfl) (by rw [l0,hv]; decide)
  obtain ⟨_,b2,z2,c2,_,e2⟩ := write (b1 binding.to_slice) 40#usize 888#usize candidate.to_slice
    (by rw [Array.val_to_slice,Array.property]; rfl) (by rw [l1,l0,hv])
  have last : Usize.wrapping_add 40#usize 848#usize = 888#usize := by
    apply UScalar.val_eq_imp
    exact V2.Funds5P.InitState.usize_wrapping_add_val _ _ (by decide)
  have out : b2 candidate.to_slice = responseVec := by
    apply alloc.vec.Vec.ext
    change _ = response.to_slice.val
    rw [e2,List.drop_eq_nil_of_le (by rw [l1,l0,hv]),List.append_nil,e1,e0]
    simp only [Array.val_to_slice,UScalar.ofNatCore_val_eq,List.take_zero,List.nil_append]
    rw [first _ _ (show MAGIC_RESULT_24.val.length = 8 from MAGIC_RESULT_24.property),
      first (MAGIC_RESULT_24.val ++ binding.val) _ (n := 40) (by rw [List.length_append,Array.property,Array.property]; rfl),assemble]
  unfold encode_result_w24
  simp only [dom,hash,total,init,z0,c0,z1,c1,tree,last,z2,c2,bind_ok,lift,Aeneas.Std.uncurry,out]

#print axioms encode
end V2.Compose.Step3.Capture
