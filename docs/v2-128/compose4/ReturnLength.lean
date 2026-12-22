import f10.Projection

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds4.NativePoolHandlers24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample

theorem result_size : TERMINAL_RESULT_24_BYTES = .ok 888#usize := by
  unfold TERMINAL_RESULT_24_BYTES
  rw [usize_add_eq_ok 8#usize 32#usize 40#usize (by decide),bind_ok,
    tree_state_24_bytes_eq,bind_ok]
  exact usize_add_eq_ok _ _ _ (by decide)

theorem decode_wrong_size {ret : Slice U8} (bad : ret.val.length ≠ 888) :
    PairForestTerminalResult24.decode ret = .ok (.Err ()) := by
  have ne : Slice.len ret ≠ 888#usize := by
    intro h
    apply bad
    exact (Slice.len_val ret).symm.trans (congrArg UScalar.val h)
  unfold PairForestTerminalResult24.decode
  rw [result_size,bind_ok]
  exact ite_eq_left (bne_iff_ne.mpr ne)

theorem verified_length {req m lane ret out}
    (verified : verify_return_data_w24 req m lane ret = .ok (.Ok out)) :
    ret.val.length = 888 := by
  by_contra bad
  unfold verify_return_data_w24 at verified
  rw [decode_wrong_size bad,bind_ok] at verified
  unfold core.result.Result.map_err at verified
  takeCall verified err h
  rw [result_bind_eq_ok_iff] at h
  obtain ⟨e,_,he⟩ := h
  cases Result.ok_injective he
  rw [try_branch_err,bind_ok] at verified
  exact from_residual_err_ne_ok _ e out verified

theorem accepted_length {p q} (accepted : AcceptedW24 p q) : q.ret.val.length = 888 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,verified,_⟩ := accepted
  exact verified_length verified

theorem no_short_payout {p v cb rb cl sys s t q}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : processAtW24 p v cb cl s t (.spend q)) :
    q.ret.val.length ≠ 792 := by
  have ok := ((processAtW24_sound sdk run).2.2 q (List.mem_singleton_self _)).1
  rw [accepted_length ok]
  decide

theorem signed_length (k : Keys) :
    (withdrawal k).ret.val.length = 888 ∧
    (withdrawal k).ret.val.take 8 = MAGIC_RESULT_24.val ∧
    ((withdrawal k).ret.val.drop 40).length = 848 := by
  unfold MAGIC_RESULT_24
  simp only [withdrawal,Array.to_slice,Slice.from_val]
  have len : response.val.length = 888 := response.property
  exact ⟨len,rfl,by rw [List.length_drop,len]⟩

#print axioms result_size
#print axioms decode_wrong_size
#print axioms verified_length
#print axioms accepted_length
#print axioms no_short_payout
#print axioms signed_length
end V2.Compose.Step3
