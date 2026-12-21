import funds5.Effects
import funds5.Forest
import funds4.NativePoolHandlers24
import funds5.Salt
import funds3.Poseidon24Match
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace V2.Funds5
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24
open AspisV2Pool.pair_forest_w24
variable {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}

open V2.Funds.BoundedCollision V2.Funds2.CheckpointProvenance24
open V2.Funds3.Poseidon24Match
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds.UtxoConservation24 V2.Funds.MerkleForest24
open V2.Funds3.WholeDispatch24 V2.Funds4.NativePoolHandlers24
open V2.Funds2.VaultCustody24 V2.Funds2.MarkerUniqueness24
open V2.Funds.DoubleSpend V2.Funds2.TheoremA5V2Pin2
variable {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}

theorem output_lane_bound {req} (h : PairForestTerminalRequest24.decode ix = .ok (.Ok req)) :
    req.output_lane.val < 8 := by
  unfold PairForestTerminalRequest24.decode at h
  dsimp only at h
  takeCall h n hn
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h s hs
  takeCall h b hb
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h s1 hs1
  takeCall h r hr
  tryValue h v hv
  takeCall h s2 hs2
  takeCall h r2 hr2
  tryValue h v1 hv1
  takeCall h s3 hs3
  takeCall h r4 hr4
  tryValue h v2 hv2
  takeCall h lane hlane
  rw [result_lift_eq_ok,bind_ok] at h
  rcases passGuard h with ⟨_, h⟩ | ⟨valid, h⟩
  · cases Result.ok_injective h
  takeCall h s4 hs4
  takeCall h r6 hr6
  tryValue h v3 hv3
  takeCall h seq hseq
  takeCall h end₁ hend₁
  takeCall h s5 hs5
  tryValue h pay hpay
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  have hlane : (core.convert.num.FromUsizeU8.from lane).val = lane.val := by
    unfold core.convert.num.FromUsizeU8.from
    change (BitVec.setWidth System.Platform.numBits lane.bv).toNat = lane.bv.toNat
    rw [BitVec.toNat_setWidth]
    apply Nat.mod_eq_of_lt
    exact lt_trans lane.bv.isLt (by rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide)
  unfold LANE_COUNT_24 at valid
  change ¬ 8 ≤ (core.convert.num.FromUsizeU8.from lane).val at valid
  rw [hlane] at valid
  exact Nat.lt_of_not_ge valid

def nativeRange (a : Slice AI) (start : Usize) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
    { start := start, «end» := Usize.wrapping_add start 3#usize }

theorem native_plan {inputs start expected plan}
    (h : plan_deposit_transfer_24 p a inputs start expected true rent = .ok (.Ok plan)) :
    ∃ m slice raw, Slice.index_usize a 0#usize = .ok m ∧ nativeRange a start = .ok slice ∧
      vault.plan_native_deposit_transfer_from_identity_v1 p m.key inputs.master.identity
        slice inputs.amount rent = .ok (.Ok raw) ∧ plan = .Native raw := by
  unfold plan_deposit_transfer_24 at h
  tryValue h count hc
  tryValue h unique hu
  dsimp only at h
  rw [result_lift_eq_ok,bind_ok] at h
  takeCall h slice hs
  takeCall h m hm
  tryValue h raw hr
  exact ⟨m,slice,raw,hm,hs,hr,(core.result.Result.Ok.inj (Result.ok_injective h)).symm⟩

theorem native_vault_index {three back v}
    (h : vault.exact_three_native_deposit_accounts a = .ok (.Ok three,back))
    (idx : Array.index_usize three 1#usize = .ok v) :
    Slice.index_usize a 1#usize = .ok v := by
  unfold vault.exact_three_native_deposit_accounts at h
  dsimp only at h
  split at h
  · split at h <;> cases Result.ok_injective h
  takeCall h x hx
  takeCall h y hy
  takeCall h z hz
  takeCall h b hb
  split at h
  · rejectValue h
  takeCall h c hc
  split at h
  · rejectValue h
  takeCall h d hd
  split at h
  · rejectValue h
  cases core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective h)).1
  change Result.ok y = Result.ok v at idx
  rw [← Result.ok_injective idx]
  exact hy

theorem native_match {start slice}
    (ma : AccountsMatchState24 cb cl pre a) (range : nativeRange a start = .ok slice) :
    AccountsMatchState24 cb cl pre slice := by
  simp only [nativeRange, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at range
  split at range
  · rw [← Result.ok_injective range]
    intro i hi
    simp only [Slice.from_val,List.slice,List.length_take,List.length_drop] at hi
    simp only [Slice.from_val,List.slice,List.getElem_take,List.getElem_drop]
    apply ma
  · simp at range

#print axioms output_lane_bound
#print axioms native_plan
#print axioms native_vault_index
#print axioms native_match
end V2.Funds5
