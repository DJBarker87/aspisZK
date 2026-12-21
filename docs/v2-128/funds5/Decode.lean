import funds5.Outer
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

macro "tryValue " h:ident x:ident hx:ident : tactic =>
  `(tactic| (
    takeCall $h r $hx
    rcases r with $x | e
    case Err =>
      rw [try_branch_err, bind_ok] at $h:ident
      exact False.elim (from_residual_err_ne_ok _ e _ $h)
    rw [try_branch_ok, bind_ok] at $h:ident))

macro "rejectValue " h:ident : tactic =>
  `(tactic| (takeCall $h pe hp
             cases Result.ok_injective $h))

theorem mapped_ok {α ε δ F : Type} {x : core.result.Result α ε} {y : α}
    {f : core.ops.function.FnOnce F ε δ} {c : F}
    (h : core.result.Result.map_err f x c = .ok (.Ok y)) : x = .Ok y := by
  cases x with
  | Ok => unfold core.result.Result.map_err at h; cases core.result.Result.Ok.inj (Result.ok_injective h); rfl
  | Err =>
    unfold core.result.Result.map_err at h
    rw [result_bind_eq_ok_iff] at h
    obtain ⟨_, _, he⟩ := h
    cases Result.ok_injective he

private theorem pair_capacity_24_spec :
    aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24 = .ok 1048576#u64 := by
  unfold aspis_statement.pool_v1.f5w24_types.PAIR_CAPACITY_24
    aspis_statement.pool_v1.f5w24_types.TREE_DEPTH_24
  have hLt : (20#usize).val < (UScalarTy.U64).numBits := by
    rw [UScalarTy.U64_numBits_eq]; decide
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, hLt, ↓reduceIte]
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  change ((1#u64).bv <<< (20#usize).val).toNat = 1048576
  decide

private theorem branches {α : Type} {b : Prop} [Decidable b] {x y z : α}
    (h : (if b then x else y) = z) : (b ∧ x = z) ∨ (¬ b ∧ y = z) := by
  split at h
  · exact .inl ⟨by assumption,h⟩
  · exact .inr ⟨by assumption,h⟩

theorem request_bounds {d}
    (h : decode_pair_forest_deposit_w24_instruction ix = .ok (.Ok d)) :
    d.lane_id.val < 8 ∧ d.expected_leaf_index.val < 2^20 ∧
      0 < d.amount.val ∧ d.amount.val < 2^30 := by
  unfold decode_pair_forest_deposit_w24_instruction at h
  simp (config := {maxSteps := 200000}) only at h
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h s hs
  takeCall h s1 hs1
  takeCall h b hb
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h i1 hi1
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h i2 hi2
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h i3 hi3
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h i4 hi4
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h i5 hi5
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h lo hlo
  takeCall h high hhi
  takeCall h len hle
  takeCall h len' hle'
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · rejectValue h
  takeCall h n hn
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h maxBytes hm
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h s2 hs2
  takeCall h array har
  takeCall h bytes hby
  takeCall h r hr
  tryValue h owner how
  takeCall h s3 hs3
  takeCall h a1 ha1
  takeCall h v hv
  takeCall h amount hamt
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · rejectValue h
  have nz := guard
  have hlimit : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT; rfl
  rw [hlimit, bind_ok] at h
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · rejectValue h
  have small := guard
  takeCall h lane hl
  rw [result_lift_eq_ok, bind_ok] at h
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  have valid := guard
  takeCall h s4 hs4
  takeCall h a2 ha2
  takeCall h x hx
  takeCall h idx hidx
  rw [pair_capacity_24_spec, bind_ok] at h
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  have cap := guard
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
  exact ⟨Nat.lt_of_not_ge valid, Nat.lt_of_not_ge cap,
    Nat.pos_of_ne_zero (fun e => nz (UScalar.eq_of_val_eq e)), Nat.lt_of_not_ge small⟩

theorem load_calls {inputs}
    (h : load_deposit_inputs_24 p a ix = .ok (.Ok inputs)) :
    ∃ d m masterBytes laneBytes,
      decode_pair_forest_deposit_w24_instruction ix = .ok (.Ok d) ∧
      Slice.index_usize a 0#usize = .ok m ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
        masterBytes = .ok (.Ok inputs.master) ∧
      PairForestLaneState24.decode laneBytes = .ok (.Ok inputs.lane) ∧
      inputs.amount = d.amount ∧ inputs.lane.lane_id = d.lane_id ∧
      inputs.lane.tree.next_leaf_index = d.expected_leaf_index ∧
      compute_deposit_append_w24 m.key inputs.lane d.lane_id d.owner_key inputs.amount
        inputs.master.identity.asset_id = .ok (.Ok (inputs.next_seq,inputs.next_root,inputs.next_lane_image)) := by
  unfold load_deposit_inputs_24 at h
  tryValue h d hd
  simp (config := {maxSteps := 200000}) only at h
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h m hm
  takeCall h l hl
  tryValue h prog hp
  simp (config := {maxSteps := 200000}) only at h
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h data hdata
  obtain ⟨r,back⟩ := data
  rcases r with ref | err
  case Err => cases Result.ok_injective h
  takeCall h s hs
  takeCall h decoded hdec
  tryValue h master hmaster
  takeCall h s1 hs1
  takeCall h s2 hs2
  takeCall h s3 hs3
  takeCall h b hb
  rcases branches h with ⟨_, h⟩ | ⟨_, h⟩
  case inr => rejectValue h
  takeCall h key hk
  takeCall h ne hne
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · rejectValue h
  tryValue h own ho
  simp (config := {maxSteps := 200000}) only at h
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · cases Result.ok_injective h
  takeCall h data' hdata'
  obtain ⟨r',back'⟩ := data'
  rcases r' with ref' | err
  case Err => cases Result.ok_injective h
  takeCall h s4 hs4
  takeCall h decoded' hdec'
  tryValue h lane hlane
  takeCall h i1 hi1
  takeCall h i2 hi2
  takeCall h i3 hi3
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · rejectValue h
  takeCall h s5 hs5
  takeCall h s6 hs6
  takeCall h s7 hs7
  takeCall h s8 hs8
  takeCall h b2 hb2
  rcases branches h with ⟨_, h⟩ | ⟨_, h⟩
  case inr => rejectValue h
  takeCall h b3 hb3
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · rejectValue h
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · rejectValue h
  have laneEq := guard
  takeCall h cap hc
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · rejectValue h
  rcases branches h with ⟨_, h⟩ | ⟨guard, h⟩
  · rejectValue h
  have idxEq := guard
  tryValue h out happ
  obtain ⟨n,root,image⟩ := out
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  exact ⟨d,m,s,s4,hd,hm,hdec.trans (congrArg Result.ok (mapped_ok hmaster)),
    hdec'.trans (congrArg Result.ok (mapped_ok hlane)),rfl,by apply UScalar.eq_of_val_eq; simpa using laneEq,
    by symm; apply UScalar.eq_of_val_eq; simpa using idxEq,happ⟩

#print axioms request_bounds
#print axioms load_calls
end V2.Funds5
