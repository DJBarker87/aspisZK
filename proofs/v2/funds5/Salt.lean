import funds5.Master
import funds3.Poseidon24Match
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace V2.Funds5
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24
open AspisV2Pool.pair_forest_w24
variable {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}

open V2.Funds.BoundedCollision V2.Funds2.CheckpointProvenance24
open V2.Funds3.Poseidon24Match
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types

-- Local array lemmas from funds3/Poseidon24Match.
private theorem array_index_usize_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = .ok (a.val[i.val]'(by have := a.property; omega)) := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) =
    ok (a.val[i.val]'hlt)
  rw [List.getElem?_eq_getElem hlt]

private theorem array_from_val {α : Type} {n : Usize} (l : List α) (hl : l.length = n.val) :
    (Array.from l hl).val = l :=
  Array.from_val l hl

private theorem array_update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < n.val) :
    ∃ a' : Array α n,
      Array.update a i x = .ok a' ∧
      a'.val = a.val.set i.val x := by
  have hlt : i.val < a.val.length := by have := a.property; omega
  unfold Array.update
  have hget : a[i]? = some (a.val[i.val]'hlt) := by
    change a.val[i.val]? = some (a.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hget]
  exact ⟨_, rfl, array_from_val _ _⟩

private theorem usize_size_ge_32 : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq with
  | inl h32 => rw [h32]
  | inr h64 => rw [h64]; decide

private theorem usize_wadd_exact {a b : Usize} (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  have hB := usize_size_ge_32
  exact Nat.mod_eq_of_lt (by omega)

private theorem array_update_set_spec {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (k : Nat) (hk : i.val = k) (hi : k < n.val) :
    ∃ a' : Array α n, Array.update a i v = .ok a' ∧
      (∀ (j : Nat) (hj : j < n.val),
        a'.val[j]'(by have h := a'.property; omega) =
          if j = k then v else a.val[j]'(by have h := a.property; omega)) := by
  obtain ⟨a', hOk, hVal⟩ := array_update_ok a i v (by omega)
  refine ⟨a', hOk, fun j hj => ?_⟩
  by_cases hje : j = k
  · subst hje; simp [hVal, hk]
  · simp [hVal, hk, hje, List.getElem_set_ne (Ne.symm hje)]


def saltInput (lane idx : Nat) : State24 := fun i =>
  if i.val = 15 then 2 else if i.val = 14 then 0x41530006 else
  if i.val = 1 then idx else if i.val = 0 then lane else 0

def saltDigest (lane idx : Nat) : Digest24 :=
  digestOfState24 (permute24 (saltInput lane idx))

private theorem cast_inj_below {x y : Nat} (hx : x < P24) (hy : y < P24)
    (h : (x : M24) = (y : M24)) : x = y := by
  have e := congrArg ZMod.val h
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using e

theorem bounded_salt_input_injective {l i l' i' : Nat}
    (hl : l < 8) (hi : i < 2^20) (hl' : l' < 8) (hi' : i' < 2^20)
    (e : saltInput l i = saltInput l' i') : l = l' ∧ i = i' := by
  constructor
  · exact cast_inj_below (by unfold P24; omega) (by unfold P24; omega) (congrFun e ⟨0, by decide⟩)
  · exact cast_inj_below (by unfold P24; omega) (by unfold P24; omega) (congrFun e ⟨1, by decide⟩)

theorem salt_spec (lane : U8) (idx : U64) (hi : idx.val < 2^20) :
    ∃ salt, derive_deposit_salt_24_pool lane idx = .ok salt ∧ DigestCanonical salt ∧
      digest24OfArray salt = saltDigest lane.val idx.val := by
  have rate : aspis_statement.poseidon24.POSEIDON24_RATE = 14#usize := by
    unfold aspis_statement.poseidon24.POSEIDON24_RATE; rfl
  have plus : Usize.wrapping_add 14#usize 1#usize = 15#usize := by
    apply UScalar.eq_of_val_eq; rw [usize_wadd_exact (by decide)]; rfl
  have hl : (core.convert.num.FromU32U8.from lane).val = lane.val := by
    unfold core.convert.num.FromU32U8.from
    change (BitVec.setWidth 32 lane.bv).toNat = lane.bv.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans lane.bv.isLt (by decide))]
  have hx : (UScalar.cast .U32 idx).val = idx.val := by
    change (BitVec.setWidth 32 idx.bv).toNat = idx.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (lt_trans hi (by decide))
  let z := Array.repeat 24#usize aspis_core.field.M31.ZERO
  obtain ⟨s1,h1,v1⟩ := array_update_set_spec z 0#usize (core.convert.num.FromU32U8.from lane) 0 rfl (by decide)
  obtain ⟨s2,h2,v2⟩ := array_update_set_spec s1 1#usize (UScalar.cast .U32 idx) 1 rfl (by decide)
  obtain ⟨s3,h3,v3⟩ := array_update_set_spec s2 14#usize DOMAIN_DEPOSIT_SALT_24 14 rfl (by decide)
  obtain ⟨s4,h4,v4⟩ := array_update_set_spec s3 15#usize 2#u32 15 rfl (by decide)
  obtain ⟨out,hout,can,eq⟩ := permute24_pool_spec s4
  obtain ⟨d,hd,ed,cd⟩ := digest_from_state_24_spec out
  refine ⟨d,?_,cd can,?_⟩
  · unfold derive_deposit_salt_24_pool
    rw [rate, plus, result_lift_eq_ok, bind_ok,h1,bind_ok,result_lift_eq_ok,bind_ok,h2,
      bind_ok,h3,bind_ok,result_lift_eq_ok,bind_ok,h4,bind_ok,hout,bind_ok,hd]
  have ein : state24OfArray s4 = saltInput lane.val idx.val := by
    funext j
    unfold state24OfArray saltInput
    have hz : z.val = List.replicate 24 aspis_core.field.M31.ZERO := by
      unfold z Array.repeat; exact Array.from_val _ _
    have dom : DOMAIN_DEPOSIT_SALT_24.val = 0x41530006 := by unfold DOMAIN_DEPOSIT_SALT_24; rfl
    rw [v4 j.val j.isLt, v3 j.val j.isLt, v2 j.val j.isLt, v1 j.val j.isLt]
    simp only [hz, List.getElem_replicate, apply_ite UScalar.val, hl,hx,dom,
      aspis_core.field.M31.ZERO]
    split_ifs <;> norm_num
  exact ed.trans (congrArg digestOfState24 (eq.trans (congrArg permute24 ein)))

theorem deposit_leaf {inputs}
    (h : load_deposit_inputs_24 p a ix = .ok (.Ok inputs)) :
    ∃ d cm leaf tree,
      decode_pair_forest_deposit_w24_instruction ix = .ok (.Ok d) ∧
      d.lane_id.val < 8 ∧ inputs.lane.tree.next_leaf_index.val < 2^20 ∧
      inputs.amount = d.amount ∧ inputs.amount.val < 2^30 ∧
      cm = poseidon24Ops.noteCommitment (digest24OfArray d.owner_key) (inputs.amount.val : M24)
        (inputs.master.identity.asset_id.val : M24)
        (saltDigest d.lane_id.val inputs.lane.tree.next_leaf_index.val) ∧
      cm ⟨9, by decide⟩ ≠ 0 ∧
      digest24OfArray leaf = poseidon24Ops.nodeCompress cm V2.Funds.UtxoConservation24.zeroDigest24 ∧
      append_one_24_pool inputs.lane.tree leaf = .ok (.Ok tree) ∧
      inputs.next_seq = tree.next_leaf_index ∧ inputs.next_root = tree.root := by
  obtain ⟨d,m,_,_,hd,_,master,_,amt,_,idx,happ⟩ := load_calls h
  have asset := master_asset master
  obtain ⟨hl,hi,_,ha⟩ := request_bounds hd
  rw [← idx] at hi
  rw [← amt] at ha
  obtain ⟨salt,derive,can,eq⟩ := salt_spec d.lane_id inputs.lane.tree.next_leaf_index hi
  have small : inputs.amount.val < P24 := lt_trans ha (by decide)
  obtain ⟨cm,leaf,tree,hnote,_,app,seq,root,⟨last,hindex,hnz⟩,compression⟩ :=
    compute_deposit_append_w24_sound_concrete m.key inputs.lane d.owner_key inputs.amount
      _ salt small asset can d.lane_id derive _ _ _ happ
  obtain ⟨cm',hnote',canon,formula⟩ :=
    note_commitment_24_pool_spec d.owner_key inputs.amount _ salt small asset can
  rw [hnote] at hnote'
  cases Result.ok_injective hnote'
  rw [eq] at formula compression
  refine ⟨d,digest24OfArray cm,leaf,tree,hd,hl,hi,amt,ha,formula,?_,by rw [formula]; exact compression,
    app,seq,root⟩
  rw [array_index_usize_ok cm 9#usize (by decide)] at hindex
  cases Result.ok_injective hindex
  intro zero
  have valZero := cast_inj_below (canon ⟨9,by decide⟩) (by decide : 0 < P24)
    (by rw [Nat.cast_zero]; exact zero)
  have raw : (cm.val[9]'(by have len := cm.property; change cm.val.length = 10 at len; omega)) =
      aspis_core.field.M31.ZERO := by
    apply UScalar.eq_of_val_eq
    unfold aspis_core.field.M31.ZERO; exact valZero
  unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq at hnz
  simp [raw] at hnz

#print axioms salt_spec
#print axioms bounded_salt_input_injective
#print axioms deposit_leaf
end V2.Funds5
