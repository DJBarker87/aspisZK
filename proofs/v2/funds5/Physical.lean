import funds5.Master
import funds5.Handlers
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

open aspis_statement.pool_v1.pair_forest_accounts

theorem indexed_match {cb cl s i ai} (matchAll : AccountsMatchState24 cb cl s a)
    (read : Slice.index_usize a i = .ok ai) : AccountMatchesState24 cb cl s ai := by
  unfold Slice.index_usize at read
  by_cases lt : i.val < a.val.length
  · have e : a[i]? = some (a.val[i.val]'lt) := List.getElem?_eq_getElem lt
    rw [e] at read
    cases Result.ok_injective read
    exact matchAll _ lt
  · have e : a[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt lt)
    rw [e] at read
    simp at read

def bytesAt (s : PhysicalAccountState24) (k : PK) : Slice U8 :=
  Slice.from (s k).copied_data.val (s k).copied_data.property

theorem borrowed_bytes {cb cl rb s i ai ref back bytes}
    (matchAll : AccountsMatchState24 cb cl s a) (row : PoolBorrowCarried24 cb rb)
    (read : Slice.index_usize a i = .ok ai)
    (borrow : AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data ai = .ok (.Ok ref, back))
    (deref : core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok bytes) :
    bytes = bytesAt s ai.key := by
  rw [row.2.1 _ _ deref, row.1 _ _ _ borrow]
  apply Slice.ext
  rw [bytesAt, Slice.from_val]
  exact (indexed_match matchAll read).2.2

theorem terminal_decoders {req master lane s cb cl rb}
    (matchAll : AccountsMatchState24 cb cl s a) (row : PoolBorrowCarried24 cb rb)
    (h : decode_and_validate_inputs_w24 p a req = .ok (.Ok (master,lane))) :
    ∃ m c l ck,
      Slice.index_usize a 0#usize = .ok m ∧
      Slice.index_usize a 1#usize = .ok c ∧
      Slice.index_usize a 2#usize = .ok l ∧
      decode_pool_v1_pair_forest_master_v1 (bytesAt s m.key) = .ok (.Ok master) ∧
      PairForestCheckpoint24.decode (bytesAt s c.key) = .ok (.Ok ck) ∧
      PairForestLaneState24.decode (bytesAt s l.key) = .ok (.Ok lane) ∧
      master.identity.asset_id.val < P24 ∧
      ck.sequence = req.checkpoint_sequence ∧
      PaymentPublic24.anchor_root req.payment = .ok ck.global_root ∧
      lane.lane_id = req.output_lane := by
  unfold decode_and_validate_inputs_w24 at h
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h prog hprog
  takeCall h b hb
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h nf hnf
  takeCall h raw hraw
  tryValue h laneId hlaneId
  rcases passGuard h with ⟨_, h⟩ | ⟨same, h⟩
  · rejectValue h
  takeCall h m hm
  takeCall h c hc
  takeCall h l hl
  tryValue h ownM hownM
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h data hdata
  obtain ⟨r,back⟩ := data
  rcases r with ref | err
  case Err => cases Result.ok_injective h
  takeCall h s0 hs0
  takeCall h dec hdec
  tryValue h master0 hmaster0
  takeCall h s1 hs1
  takeCall h s2 hs2
  takeCall h s3 hs3
  takeCall h b1 hb1
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  case inr => rejectValue h
  takeCall h key hkey
  takeCall h b2 hb2
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  tryValue h ownC hownC
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h dataC hdataC
  obtain ⟨rC,backC⟩ := dataC
  rcases rC with refC | err
  case Err => cases Result.ok_injective h
  takeCall h s4 hs4
  takeCall h decC hdecC
  tryValue h ck hck
  takeCall h seq hseq
  takeCall h s5 hs5
  takeCall h s6 hs6
  takeCall h s7 hs7
  takeCall h s8 hs8
  takeCall h b3 hb3
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  case inr => rejectValue h
  tryValue h ownL hownL
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · cases Result.ok_injective h
  takeCall h dataL hdataL
  obtain ⟨rL,backL⟩ := dataL
  rcases rL with refL | err
  case Err => cases Result.ok_injective h
  takeCall h s9 hs9
  takeCall h decL hdecL
  tryValue h lane0 hlane0
  takeCall h s10 hs10
  takeCall h s11 hs11
  takeCall h s12 hs12
  takeCall h b4 hb4
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  case inr => rejectValue h
  tryValue h checked hchecked
  cases checked
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))
  rw [borrowed_bytes matchAll row hm hdata hs0] at hdec
  rw [borrowed_bytes matchAll row hc hdataC hs4] at hdecC
  rw [borrowed_bytes matchAll row hl hdataL hs9] at hdecL
  have dm := hdec.trans (congrArg Result.ok (mapped_ok hmaster0))
  obtain ⟨_,_,_,_,_,_,_,_,root,_,_,_,_,_,_,_,_,sq,gr,_,lid⟩ :=
    check_inputs_identity_w24_sound _ _ _ _ _ _ _ hchecked
  refine ⟨m,c,l,ck,hm,hc,hl,dm,hdecC.trans (congrArg Result.ok (mapped_ok hck)),
    hdecL.trans (congrArg Result.ok (mapped_ok hlane0)),master_asset dm,sq,?_,?_⟩
  · rw [gr]; exact root
  · rw [lid]; symm; apply UScalar.eq_of_val_eq; simpa using same

#print axioms terminal_decoders
end V2.Funds5
