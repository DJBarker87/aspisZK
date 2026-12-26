import funds5.Selection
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

def TracksLanes (a : Slice AI) (pre : State) (st : ForestSnapshot24) : Prop :=
  ∀ (i : Fin 8) (idx : Usize) ai lane,
    idx.val = i.val → Slice.index_usize a idx = .ok ai →
    PairForestLaneState24.decode (bytesAt pre ai.key) = .ok (.Ok lane) →
    lane.lane_id.val = i.val → digest24OfArray lane.tree.root = st.laneRoots i

theorem lane_read {master ai root seq st} {expected : U8} {idx : Usize}
    (ma : AccountsMatchState24 cb cl pre a) (row : PoolBorrowCarried24 cb rb)
    (inv : TracksLanes a pre st) (i : Fin 8) (ix : idx.val = i.val) (id : expected.val = i.val)
    (atI : Slice.index_usize a (idx : Usize) = .ok ai)
    (h : decode_checkpoint_lane_one_24 p master ai (expected : U8) = .ok (.Ok (root,seq))) :
    digest24OfArray root = st.laneRoots i := by
  unfold decode_checkpoint_lane_one_24 at h
  tryValue h owner ho
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · cases Result.ok_injective h
  takeCall h data hd
  obtain ⟨r,back⟩ := data
  rcases r with ref | err
  case Err => cases Result.ok_injective h
  takeCall h bytes hb
  takeCall h dec hd1
  tryValue h lane hl
  rw [mapped_ok hl,borrowed_bytes ma row atI hd hb] at hd1
  takeCall h s1 hs1
  takeCall h s2 hs2
  takeCall h s3 hs3
  takeCall h s4 hs4
  takeCall h b hb
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  case inr => rejectValue h
  takeCall h key hk
  takeCall h ne hn
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨same,h⟩
  · rejectValue h
  have eq : lane.lane_id = expected := by simpa only [bne_iff_ne,not_not] using same
  rw [← (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).1]
  exact inv i idx ai lane ix atI hd1 (by rw [eq,id])

theorem all_lanes {key master global seqs st}
    (ma : AccountsMatchState24 cb cl pre a) (row : PoolBorrowCarried24 cb rb)
    (inv : TracksLanes a pre st)
    (h : read_checkpoint_lanes_w24 p key master a = .ok (.Ok (global,seqs))) :
    ∃ roots, pair_forest_global_root_24_pool roots = .ok global ∧
      (fun i : Fin 8 => digest24OfArray (roots.val[i.val]'(by
        have he := roots.property; change roots.val.length = 8 at he; omega))) = st.laneRoots := by
  unfold read_checkpoint_lanes_w24 at h
  takeCall h ai0 hi0
  takeCall h res0 hr0
  rcases res0 with ⟨r0,s0⟩ | err
  case Err => cases Result.ok_injective h
  have l0 := lane_read ma row inv ⟨0,by decide⟩ (by decide) (by decide) hi0 hr0
  takeCall h ai1 hi1
  takeCall h res1 hr1
  rcases res1 with ⟨r1,s1⟩ | err
  case Err => cases Result.ok_injective h
  have l1 := lane_read ma row inv ⟨1,by decide⟩ (by decide) (by decide) hi1 hr1
  takeCall h ai2 hi2
  takeCall h res2 hr2
  rcases res2 with ⟨r2,s2⟩ | err
  case Err => cases Result.ok_injective h
  have l2 := lane_read ma row inv ⟨2,by decide⟩ (by decide) (by decide) hi2 hr2
  takeCall h ai3 hi3
  takeCall h res3 hr3
  rcases res3 with ⟨r3,s3⟩ | err
  case Err => cases Result.ok_injective h
  have l3 := lane_read ma row inv ⟨3,by decide⟩ (by decide) (by decide) hi3 hr3
  takeCall h ai4 hi4
  takeCall h res4 hr4
  rcases res4 with ⟨r4,s4⟩ | err
  case Err => cases Result.ok_injective h
  have l4 := lane_read ma row inv ⟨4,by decide⟩ (by decide) (by decide) hi4 hr4
  takeCall h ai5 hi5
  takeCall h res5 hr5
  rcases res5 with ⟨r5,s5⟩ | err
  case Err => cases Result.ok_injective h
  have l5 := lane_read ma row inv ⟨5,by decide⟩ (by decide) (by decide) hi5 hr5
  takeCall h ai6 hi6
  takeCall h res6 hr6
  rcases res6 with ⟨r6,s6⟩ | err
  case Err => cases Result.ok_injective h
  have l6 := lane_read ma row inv ⟨6,by decide⟩ (by decide) (by decide) hi6 hr6
  takeCall h ai7 hi7
  takeCall h res7 hr7
  rcases res7 with ⟨r7,s7⟩ | err
  case Err => cases Result.ok_injective h
  have l7 := lane_read ma row inv ⟨7,by decide⟩ (by decide) (by decide) hi7 hr7
  have lanes : (fun i : Fin 8 => digest24OfArray
      ([r0,r1,r2,r3,r4,r5,r6,r7][i.val]'(by simp))) = st.laneRoots := by
    funext i
    rcases i with ⟨i,hi⟩
    interval_cases i
    · exact l0
    · exact l1
    · exact l2
    · exact l3
    · exact l4
    · exact l5
    · exact l6
    · exact l7
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · takeCall h progress hp
    rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
    · rejectValue h
    takeCall h root hh
    takeCall h canon hc
    rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
    case inr => rejectValue h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact ⟨_,hh,lanes⟩
  · takeCall h root hh
    takeCall h canon hc
    rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
    case inr => rejectValue h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact ⟨_,hh,lanes⟩

#print axioms lane_read
#print axioms all_lanes
end V2.Funds5
