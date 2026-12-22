import compose5.Marker
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2 AspisV2.r1_pool_adapter_w24
open AspisV2.aspis_statement.pool_v1.f5w24_types
open V2.Funds10.Sample alloc.vec

open V2.Refine.Iff.Fixture V2.Funds2.RuntimeRows24 V2.Funds10
open AspisV2.aspis_r1_cost_probe
open V2.Refine.Fwd8 AspisV2.aspis_statement.pool_v1.pair_forest_accounts
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "v" => readonlyInfo s h

def liveLane : PairForestLaneState24 :=
  let live := fixturePub.transition.live_snapshot
  ⟨pk_master,3#u8,255#u8,⟨1#u64,live.current_root,live.frontier⟩⟩

theorem proofTag : fixtureProof.val[8]? = some 2#u8 := by
  have b : proofBytes37[8]? = some 2 := by
    have h := fixtureProof_take16
    rw [fixtureProof_bytes] at h
    have t := congrArg (fun xs : List UInt8 => xs[8]?) h
    change (proofBytes37.take 16)[8]? = some 2 at t
    simpa only [List.getElem?_take,show 8 < 16 by decide,↓reduceIte] using t
  unfold fixtureProof withdrawal37
  rw [Array.val_to_slice,Array.from_val,List.getElem?_map,b]
  rfl

theorem tagAt {x y : Slice U8} {p : List U8}
    (size : p.length = 848) (data : x.val = p ++ y.val)
    (tag : y.val[8]? = some 2#u8) : x.index_usize 856#usize = .ok 2#u8 := by
  have atByte : x.val[856]? = some 2#u8 := by
    rw [data,List.getElem?_append_right (by omega),size]
    exact tag
  unfold Slice.index_usize
  rw [show x[856#usize]? = some 2#u8 from atByte]

theorem afterDecoded
    (decode : PairVerifiedAfterstate24.decode candidate.to_slice =
      .ok (.Ok fixturePub.transition.candidate_afterstate)) :
    decode_afterstate_boxed_w24 staged.to_slice = .ok (.Ok fixturePub.transition.candidate_afterstate) := by
  have tag := tagAt (p := candidate.val) candidate.property buffer_input proofTag
  have add (x y z : Usize) (e : x.val+y.val=z.val) : Usize.wrapping_add x y = z := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,e,Nat.mod_eq_of_lt (UScalar.hSize _)]
  unfold decode_afterstate_boxed_w24
  simp only [tree,V2.Refine.proof_size,bind_ok,lift,add 848#usize 65372#usize 66220#usize rfl,
    sizeOfArray,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,add 848#usize 8#usize 856#usize rfl,
    tag,transport.Variant.tag,first848,decode,core.result.Result.map_err,try_branch_ok]

theorem keyNe (e : JointExternalAgreement24) (eq : PoolPubkeyEqRow) (x : solana_pubkey.Pubkey) :
    core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey x x =
      .ok false := commonKey e eq x

def laneSeeds := (Array.make 4#usize [PAIR_FOREST_LANE_SEED,pk_master.to_slice,bump 3#u8,bump 255#u8]).to_slice
theorem statementBuilt (e : JointExternalAgreement24) (eq : PoolPubkeyEqRow)
    (ops : Operations s h)
    (addr : solana_pubkey.Pubkey.create_program_address laneSeeds (pk s program) = .ok (.Ok (v 2).key))
    (decode : PairForestLaneState24.decode data2.to_slice = .ok (.Ok liveLane))
    (after : PairVerifiedAfterstate24.decode candidate.to_slice =
      .ok (.Ok fixturePub.transition.candidate_afterstate)) :
    build_stmt_boxed_w24 (pk s program) req (v 0).key domain (v 2) data2.to_slice
      staged.to_slice = .ok (.Ok (fixturePub,1#u64)) := by
  have k : solana_pubkey.Pubkey.to_bytes (v 0).key = .ok pk_master :=
    (e.pubkey_to_bytes_eq _).symm.trans (view s pk_master)
  have key : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (v 0).key =
      .ok pk_master.to_slice := (e.pubkey_as_ref_eq _).symm.trans ops.spl.asRef
  have l : decode_lane_boxed_w24 (pk s program) (v 0).key 3#u8 (v 2) data2.to_slice = .ok (.Ok liveLane) := by
    unfold laneSeeds bump at addr
    unfold decode_lane_boxed_w24
    simp only [decode,key,bind_ok,lift,core.result.Result.map_err,try_branch_ok,
      show liveLane.bump = 255#u8 from rfl,addr,k,show liveLane.master = pk_master from rfl,
      equal32,show liveLane.lane_id = 3#u8 from rfl,Bool.false_eq_true,bne_self_eq_false,↓reduceIte,keyNe e eq]
  have cap : PAIR_CAPACITY_24 = .ok 1048576#u64 := by unfold PAIR_CAPACITY_24 TREE_DEPTH_24; rfl
  have inc : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
      (some 2#u64) (some 2#u64) = Result.ok false := by
    change (do let b ← core.cmp.PartialEqU64.eq 2#u64 2#u64; Result.ok (!b)) = Result.ok false
    simp [core.cmp.impls.PartialEqU64.eq,liftFun2]
  unfold build_stmt_boxed_w24
  simp only [show req.output_lane = 3#u8 from rfl,l,afterDecoded after,bind_ok,try_branch_ok,cap,
    show liveLane.tree.next_leaf_index = 1#u64 from rfl,show ¬ (1#u64 ≥ 1048576#u64) by decide,
    ↓reduceIte,lift,show U64.checked_add 1#u64 1#u64 = some 2#u64 from rfl,
    show fixturePub.transition.candidate_afterstate.next_pair_index = 2#u64 from rfl,
    inc,Bool.false_eq_true,k]
  rfl
#print axioms statementBuilt
end V2.Compose.Step3.Capture
