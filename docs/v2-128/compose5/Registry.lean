import compose5.Statement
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

def vMaster : PoolV1PairForestMasterV1 :=
  ⟨254#u8,⟨pk_master,pk_mint,pk_token,77#u32,domain⟩,
    ⟨3#u8,owner 7,Array.repeat 32#usize 0#u8,Array.repeat 32#usize 7#u8⟩,
    255#u8,true,2#u64,seqs⟩
def vCheckpoint : PairForestCheckpoint24 :=
  ⟨pk_master,domain,1#u64,payment.anchor_root,seqs,254#u8⟩

def vSeeds0 := (Array.make 3#usize [PAIR_FOREST_MASTER_SEED,
  pk_mint.to_slice,bump 254#u8]).to_slice
def vSeeds1 := (Array.make 4#usize [PAIR_FOREST_CHECKPOINT_SEED,
  pk_master.to_slice,(core.num.U64.to_le_bytes 1#u64).to_slice,bump 254#u8]).to_slice

structure VerifierCalls (clk : solana_clock.Clock) : Prop where
  pool : _root_.r1_pool_adapter_w24.pool_program_id = .ok program
  time : solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clk)
  length : solana_account_info.AccountInfo.try_data_len (v 17) = .ok (.Ok 1768#usize)
  proof : Read s h 10 staged.to_slice
  laneRead : Read s h 2 data2.to_slice
  masterRead : Read s h 0 data0.to_slice
  checkpointRead : Read s h 1 data1.to_slice
  addr0 : solana_pubkey.Pubkey.create_program_address vSeeds0 (pk s program) = .ok (.Ok (v 0).key)
  addr1 : solana_pubkey.Pubkey.create_program_address vSeeds1 (pk s program) = .ok (.Ok (v 1).key)
  addr2 : solana_pubkey.Pubkey.create_program_address laneSeeds (pk s program) = .ok (.Ok (v 2).key)
  hash : digestRow

structure VerifierData (slot : U64) : Prop where
  decoded : PairForestTerminalRequest24.decode request.to_slice = .ok (.Ok req)
  masterDecode : decode_pool_v1_pair_forest_master_v1 data0.to_slice = .ok (.Ok vMaster)
  checkpointDecode : PairForestCheckpoint24.decode data1.to_slice = .ok (.Ok vCheckpoint)
  laneDecode : PairForestLaneState24.decode data2.to_slice = .ok (.Ok liveLane)
  afterDecode : PairVerifiedAfterstate24.decode candidate.to_slice =
    .ok (.Ok fixturePub.transition.candidate_afterstate)
  auth : authenticate_registry_w24 (keyAt s 9) (pk s program) (v 0) vMaster (v 7) (v 8)
    slot = .ok (.Ok ())

private theorem reflexiveNe {T : Type} {n : Usize}
    (inst : core.cmp.PartialEq T T)
    (hrefl : ∀ x : T, inst.ne x x = Result.ok false) (a : Array T n) :
    core.array.equality.PartialEqArray.ne inst a a = Result.ok false := by
  unfold core.array.equality.PartialEqArray.ne
  have heq : core.array.equality.PartialEqArray.eq inst a a = Result.ok true := by
    unfold core.array.equality.PartialEqArray.eq
    rw [ite_eq_left rfl]
    have hzip : ∀ xs : List T,
        (List.zip xs xs).allM (fun p => do
          let b ← inst.ne p.1 p.2
          Result.ok (!b)) = Result.ok true := by
      intro xs; induction xs with
      | nil => simp [Pure.pure]
      | cons x xs ih => simp [List.zip_cons_cons, List.allM_cons, hrefl x, ih, Bind.bind]
    exact hzip a.val
  rw [heq]; simp [Bind.bind]


theorem fieldNe (x : aspis_core.field.M31) :
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x x = .ok false := by
  change (do let b ← Result.ok (decide (x = x)); Result.ok (!b)) = Result.ok false
  simp

theorem verifierInputs {clk} (e : JointExternalAgreement24) (eq : PoolPubkeyEqRow)
    (ops : Operations s h) (c : VerifierCalls s h clk) (d : VerifierData s h clk.slot) :
    VerifierInputs s h clk := by
  have k : solana_pubkey.Pubkey.to_bytes (v 0).key = .ok pk_master :=
    (e.pubkey_to_bytes_eq _).symm.trans (view s pk_master)
  have key : solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref (v 0).key =
      .ok pk_master.to_slice := (e.pubkey_as_ref_eq _).symm.trans ops.spl.asRef
  refine ⟨c.pool,c.time,c.length,c.proof,c.laneRead,c.hash,d.decoded,?_,?_,
    statementBuilt s h e eq ops c.addr2 d.laneDecode d.afterDecode⟩
  · obtain ⟨_,_,br,dr⟩ := c.masterRead
    have addr := c.addr0
    unfold vSeeds0 bump at addr
    have asset : core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
        77#u32 77#u32 = .ok false := fieldNe _
    have asRef : Array.Insts.CoreConvertAsRefSlice.as_ref pk_mint = .ok pk_mint.to_slice := rfl
    unfold auth_master_and_registry_w24
    simp only [br,dr,d.masterDecode,bind_ok,Aeneas.Std.uncurry,try_branch_ok,core.result.Result.map_err,
      show vMaster.identity.asset_mint = pk_mint from rfl,asRef,lift,
      show vMaster.bump = 254#u8 from rfl,addr,k,show vMaster.identity.pool = pk_master from rfl,
      equal32,Bool.false_eq_true,↓reduceIte,show vMaster.initialized_lane_mask = 255#u8 from rfl,
      POOL_V1_PAIR_FOREST_ALL_LANES_MASK,bne_self_eq_false,keyNe e eq,
      show PaymentPublic24.pool req.payment = .ok pk_master from rfl,
      show PaymentPublic24.deployment_domain req.payment = .ok domain from rfl,
      show vMaster.identity.deployment_domain = domain from rfl,
      show PaymentPublic24.asset_id req.payment = .ok 77#u32 from rfl,
      show vMaster.identity.asset_id = 77#u32 from rfl,asset,d.auth]
  · obtain ⟨_,_,br,dr⟩ := c.checkpointRead
    have addr := c.addr1
    unfold vSeeds1 bump at addr
    have root := reflexiveNe aspis_core.field.M31.Insts.CoreCmpPartialEqM31 fieldNe payment.anchor_root
    unfold check_checkpoint_w24
    simp only [br,dr,d.checkpointDecode,bind_ok,Aeneas.Std.uncurry,try_branch_ok,core.result.Result.map_err,
      key,lift,show vCheckpoint.sequence = 1#u64 from rfl,show vCheckpoint.bump = 254#u8 from rfl,
      addr,k,show vCheckpoint.master = pk_master from rfl,equal32,Bool.false_eq_true,↓reduceIte,
      show vCheckpoint.deployment_domain = domain from rfl,show req.checkpoint_sequence = 1#u64 from rfl,
      anchor,bne_self_eq_false,show PaymentPublic24.anchor_root req.payment = .ok payment.anchor_root from rfl,
      show vCheckpoint.global_root = payment.anchor_root from rfl,root,keyNe e eq]

#print axioms verifierInputs
end V2.Compose.Step3.Capture
