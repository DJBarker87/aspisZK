import Effects

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace V2.Funds9
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Funds5 V2.Funds2.RuntimeRows24

variable {p : PK} {a : Slice AI} {ix : Bytes} {rent : solana_rent.Rent}

def Genesis (p : PK) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent)
    (image : Array U8 384#usize) (lanes : Slice (Array U8 928#usize)) : Prop :=
  ∃ init native mint pl addr enc vec,
    decode_pair_forest_initialize_w24_instruction ix = .ok (.Ok init) ∧
    is_native_init_24 init = .ok native ∧
    (if native then vault.NATIVE_SOL_ASSET_MINT = .ok mint
      else ∃ ai, Slice.index_usize a 9#usize = .ok ai ∧ mint = ai.key) ∧
    plan_initialize_accounts_24 p a mint native (if native then 9#usize else 10#usize) rent =
      .ok (.Ok pl) ∧
    AspisV2Pool.solana_pubkey.Pubkey.to_bytes pl.expected_master = .ok addr ∧
    encode_pool_v1_pair_forest_master_v1 {
      bump := pl.master_bump
      identity := ⟨addr,init.asset_mint,init.token_program,init.asset_id,init.deployment_domain⟩
      verifier_policy := init.verifier_policy
      initialized_lane_mask := POOL_V1_PAIR_FOREST_ALL_LANES_MASK
      has_checkpoint := false
      next_checkpoint_sequence := 0#u64
      last_checkpoint_lane_sequences := Array.repeat 8#usize 0#u64 } = .ok enc ∧
    core.result.Result.map_err
      (finalize_initialize_w24.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1ProgramError rt)
      enc () = .ok (.Ok image) ∧
    genesis_lane_images_24 pl.expected_master pl.lane_bumps = .ok vec ∧ lanes = alloc.vec.Vec.deref vec

def InitialAt (p : PK) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) : Prop :=
  ∃ c m ls, Genesis p a ix rent m ls ∧ write_initialize_accounts_24 a c m ls = .ok (.Ok ())

theorem finalizeAt {init mint native payer sys}
    (hi0 : decode_pair_forest_initialize_w24_instruction ix = .ok (.Ok init))
    (hn : is_native_init_24 init = .ok native)
    (hm : if native then vault.NATIVE_SOL_ASSET_MINT = .ok mint
      else ∃ ai, Slice.index_usize a 9#usize = .ok ai ∧ mint = ai.key)
    (h : finalize_initialize_w24 rt p a init mint native (if native then 9#usize else 10#usize)
      payer sys rent () = .ok (.Ok (), ())) : InitialAt p a ix rent := by
  unfold finalize_initialize_w24 at h
  takeCall h r plan
  cases r with
  | Err => cases Result.ok_injective h
  | Ok pl =>
    takeCall h bytes hb
    takeCall h enc he
    takeTry h image hi
    takeCall h lanes hl
    takePair h cr hc
    cases cr with
    | Err => cases Result.ok_injective h
    | Ok c =>
      takeCall h zero hz
      cases zero with
      | Err => cases Result.ok_injective h
      | Ok =>
        takeCall h w hw
        refine ⟨c, image, alloc.vec.Vec.deref lanes, ⟨init,native,mint,pl,bytes,enc,lanes,hi0,hn,hm,plan,hb,he,hi,hl,rfl⟩, ?_⟩
        finishPair h hw

theorem initializeAt
    (h : process_pair_forest_initialize_w24 rt p a ix rent () = .ok (.Ok (), ())) :
    InitialAt p a ix rent := by
  unfold process_pair_forest_initialize_w24 at h
  takeTry h init hi
  takeCall h native hn
  cases native
  case true =>
    simp only [↓reduceIte] at h
    takeTry h count hc
    takeTry h unique hu
    takeCall h payer hp
    takeCall h sys hs
    takeTry h check hcheck
    takeCall h mint hm
    exact finalizeAt (mint := mint) (payer := 10#usize) (sys := 11#usize) hi hn hm h
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    takeTry h count hc
    takeTry h unique hu
    takeCall h payer hp
    takeCall h sys hs
    takeTry h check hcheck
    takeCall h token ht
    takeTry h tc htc
    takeCall h mint hm
    takeTry h mc hmc
    exact finalizeAt (mint := mint.key) (payer := 12#usize) (sys := 13#usize) hi hn ⟨mint,hm,rfl⟩ h

#print axioms initializeAt
end V2.Funds9
