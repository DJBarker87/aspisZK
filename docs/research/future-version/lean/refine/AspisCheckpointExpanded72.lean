import AspisCheckpointContinue71

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix72
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix70 AspisRefine.BorrowFix71
open aspis_statement.pool_v1.pair_forest_accounts

def checkpoint_chain72 (pool master : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) :
    Result (core.result.Result (Array PoolV1PairForestLaneStateV1 8#usize) solana_program_error.ProgramError) := do
  let v0 := alloc.vec.Vec.with_capacity PoolV1PairForestLaneStateV1 POOL_V1_PAIR_FOREST_LANE_COUNT
  let r0 ← branch70 pool master accounts 0#usize 0#u8 v0
  match r0 with
  | .Err err => .ok (.Err err)
  | .Ok v1 => do
    let r1 ← branch70 pool master accounts 1#usize 1#u8 v1
    match r1 with
    | .Err err => .ok (.Err err)
    | .Ok v2 => do
      let r2 ← branch70 pool master accounts 2#usize 2#u8 v2
      match r2 with
      | .Err err => .ok (.Err err)
      | .Ok v3 => do
        let r3 ← branch70 pool master accounts 3#usize 3#u8 v3
        match r3 with
        | .Err err => .ok (.Err err)
        | .Ok v4 => do
          let r4 ← branch70 pool master accounts 4#usize 4#u8 v4
          match r4 with
          | .Err err => .ok (.Err err)
          | .Ok v5 => do
            let r5 ← branch70 pool master accounts 5#usize 5#u8 v5
            match r5 with
            | .Err err => .ok (.Err err)
            | .Ok v6 => do
              let r6 ← branch70 pool master accounts 6#usize 6#u8 v6
              match r6 with
              | .Err err => .ok (.Err err)
              | .Ok v7 => do
                let r7 ← branch70 pool master accounts 7#usize 7#u8 v7
                match r7 with
                | .Err err => .ok (.Err err)
                | .Ok v8 => do
                  let s ← alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v8
                  let r ← BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize s
                  core.result.Result.map_err
                    pair_forest.decode_checkpoint_lanes_box_v1.closure.Insts.CoreOpsFunctionFnOnceTupleBoxSlicePoolV1PairForestLaneStateV1ProgramError r ()

theorem checkpoint_expanded72 (pool master : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo) :
    pair_forest.decode_checkpoint_lanes_box_v1 pool master accounts = checkpoint_chain72 pool master accounts := by
  unfold pair_forest.decode_checkpoint_lanes_box_v1 checkpoint_chain72
  simp only [branch70, bind_tc_eq, Aeneas.Std.bind_assoc]
  congr 1
  funext ai0
  congr 1
  funext r0
  cases r0 with
  | Err err => simp only [bind_tc_eq, bind_ok]
  | Ok state =>
    simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
    congr 1
    funext v0
    congr 1
    funext ai1
    congr 1
    funext r1
    cases r1 with
    | Err err => simp only [bind_tc_eq, bind_ok]
    | Ok state =>
      simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
      congr 1
      funext v1
      congr 1
      funext ai2
      congr 1
      funext r2
      cases r2 with
      | Err err => simp only [bind_tc_eq, bind_ok]
      | Ok state =>
        simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
        congr 1
        funext v2
        congr 1
        funext ai3
        congr 1
        funext r3
        cases r3 with
        | Err err => simp only [bind_tc_eq, bind_ok]
        | Ok state =>
          simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
          congr 1
          funext v3
          congr 1
          funext ai4
          congr 1
          funext r4
          cases r4 with
          | Err err => simp only [bind_tc_eq, bind_ok]
          | Ok state =>
            simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
            congr 1
            funext v4
            congr 1
            funext ai5
            congr 1
            funext r5
            cases r5 with
            | Err err => simp only [bind_tc_eq, bind_ok]
            | Ok state =>
              simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
              congr 1
              funext v5
              congr 1
              funext ai6
              congr 1
              funext r6
              cases r6 with
              | Err err => simp only [bind_tc_eq, bind_ok]
              | Ok state =>
                simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]
                congr 1
                funext v6
                congr 1
                funext ai7
                congr 1
                funext r7
                cases r7 with
                | Err err => simp only [bind_tc_eq, bind_ok]
                | Ok state =>
                  simp only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok]

#print axioms checkpoint_expanded72
end AspisRefine.BorrowFix72
end
