#!/usr/bin/env python3
"""Y3: planted violations of the write order in copies of the raw Pool emission of 4dceeaab48e (text mutants for the
gate; they are not compiled). Each mutant is the raw directory with Funs.lean edited by exact text replacement; every
replacement must match exactly once in the original, or the script stops.

  M1 reorder inside one definition: write_root_page_v1, same-page append: the counter write before the root write.
  M2 reorder across definitions: write_terminal_accounts_v1 writes the nullifier marker before the page (the page call
     write_root_page_v1 moved after the marker write).
  M3 dropped write: write_terminal_accounts_v1 returns Ok where it wrote the marker.
  M4 dropped write: write_deposit_accounts_v1, genesis arm, returns Ok where it wrote the page.
  M5 another account: write_terminal_accounts_v1 writes the lane image to accounts[3] instead of accounts[2].
  N1 control, no change of meaning: write_terminal_accounts_v1 with one local renamed (s2 -> s2_renamed). The gate
     must pass it.
Verifier program (the emission of 4dceeaab48e, identical at d78cbfaa403 and the head), close_checkpoint and the
dispatch:
  V1 reorder: the base's lamports written before the checkpoint's.
  V2 reorder: the checkpoint's data zeroed after its lamports.
  V3 dropped write: the checkpoint's data is not zeroed.
  V4 another account: the total written to the checkpoint's lamports instead of the base's.
  V5 a write outside the handler: the settlement route (stage2 arm of `process`) zeroes accounts[0].
  NV1 control: the local `total` renamed. The gate must pass it.
Pool, the final head's emission (aspis-next 80a44547ef4, lane F3's X7 run): a cross-program call moved after a data
write, in each handler that has both (the write stage moved before the call-making stage of the handler):
  CI initialize: the nine writes before the creations and the vault initialization.
  CC checkpoint: the two writes before the checkpoint creation.
  CD deposit: the lane and page writes before the token transfer.
  CS settlement: the lane, page and marker writes before the withdrawal transfer.
  NC control: the local `created` of the checkpoint handler renamed. The gate must pass it.
usage: y3_plant.py <raw dir> <out dir> [pool|verifier|pool-final]   (writes <out>/<M>/{Funs,Types,...}.lean)
"""
import hashlib
import shutil
import sys
from pathlib import Path

ROOT_APPEND = """    let s ← lift (Array.to_slice append.root_bytes)
    let r ←
      account_write.write_account_data_v1 page append.root_start
        append.root_end s
    match r with
    | core.result.Result.Ok _ =>
      let s1 ← lift (Array.to_slice append.filled_bytes)
      account_write.write_account_data_v1 page append.filled_start
        append.filled_end s1"""
ROOT_APPEND_SWAPPED = """    let s ← lift (Array.to_slice append.filled_bytes)
    let r ←
      account_write.write_account_data_v1 page append.filled_start
        append.filled_end s
    match r with
    | core.result.Result.Ok _ =>
      let s1 ← lift (Array.to_slice append.root_bytes)
      account_write.write_account_data_v1 page append.root_start
        append.root_end s1"""
TERM_TAIL = """        let r ← account_write.write_account_data_v1 ai 0#usize i1 s2
        match r with
        | core.result.Result.Ok _ =>
          let r1 ← pair_forest.write_root_page_v1 ai1 page_write
          match r1 with
          | core.result.Result.Ok _ =>
            let s3 ← lift (Array.to_slice marker_image)
            account_write.write_account_data_v1 ai2 0#usize
              aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
              s3
          | core.result.Result.Err _ => ok r1
        | core.result.Result.Err _ => ok r"""
TERM_TAIL_MARKER_FIRST = """        let r ← account_write.write_account_data_v1 ai 0#usize i1 s2
        match r with
        | core.result.Result.Ok _ =>
          let s3 ← lift (Array.to_slice marker_image)
          let r1 ← account_write.write_account_data_v1 ai2 0#usize
              aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
              s3
          match r1 with
          | core.result.Result.Ok _ =>
            pair_forest.write_root_page_v1 ai1 page_write
          | core.result.Result.Err _ => ok r1
        | core.result.Result.Err _ => ok r"""
TERM_TAIL_NO_MARKER = """        let r ← account_write.write_account_data_v1 ai 0#usize i1 s2
        match r with
        | core.result.Result.Ok _ =>
          let r1 ← pair_forest.write_root_page_v1 ai1 page_write
          match r1 with
          | core.result.Result.Ok _ =>
            ok (core.result.Result.Ok ())
          | core.result.Result.Err _ => ok r1
        | core.result.Result.Err _ => ok r"""
TERM_S2 = """        let s2 ← lift (Array.to_slice verified.next_lane_image)
        let r ← account_write.write_account_data_v1 ai 0#usize i1 s2
"""
TERM_S2_RENAMED = TERM_S2.replace("let s2 ←", "let s2_renamed ←").replace("i1 s2\n", "i1 s2_renamed\n")
DEP_GENESIS = """        | core.result.Result.Ok _ =>
          pair_forest.write_root_page_v1 ai1
            (pair_forest.RootPageWriteV1.TwoRootPrefix a)"""
DEP_GENESIS_DROPPED = """        | core.result.Result.Ok _ =>
          ok (core.result.Result.Ok ())"""
TERM_LANE = """  let ai ← Slice.index_usize accounts 2#usize
  let pvpftrv ←"""
TERM_LANE_3 = """  let ai ← Slice.index_usize accounts 3#usize
  let pvpftrv ←"""

MUTANTS = {
    "M1-reorder-append": [(ROOT_APPEND, ROOT_APPEND_SWAPPED)],
    "M2-reorder-marker-before-page": [(TERM_TAIL, TERM_TAIL_MARKER_FIRST)],
    "M3-drop-marker": [(TERM_TAIL, TERM_TAIL_NO_MARKER)],
    "M4-drop-genesis-page": [(DEP_GENESIS, DEP_GENESIS_DROPPED)],
    "M5-lane-to-accounts3": [(TERM_LANE, TERM_LANE_3)],
    "N1-rename-only": [(TERM_S2, TERM_S2_RENAMED)],
}


V_ZERO = """                          let r5 ← r1_pool_adapter.write_zero_data ai
"""
V_LAMP_CK = """                            let r6 ← r1_pool_adapter.write_lamports ai 0#u64
"""
V_LAMP_BASE = """                              let r7 ←
                                r1_pool_adapter.write_lamports ai1 total"""
V_SOME_TOTAL = """                        | some total =>
"""
V_STAGE2 = """        else r1_pool_adapter.owned.stage2 program_id accounts data
"""
VMUTANTS = {
    "V1-reorder-base-lamports-first": [(V_LAMP_CK, "                            let r6 ← r1_pool_adapter.write_lamports ai1 total\n"),
                                        (V_LAMP_BASE, "                              let r7 ←\n                                r1_pool_adapter.write_lamports ai 0#u64")],
    "V2-reorder-zero-data-last": [(V_ZERO, "                          let r5 ← r1_pool_adapter.write_lamports ai 0#u64\n"),
                                  (V_LAMP_CK, "                            let r6 ← r1_pool_adapter.write_lamports ai1 total\n"),
                                  (V_LAMP_BASE, "                              let r7 ←\n                                r1_pool_adapter.write_zero_data ai")],
    "V3-drop-zero-data": [(V_ZERO, "                          let r5 ← ok (core.result.Result.Ok ())\n")],
    "V4-total-to-checkpoint": [(V_LAMP_BASE, "                              let r7 ←\n                                r1_pool_adapter.write_lamports ai total")],
    "V5-write-on-settlement-route": [(V_STAGE2, """        else
          let ai ← Slice.index_usize accounts 0#usize
          r1_pool_adapter.write_zero_data ai
""")],
    "NV1-rename-only": [(V_SOME_TOTAL, "                        | some total_renamed =>\n"),
                        (V_LAMP_BASE, "                              let r7 ←\n                                r1_pool_adapter.write_lamports ai1 total_renamed")],
}


CK_OLD = """              let (r6, runtime1) ←
                pair_forest.create_checkpoint_account_if_needed_v1
                  processorPoolCpiRuntimeV1Inst program_id accounts val val1
                  runtime
              match r6 with
              | core.result.Result.Ok created =>
                let r7 ←
                  pair_forest.checkpoint_zeroed_data_len_v1 program_id ai1
                    created rent
                match r7 with
                | core.result.Result.Ok len =>
                  let r8 ←
                    pair_forest.write_checkpoint_accounts_v1 ai1 ai len
                      val.checkpoint_image val.next_master_image
                  ok (r8, runtime1)
"""
CK_MOVED = """              let r8 ←
                pair_forest.write_checkpoint_accounts_v1 ai1 ai 192#usize
                  val.checkpoint_image val.next_master_image
              let (r6, runtime1) ←
                pair_forest.create_checkpoint_account_if_needed_v1
                  processorPoolCpiRuntimeV1Inst program_id accounts val val1
                  runtime
              match r6 with
              | core.result.Result.Ok created =>
                let r7 ←
                  pair_forest.checkpoint_zeroed_data_len_v1 program_id ai1
                    created rent
                match r7 with
                | core.result.Result.Ok len =>
                  ok (r8, runtime1)
"""
CK_RENAMED = CK_OLD.replace("Ok created =>", "Ok created_renamed =>").replace("    created rent", "    created_renamed rent")
DEP_OLD = """          let (r4, runtime2) ←
            pair_forest.settle_deposit_transfer_v1
              processorPoolCpiRuntimeV1Inst runtime1 accounts token_start plan
          match r4 with
          | core.result.Result.Ok _ =>
            let r5 ←
              pair_forest.write_deposit_accounts_v1 accounts
                writable_page_index created_page_data_len mode inputs
            ok (r5, runtime2)
"""
DEP_MOVED = """          let r5 ←
            pair_forest.write_deposit_accounts_v1 accounts
              writable_page_index created_page_data_len mode inputs
          let (r4, runtime2) ←
            pair_forest.settle_deposit_transfer_v1
              processorPoolCpiRuntimeV1Inst runtime1 accounts token_start plan
          match r4 with
          | core.result.Result.Ok _ =>
            ok (r5, runtime2)
"""
TER_OLD = """        let (r3, runtime2) ←
          pair_forest.settle_terminal_withdrawal_v1
            processorPoolCpiRuntimeV1Inst runtime1 accounts ai
            layout.token_start withdrawal_plan
        match r3 with
        | core.result.Result.Ok _ =>
          let a ←
            nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker
              ready_marker
          let r4 ←
            pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane
              verified a created_marker_data_len
          match r4 with
"""
TER_MOVED = """        let a ←
          nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker
            ready_marker
        let r4 ←
          pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane
            verified a created_marker_data_len
        let (r3, runtime2) ←
          pair_forest.settle_terminal_withdrawal_v1
            processorPoolCpiRuntimeV1Inst runtime1 accounts ai
            layout.token_start withdrawal_plan
        match r3 with
        | core.result.Result.Ok _ =>
          match r4 with
"""
INI_OLD = """                    let (r9, runtime1) ←
                      pair_forest.create_initialize_accounts_v1
                        processorPoolCpiRuntimeV1Inst program_id accounts plan
                        runtime
"""
INI_MOVED = """                    let s0 := alloc.vec.Vec.deref images
                    let r11 ←
                      pair_forest.write_initialize_accounts_v1 accounts
                        plan image s0
                    let (r9, runtime1) ←
                      pair_forest.create_initialize_accounts_v1
                        processorPoolCpiRuntimeV1Inst program_id accounts plan
                        runtime
"""
INI_WRITE = """                        let r11 ←
                          pair_forest.write_initialize_accounts_v1 accounts
                            created image s
                        ok (r11, runtime1)
"""
INI_WRITE_GONE = """                        ok (r11, runtime1)
"""
FMUTANTS = {
    "CI-initialize-writes-before-creations": [(INI_OLD, INI_MOVED), (INI_WRITE, INI_WRITE_GONE)],
    "CC-checkpoint-writes-before-creation": [(CK_OLD, CK_MOVED)],
    "CD-deposit-writes-before-transfer": [(DEP_OLD, DEP_MOVED)],
    "CS-settlement-writes-before-withdrawal": [(TER_OLD, TER_MOVED)],
    "NC-checkpoint-rename-only": [(CK_OLD, CK_RENAMED)],
}


def main():
    src, out = Path(sys.argv[1]), Path(sys.argv[2])
    program = sys.argv[3] if len(sys.argv) > 3 else "pool"
    text = (src / "Funs.lean").read_text()
    print("original Funs.lean sha256 %s" % hashlib.sha256(text.encode()).hexdigest())
    for name, edits in {"pool": MUTANTS, "verifier": VMUTANTS, "pool-final": FMUTANTS}[program].items():
        t = text
        for old, new in edits:
            n = text.count(old)
            if n != 1:
                sys.exit("%s: the text to replace occurs %d times" % (name, n))
            t = t.replace(old, new)
        d = out / name
        d.mkdir(parents=True, exist_ok=True)
        (d / "Funs.lean").write_text(t)
        for f in ("Types.lean", "FunsExternal_Template.lean", "TypesExternal_Template.lean"):
            if (src / f).exists():
                shutil.copyfile(src / f, d / f)
        print("%s: %d edit(s); Funs.lean sha256 %s" % (name, len(edits), hashlib.sha256(t.encode()).hexdigest()))


if __name__ == "__main__":
    main()
