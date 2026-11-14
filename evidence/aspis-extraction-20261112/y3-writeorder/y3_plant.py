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
usage: y3_plant.py <raw dir of 4dceeaab48e> <out dir>      (writes <out>/<M>/{Funs,Types,FunsExternal_Template}.lean)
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


def main():
    src, out = Path(sys.argv[1]), Path(sys.argv[2])
    text = (src / "Funs.lean").read_text()
    print("original Funs.lean sha256 %s" % hashlib.sha256(text.encode()).hexdigest())
    for name, edits in MUTANTS.items():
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
