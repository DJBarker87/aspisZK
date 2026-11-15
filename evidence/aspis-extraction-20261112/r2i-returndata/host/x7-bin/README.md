# The consolidated X7 driver for the final head (lane Y1, 15 November)

Status: a tool record. Nothing here is proved or established. A passing gate is a check of the property it names on
the inputs it ran. Target not yet established.

This directory is the one X7 driver the lead asked for. It merges:
- lane R2F's scripts (`W/r2f/x7/bin`, round 2f final 43f80fd9d67);
- Y1's gate (ix) steps, previously a patch on `aspis/y1-backfn-20261114`;
- Y3's gate (v) patches (ee564563d11 on `aspis/y3-writeorder-20261114`);
- F3's deposit-decoder gate (x) (aspis-next 80a44547ef4);
- the borrow-confinement step (xi), for the soundness lead's O-BORROW.

Host copy: `W/y1/final-bin`, replaced only by rename. `W/x7/bin` is not touched; the lead installs this by rename.

## 1. Every gate and its source

| gate | step | scripts | source |
|---|---|---|---|
| (i) bodiless Aspis declarations | g1-P | fv_emit_bodiless.py | X7; R2F accepts the config's cpi_read_boundaries |
| (ii) completeness | g2-P | fv_emit_complete.py | X7 |
| (iii) reversed mutable iterator, name scan | g3 | fv_emit_gate_mutiter.py, fv_x1b_*.py | X7 |
| (iii') the same by type | g3t | fv_emit_gate_types.py iter | X7 |
| (iv) account write route, name scan | g4 | fv_emit_gate_writeroute.py | X7 |
| (iv') mutation calls by type | g4t | fv_emit_gate_types.py state | X7 |
| (iv-c) cross-program call route (Pool) | g4c | fv_emit_gate_cpiroute.py | R2F |
| (v) read before write and write order, sequence form, both programs | g5-P | fv_emit_gate_writeorder_seq.py, fv_emit_writeseq.py, fv_emit_writeorder_ref_{pool,verifier}_3d700effcab.json | Y3 (patches g5-pool-on-r2f, g5-verifier-on-r2f); cross-program calls are not yet path steps (each run says so in notes.txt) |
| (v) text form (information only, info/) | g5-text-P | fv_emit_gate_writeorder.py | X7 |
| (v-teeth) Y3's emission mutants | t5 | fv_emit_gate_v_teeth.sh, y3_plant.py | Y3's plants; wrapper Y1 |
| (vi) boundary grammar, forms D/Z/L/H and C with the owner element | g6 | fv_emit_gate_grammar.sh, fv_emit_boundary_check.py, fv_emit_negatives/, fv_emit_negatives_c/ | X7; R2F (form C) |
| (vii) target_os sites | g7 | fv_emit_gate_targetos.py | X7 |
| (viii) read after write | g8 | fv_emit_gate_raw.sh, fv_emit_read_after_write.py, fv_emit_raw_planted/ | X7 |
| (viii') read after call; account-sensitive with reasons, teeth on the head and on P1/P2 | g8 | fv_emit_read_after_call.py, fv_emit_account_fields_llbc.py, fv_emit_no_cpi.py, fv_emit_rac_reasons.py, fv_emit_rac_planted/ | R2F |
| planted controls of the scans | plant | fv_emit_plant.sh, fv_emit_plant/ | X7 |
| (ix) dropped give-back (A/B/U), exact give-backs from the LLBC | g9-P | fv_emit_gate_backfn.py, fv_emit_gate_backfn_libtypes.tsv | Y1 (boundary list: write_boundaries only) |
| (ix-C rows) every rule C/D callee has a trust row | g9c-P | fv_emit_gate_rulec_rows.py, trust/ | Y1 |
| (ix-E) iterator walks E1-E3 | g9e-P | fv_emit_gate_iterwalk.py, fv_emit_gate_iterwalk_keeps.txt | Y1 (two keeps, provisional, pending Y2) |
| (ix-C2) every externals.tsv row has a trust row | g9c2-P | fv_emit_gate_extmap.py, trust/ | Y1 |
| (ix-C3) every class change of the maps is in the changelog | g9c3-P | fv_emit_gate_changelog.py, trust/ | Y1 |
| (ix-teeth) every Y1 check on its plants | t9 | fv_emit_gate_y1_teeth.py, fv_emit_y1_teeth/ | Y1 |
| (x) deposit lane decoder (Pool), self-test and planted emission | g10-pool | fv_emit_gate_deposit_decoder.py (unchanged), fv_emit_gate_x_deposit.sh | F3; wrapper Y1 |
| (xi) borrow confinement, both programs, planted emission on the Pool | g11-P | fv_emit_gate_borrow.py | Y1 (O-BORROW) |
| (driver) every expected gate line present | end | fv_emit_job.sh | Y1 |

The driver also runs the tables, the shared-function comparison, bodycmp, consteval and the manifest, as in X7.

## 2. Every change accounted for

- **`W/x7/bin` and the repo `host/`:** `W/x7/bin` is an exact subset of `evidence/aspis-extraction-20261112/host/` on
  future-version. Every file it holds is identical there.
- **`DIFF-x7bin-to-r2f.txt`:** the full diff from `W/x7/bin` to R2F's scripts. `CHANGES.tsv` lists every changed file
  with what changed.
- **`DIFF-r2f-to-final.txt`:** the full diff from R2F's scripts to this directory: Y3's patches, Y1's and F3's additions,
  and the output-root parameter.

RESULTS-PLACEHOLDER
