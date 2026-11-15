# Y3 handoff: cross-program calls as path steps (WIP, stopped by the lead on 15 November)

Status: target not yet established. Work in progress; nothing here is proved, and nothing in this task has run on the
host. The README's section 10.5 ("not done") predates this work. Section 10.6 of the README should be written once the
host run below has been done.

## Design as implemented (section 10.5)

- Frozen side (`y3_frozen_writes.py`). Each handler is walked from its start. Statements before the first mutable
  borrow are read only for the calls they make. A call of a function that makes calls is summarised: its completing
  paths are interpreted, then System calls on one target are grouped into one step, `CREATE <account> payer= size=
  owner=` (fields merged over all alternatives). Every other call is one step, `CALL program= data0= writes=[..]`,
  read from the Instruction literal: in the function itself, or in the producer of `X.instruction`. Accounts are
  resolved through the producer's `let [..] = exact_five_accounts(accounts)?` and the call-site slice. The deposit's
  `let (mode, token_start, ..) = if ..` is one path per branch. `if .. { return Ok(..) }` forks. `verify` is bound to
  the function the root passes. Initialize gives 1,024 paths, checkpoint 2, deposit 5, settlement 12. Each creation's
  realised runs are recorded (`create_runs`).
- Emission side (`fv_emit_writeseq.py`). A runtime call is a call event: `<X>Inst.<m>` with m one of invoke,
  invoke_signed, or R2F's five copy methods. A definition that makes calls (`may_cpi`, through emitted trait instances
  too) is summarised: its results are grouped by (call items, outcome, constraints rooted in its arguments, excluding
  terms that mention a runtime call). The caller continues once per group, with the outcome constrained. Instructions
  are resolved by forcing their producers with recording off. The System builders map positionally, as on the frozen
  side. Records give program, writable metas and the first data byte, with list, vec, subslice and clone semantics.
- Gate (`fv_emit_gate_writeorder_seq.py`):
  - c1 to c3 compare steps (calls and writes) in order, from the compact reference (`keys` and `paths`).
  - c5 compares each CREATE's realised runs with the frozen alternatives; runs of calls that ended in an error must
    be prefixes.
  - Error exits (c2) must be prefixes of the reference of their label; a path with no label must, for every label, be
    a prefix of some sequence of that label. Error paths are reported, not compared as completing paths. So the
    held-borrow cases (a write, then a borrow failure) can only appear as prefixes, never as completing sequences.

## Files (this directory)

- `y3_frozen_writes.py`, `y3_frozen_cfg_{pool,verifier}.json`: the derivation, now with calls.
- `reference/reference-frozen-{pool,verifier}-calls-3d700effcab.{json,txt}`: the call-step references (local Mac
  derivation from a git archive of 3d700effcab).
- `fv_emit_writeseq.py`, `fv_emit_gate_writeorder_seq.py`: the extractor and the gate, with calls.
- `y3_plant.py`: the new set `pool-final` holds CI, CC, CD, CS (each handler's write stage moved before its
  call-making stage) and NC (a rename control), on the final head's Pool emission.
- `patches/g5-calls-on-g5.patch`: on top of `g5-pool-on-r2f.patch` then `g5-verifier-on-r2f.patch` (`patch -p1` in a
  copy of `W/r2f/x7/bin`). It updates the two scripts and replaces the two reference files with the call-step ones.
  Checked locally: the three patches apply in order.
- `y3_host_runs3.sh`: the host run of all of this (written, NOT run; it expects its inputs in `W/y3/bin3`).
- `results/local-calls/`: Mac runs on hash-copies of lane F3's final-head emission (`inputs.sha256`).

## What has run (Mac only; no host attempt for this task)

- Final head 80a44547ef4 (Pool `Funs.lean` 0d92e6ef…, verifier 69cebbeb…), gate with calls: Pool and verifier both
  pass (exit 0).
  - c1 equal for every handler: initialize 1,024 paths, checkpoint 2, deposit 5, settlement 12.
  - c2: every error exit is a prefix.
  - c3: the entry passes (30,183 paths).
  - c5: the 14 creations have the frozen alternatives exactly.
  - 42 paths removed by forcing: a deposit page-write variant that contradicts the mode already fixed (infeasible).
  - Wall time 47 s, peak 239 MB.
- Plants CC, CD, CI and CS each fail exactly their own handler (c1 DIFFER); NC passes.
- Earlier attempts `Y3-gates-1`, `Y3-head-1` and `Y3-r2f-1` (all exit 0) are the data-write rounds, reported earlier.

## Next steps, in order

1. Copy to `W/y3/bin3`: `y3_frozen_writes.py`, both cfgs, both `*-calls-*.json` references, `y3_plant.py`, all three
   patches and `y3_host_runs3.sh`. Launch one scope: `FV_CAP_G=2 bash W/fv_slot.sh Y3-calls-1 3600 bash
   W/y3/bin3/y3_host_runs3.sh calls1`, with a background waiter. Expect about 20 minutes.
2. Check `exits.tsv` and `summary.txt`:
   - the references re-derived on the host are equal;
   - g5 passes for both programs on final-80a44547ef4 and r2f-43f80fd9d67;
   - on 4dceeaab48e, d78cbfaa403 and the head 0e08c52c3ca it has not been run with calls. Report any difference with
     its path before deciding.
   - the plants fire as listed.
3. Copy `W/y3/runs/calls1` (no `.lean`) to `results/host-calls1/`. Write README section 10.7 (design, results,
   limits). Commit and push.
4. Send the lead the commit, `W/y3/r2f-bin-calls` and the plant list.

## Open questions for the lead

- Run plants M1 to M5 and V1 to V5 only on 4dceeaab48e (as now), or also rebase them on the final head's text?
- Amounts of a call (rent-based lamports, deficit, token amount) are not compared; only sizes and owners are, where
  they are static. Is that enough for "the static amount/size expression where there is one"?
- The verifier call is compared by program (`selected_verifier`), first data byte (`request_bytes`) and writable
  accounts (none), not by its full account list.
