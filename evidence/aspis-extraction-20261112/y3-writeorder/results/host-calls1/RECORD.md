# Y3 continuation host call-step record

Status: target not yet established. Tool record, nothing proved.

Attempt: `Y3C-calls-1` (only attempt).
Command: `FV_CAP_G=2 bash W/fv_slot.sh Y3C-calls-1 3600 bash W/y3/bin3/y3_host_runs3.sh calls1`.
Host: `dombarker@100.108.41.90`; W is `~/project-offloads/future-version-20261111`.
Started with nohup in a separate SSH call. One local waiter polled at 60-second intervals; one transient SSH reset
was handled by a single 60-second nc loop, after which the same attempt continued. No host process was stopped.

Receipt: exit 0, wall 45:40.70, peak RSS 313,904 kB, cgroup peak 382,369,792 bytes, swaps 0, memory events all zero.
Limits: MemoryMax 2 GiB, MemoryHigh 1536 MiB, MemorySwapMax 0. See `receipt/` for raw receipts and launch log.
The overall exit reports collection completion; individual check exits, including expected plant failures, are in
`exits.tsv`. Input hashes, including raw Lean inputs, staged tools/configs/references and patched driver, are in
`inputs.sha256`. Frozen-source baseline: `3d700effcab`; implementation handoff: `703dd6f02df`.

Both host-derived references equal the committed references apart from source labels. All five requested emissions
pass the sequence gate for both programs; X2c c9 Pool also passes. All four call plants are detected in their own
handler at c1; NC passes. M1-M5 and V1-V5 are detected; N1 and NV1 pass. CI's entry traversal additionally stops at
the unchanged 50,000-path limit. Old text-form Pool failures remain under `info/` as informational reports.

No .lean files were copied. The host runner removed only its own generated mutant .lean copies after the checks;
the plant patches and hashes remain. No source, gate or reference was changed to obtain a pass. No compilation,
emission, dynamic fixtures, proof work, deployment or key cleanup was performed. Static call amounts, full verifier
account lists and written data bytes are outside this comparison; README section 10.7 records the accepted limits.

Reproduce the local report audit from the lane directory:
`python3 y3_audit_calls.py results/host-calls1`.
Audit assertions passed, producing `audit.tsv`. This does not prove the gate or translation correct.

Driver copy for the lead: `W/y3/r2f-bin-calls`.
