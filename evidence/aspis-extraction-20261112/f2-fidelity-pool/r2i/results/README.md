# F2R machine artifacts

Status: target not yet established

`outputs.sha256` verifies the host collection snapshot. `receipts/F2R-collect-1`,
`host-attempts.tsv`, and this index were added after that snapshot. The lane
root README explains the outcomes and limits. `standin_build.attempt1.sh` is
reconstructed from the retained successor by removing its added PATH export;
the missing-PATH failure is recorded in the original receipt.

The preliminary adversarial fixtures used byte 100; final comparisons are
under `adversarial-v2/`. `return.bin` is public verifier output, not a key.
