# aspis-next cfcb11d3f2a: the verifier trace record confined to the binaries that read it

Status: target not yet established. A tool record; nothing in it is a proof.

Commit cfcb11d3f2a752bddd83d28fc5c0fe77f2b52d8d on `aspis-next` (parent a2e8a2a9e20). Raised by Stream C's review of
round 2e (`../../sc-r2ereview-20261114/`) and confirmed by the privacy lead. After 0e08c52c3ca the tool crate
`tools/r1-cost-probe` enabled `trace` on its dependency unconditionally, so every tool binary, the client build of
`devnet_spend` included, compiled the writing branch of `trace::value`, while the translated client configuration
(`aspis-r1-cost-probe` with `r1p-check` alone; ASPIS-PIN-RULES rule 1) compiles the empty branch.

Change: the crate's `trace` implies `prover` (it uses `std::thread_local!`, so `trace` alone now compiles); the tool
crate's dependency is back to `["prover"]`; the tool has its own feature `trace`, required by `one_tx_worst` (the only
tool binary that calls `trace::take`); the round gate builds `one_tx_worst` with `--features trace`
(`../../host/fv_round_checks.sh`).

Host check `nx9-trace-check.sh` (attempt NX9-trace, exit 0, wall 10:45.07, peak RSS 650,156 kB; output
`nx9-trace-check.out`), tree src-nx9 (archive sha256 e37a04a55eac89561a1e96b95084df4e83920dd65c15306f995928dde950fbd9):

| Check | Result |
|---|---|
| Verifier and Pool ELFs | 33d66a28… and 6302e355…, identical to a2e8a2a9e20 |
| `devnet_spend` built `--features r1p-check`: symbols `trace::VALUES` / `trace::take` | 0 / 0 (control, the same build at a2e8a2a9e20: 1 / 0) |
| `one_tx_worst` without `--features trace` | refused (exit 101, "requires the features") |
| `one_tx_worst` with `--features trace` | builds (exit 0) |
| `cargo check -p aspis-r1-cost-probe --no-default-features --features trace` | exit 0 |

The full round gate on this commit is not run separately: the change moves no program byte and no library code;
the next gate runs on the head after round 2f.
