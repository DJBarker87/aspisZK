# WALLET-4 lead report — 17 November 2026

Status: target not yet established.

Merged the current client pin. **The full fresh-pool E2E did not pass:** its
second Pool checkpoint exceeds the compute ceiling before withdrawal proving.

- Branch: `aspis/wallet-20261117`.
- Merge: `48c29c0c3d120f3e4e8679ad2f645df97e55f91e`.
- Parents: `9b892be64ab8a4e0a4ee648b4ab8c4a6d7e4432a` and current pin
  `dd3a383a63f81e33cd14c9b36a846dd8580a1aa7`.
- No conflict or lock-file adjustment. The incoming 17 paths are the pin's
  prover guard4, behaviour-preserving witness-compiler rewrites and two glue
  files. Wallet source is unchanged. Relative to the pin, the client code
  addition is crates/aspis-wallet; programs, prover and statement match it.
- SOURCE-MANIFEST.json: all 1,245 staged files match the merge, including
  reused path dependencies. Binary and lock hashes: binaries.sha256.

## Executed once on the changed dependency graph

| Attempt | Result | Wall | Peak RSS KiB | Cgroup peak bytes | Swap |
| --- | --- | --- | ---: | ---: | ---: |
| WALLET4-build-03 | exit 0: 52 release unit tests pass, 0 fail, 1 ignored; local example builds | 0:58.47 | 543908 | 875421696 | 0 |
| WALLET4-local-02 | exit 101: checkpoint-1 simulation exceeds CU; withdrawal unexecuted | 12:08.49 | 2331436 | 4873932800 | 0 |

Rust 1.94.1, release, --locked, own source and target, admitted fv_slot scopes.
Build MemoryHigh=MemoryMax=4 GiB; E2E 8 GiB; MemorySwapMax=0. Both successful
build and E2E scope have zero high/max/oom/oom_kill events. Exact commands,
admission, limits, logs and resource records are in receipts/ and ATTEMPTS.md.
Source revision for both is the merge above; #print axioms: not applicable.

WALLET4-build-01 exited 101 in 0.02 s before compilation or tests because the
initial source archive omitted the docs/z4 path dependency. After restoring
those inputs and overlaying both current-pin glue files, build-03 executed
the suite once. No completed unit test was rerun. The initial shell launch
before driver staging failed before any scope; run.log retains it.

## The one fresh pool

No genesis history pages. Independent user OS draws were retained without
lane selection or reroll. The unchanged local example completed:

1. User deposit of 1,000 asset units.
2. Public keeper provisioning and rollover of output lane 7 to page 1.
3. Real current-prover transfer proof, the harness's deliberately compute-starved
   rejected terminal, fresh proof of the SAME request, successful transfer.
   Both funded calls share one payment approval.
4. A public one-unit keeper deposit for the withdrawal output lane.

It then stopped in examples/local.rs:145 during checkpoint sequence 1, at
the call before the withdrawal compilation/prover entry. Simulation reports
InstructionError [1, ProgramFailedToComplete], Pool consuming 1,399,850 of
1,399,850 remaining CU after the compute-budget instruction, total 1,400,000.
The signed checkpoint was retained before simulation and never sent. There is
no withdrawal proof, withdrawal transaction or final result.json. The precise
cause within the checkpoint handler has not been isolated; attribution to the
client pin change is unestablished. No replay, second pool, altered sampler,
raised compute cap or new diagnostics were run on these unchanged bytes.

425 transactions finalized: 424 successes and the deliberate rejected terminal.
All signatures, signed-byte SHA-256 hashes and slots: TRANSACTIONS.json.
Key operations: TRANSACTIONS.md; raw signed bytes/finalized metadata: public/.

| Operation | Signed bytes SHA-256 |
| --- | --- |
| Deposit | `8e7d1230da2185fdcf2d57114e18bfdc7762605aca5c1fb123e12e2c18644f36` |
| Keeper rollover | `d453c8e9bd28d51dd64d8ad8947b8aec91713df43eba262df6276d3556d72130` |
| Successful transfer | `2b8c6c05b75cd9c60bb95c240f6c5185376858b32a21f1ceea48922294cb0180` |
| Checkpoint-1, simulated and UNSENT | `f2daf11be87e1948b27049795abb5d077a92c6677d6766fdd76a736e8774b60f` |

The failed/successful transfer request hashes both equal
`60c9f60d23354dfd6ea62d810476337e856666f676d3da1cd5b5184d8e3840fd`.
Last finalized token metadata shows source 743, vault 1,257, destination 0;
TOKEN-BALANCES.json retains account/slot/signature provenance. These are
intermediate balances, not a successful withdrawal result.

Refund destination: `4orUXNnWLLUt7Aa2Wmiwgga3KWFbFYxpFcQRR595bAHY`.
REFUNDS.json transcribes finalized positive-to-zero proof/base balances and
refund signatures for both funded publication calls. The final verifier-buffer
refund was not reached. ALL keys, notes, ledger, external anchor, genesis
accounts and validator ledger remain retained under W/wallet-4/local-01.
No wallet/account key was deleted, burned, unlinked or cleaned up. The failed
run's live authority and recoverable rent remain retained for reconciliation.

## Cited rather than rerun

- **G-SIZE:** WALLET-3 SIZE.md, SIZE-CHECK.json, size/size-result.json and
  WALLET3-size-34: ten alternating pairs, maximum wallet overhead +0.5571%
  (+0.557% rounded). Wallet overhead bytes unchanged; no G-SIZE rerun.
- **Guard4 timing:** privacy lead's evidence revision
  `27bf88bea229459196b5c5b2568d53c96faef42b` on
  codex/pv-aspis-cand2-20261117; evidence/pv-guard4-20261117/REPORT.md,
  core-timing-summary.json and core-timing-launch.json, plus CAND2 REPORT.md.
  Actual CoreCheck host sample: median +0.8273% (+0.83% rounded), maximum
  +1.3627%; 100 attempts. Cited summary copied with its source in REVISION.json.
  No new timing run, laptop measurement or combined-overhead claim.
- **Unchanged plants:** WALLET-1, WALLET-2 and WALLET-3 CONFORMANCE.md and their
  named receipts, including WALLET-3 plants-13/plants-18. No mutation suite
  was rerun. The rejected-terminal/re-proof step above belongs to the one
  existing E2E harness; it was not a separate planted-source campaign.
- **On-chain gates:** WALLET-3 REPORT.md/WALLET3-loaded-17; CAND2 G2/G3 and the
  lead's (a)(b)(c) in ASPIS-PIN-RECORD at future-version
  `d75e86dcfb600d1e760ad9e6d342581721b5bd6d`. No programs change, SBF build,
  mutation audit, emission, Lean replay or axioms audit. Startup authenticated
  the four reused deployable ELFs against the pin's recorded hashes.
- **Prover/statement gates:** CAND2 REPORT.md and its exact-source receipts;
  no separate prover or statement suite, seed-proof comparison or extraction.

Out of scope: keeper redemption dust (lead taking it to privacy lead/owner),
`broadcast_supported()`, production UI and keychain. Existing E2 assumptions
and all WALLET-1 to 3 qualifications stand. Redirect resistance of observed
proofs remains not established.

Next step is lead disposition of the retained checkpoint-1 CU failure. This
lane supplies no complete current-pin deposit-to-withdrawal PASS. The merge
and test evidence are reviewable; no unchanged gate was retried after failure.
