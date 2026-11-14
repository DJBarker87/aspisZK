# Candidate head 0e08c52c3ca (rounds 2a to 2e): gate against the frozen gate

Status: target not yet established. A record of tests and measurements; nothing in it is a proof.

## What was gated

Commit 0e08c52c3cae9d36492460f6e6586d86fab358dd, the head of `aspis-next` on 14 November 2026. Since the
merged gate of `../d78cbfaa403/` it adds:
- 4dceeaab48e (round 2d, Pool): each handler checks the byte range of every account write before its
  first write;
- 4e8dec876c7 (round 2e): the verifier's trace recorder compiled under its own feature `trace`;
- 0e08c52c3ca: the worst-case compute tool (`tools/r1-cost-probe`, `one_tx_worst`) and the two record
  examples that call `trace::take` enable `trace`.

The gate of 4e8dec876c7 (host attempt NX6-gate) failed only at the worst-case tool's build: E0425,
`trace::take` not found, because 2e had moved it behind `trace`. Every other step of NX6 passed, as here.
0e08c52c3ca fixes the tool and changes no program source.

Host tree `src-nx7`: archive sha256 9effe4ee9c00f202a118a05e96474d276863b3fca6c0e557e25295d00a1538c0; files
sha256 a21a1d50bf5adcba9b1132b995b4c134c05cab89512169b3a8584e2baa02ef49.

Built programs (attempt NX7-builds, exit 0, 1:21.05, scope memory peak 1,441,415,168 bytes): verifier
33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea and Pool
6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a, byte-identical to those of 4dceeaab48e and
4e8dec876c7.

Script: `../../host/fv_round_checks.sh` with the intended-removals list of record (attempt NX7-gate, exit 0,
wall 42:03.85, scope memory peak 3,824,091,136 bytes). Comparison base: the frozen gate `frz/c1` (commit
3d700effcab). Step list: `steps.txt`; its last line reads "status: PASSED". Output hashes: `files.sha256`.

## Results

| Check | Result |
|---|---|
| Verifier crate unit tests (deployed settings with the prover) | 62 pass |
| Core crate tests | 286 pass, 2 ignored |
| Statement crate tests | 287 pass |
| Client configuration (`r1p-check`), prover and simulation tests | 15 pass |
| Program crate tests, deployed settings | 93 tests: the 25 failing tests of the frozen tree and no other; no base test changes outcome; the two absent tests are exactly the intended removals; 6 new tests pass |
| Program crate tests, two-transaction settings | 95 tests, 0 failing; the two intended removals pass here |
| Pool crate tests | 88 pass |
| Integration tests (nine files) | pass |
| Recorded payments, deployed Pool | settle; replay conditions hold. The frozen-Pool and round-Pool replays exit 1 by design, as at the freeze: their two-transaction control is not the recorded Pool |
| Redirect attempts, deployed, frozen and round Pool | every redirect rejected with nothing changed |
| Mutant campaign, 156,704 corrupted copies of the two recorded proofs | observed run byte-identical to the frozen gate's (156,706 lines); deployed verdicts identical; no nonzero mark |
| Worst-case runs, seven constructed payments, four variants each | proof hashes, post-state hashes and the result of every variant equal the frozen gate's (`frz/c1/cmb3.json`), with the frozen Pool and with the round Pool. The one error, `ProgramFailedToComplete`, is the intended variant run with the compute limit one unit below the measured need, as in the frozen gate |

## Compute

Whole transaction, LiteSVM 0.16.0, Agave 4.2.1. The change from the merged gate `../d78cbfaa403/` is round
2d's range checks; the verifier is unchanged.

Recorded devnet payments:

| Payment | Programs | Frozen | d78cbfaa403 | 0e08c52c3ca | Change from frozen |
|---|---|---|---|---|---:|
| Transfer | round verifier, deployed Pool | 1,281,351 | 1,282,585 | 1,282,585 | +1,234 |
| Withdrawal | round verifier, deployed Pool | 1,287,871 | 1,289,105 | 1,289,105 | +1,234 |
| Transfer | round verifier, frozen Pool | 1,232,920 | 1,234,154 | 1,234,154 | +1,234 |
| Withdrawal | round verifier, frozen Pool | 1,239,440 | 1,240,674 | 1,240,674 | +1,234 |
| Transfer | round verifier, round Pool | 1,232,920 | 1,232,749 | 1,232,910 | -10 |
| Withdrawal | round verifier, round Pool | 1,239,440 | 1,240,811 | 1,240,964 | +1,524 |

Constructed payments, round verifier and round Pool (no marker pre-funding / one-lamport marker):

| Scenario | Frozen | d78cbfaa403 | 0e08c52c3ca | Change from frozen |
|---|---|---|---|---:|
| Withdrawal at page rollover, heaviest proof | 1,258,313 / 1,262,410 | 1,259,510 / 1,263,609 | 1,259,642 / 1,263,741 | +1,331 |
| Withdrawal at page rollover, another proof | 1,247,425 / 1,251,522 | 1,248,622 / 1,252,721 | 1,248,754 / 1,252,853 | +1,331 |
| Withdrawal, nearly full page | 1,249,528 / 1,253,625 | 1,250,847 / 1,254,946 | 1,251,000 / 1,255,099 | +1,474 |
| Withdrawal, young page | 1,239,175 / 1,243,272 | 1,240,535 / 1,244,634 | 1,240,688 / 1,244,787 | +1,515 |
| Withdrawal at genesis | 1,242,797 / 1,246,894 | 1,244,090 / 1,248,189 | 1,244,202 / 1,248,301 | +1,407 |
| Transfer at page rollover | 1,239,849 / 1,243,946 | 1,239,509 / 1,243,608 | 1,239,649 / 1,243,748 | -198 |
| Transfer, young page | 1,233,894 / 1,237,991 | 1,233,712 / 1,237,811 | 1,233,873 / 1,237,972 | -19 |

Round 2d adds 112 to 161 compute units per payment. Heaviest measured: 1,263,741 (frozen 1,262,410), +0.105
percent, inside the round limit of 1 percent; cumulative over rounds 2a to 2e, +0.105 percent, under the 2
percent that would need the owner. With the allowance of WORST-CASE-COMPUTE.md (10,697): 1,274,438, leaving
125,562 under 1,400,000. The verifier part (+1,178 to +1,242 per payment) is the `expand_values` range check the
owner approved on 12 November 2026.

## Not covered here

- The emission of this commit and gates i to x: Stream C runs X7's driver on it; lanes Y1 to Y3 build and
  run gates ix, x and the write-order check; see ASPIS-PIN-READINESS.md.
- The fidelity run (lanes F1 to F3).
- X8's differential tests, which are not yet on the branch (Stream C, lane 3).
