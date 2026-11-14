# aspis-next a2e8a2a9e20 (X8 differential tests): gate against the frozen gate

Status: target not yet established. A record of tests and measurements; nothing in it is a proof.

Commit a2e8a2a9e20205f5d1683fa2295abaf657c4b8d6: 0e08c52c3ca plus X8's sixteen differential tests (cfg(test) modules
appended at the end of ten files; review and record in `../../sc-x8tests-20261114/`). Host tree src-nx8 (archive sha256
9ed5d82ce9eab4abcf8fa527f31ef0f6f891697701ad4c0237877470ce01a4ba, files sha256
8e8b1b94cc50c26f81c95efbafd7d471705a160447d6d3ceb95cde6b17c1e556).

Builds (NX8-builds, exit 0, 5:24.84): verifier 33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea, Pool
6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a, identical to 0e08c52c3ca.

Gate (NX8-gate, `../../host/fv_round_checks.sh` as before the trace-feature change, exit 0, wall 47:45.22, scope memory
peak 4113117184 bytes): "status: PASSED" (`steps.txt`). Every check as at 0e08c52c3ca (`../0e08c52c3ca/`), with the new tests
counted: verifier crate 69, core 287 (2 ignored), statement 295, client configuration 15, program tests unchanged
(deployed 93 with the frozen 25 failing and the two intended removals; two-transaction 95, 0 failing), Pool 88,
integration 9. Mutant campaign byte-identical to the frozen gate's. Worst-case runs: proofs, post-states and the result
of every variant equal the frozen gate's; compute identical to 0e08c52c3ca in every run (heaviest 1,263,741);
replays 1,232,910 (transfer) and 1,240,964 (withdrawal) with the round Pool.
