# Aspis: what must hold before the pin

Status: target not yet established. A checklist of the extraction work that precedes the pin, under
ASPIS-PIN-RULES.md and the owner's direction of 12 November that everything required is extracted, for
soundness and for privacy, before proof work starts. Nothing here is a proof.

Candidate: branch `aspis-next`, head `0e08c52c3ca` (14 November). Its built programs: verifier
33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea, Pool
6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a (both differ from the deployed devnet
programs of the freeze 3d700effcab; see "After the pin").

Owners: zk-73 one-transaction lead, zk-11 soundness lead, zk-72 privacy lead, zk-db Stream C.

## Behaviour of the candidate (rewrite rounds 2a to 2e)

| Item | Owner | State on 14 November |
|---|---|---|
| Round gate (`fv_round_checks.sh`) on the head | zk-73 | NX6 on 4e8dec876c7: everything passed except the worst-case tool's build (it called `trace::take`, which 2e put behind the `trace` feature). Fixed in 0e08c52c3ca; NX7 on 0e08c52c3ca running |
| Differential tests for every rewritten function (X8) | zk-db (lane 3) | 16 or 17 tests pass on 4dceeaab48e, ELFs identical with and without; to be applied to the head |
| Privacy harness (300 cases) | zk-72 | 300/300 identical on 8ba85f1946b and 4e8dec876c7 |
| Compute of the rounds | zk-73 | heaviest 1,263,609 (+0.09 %) at d78cbfaa403; the head's worst case comes from NX7 |

## Emission of the two on-chain programs (ASPIS-PIN-RULES section 3)

| Gate | Owner | State |
|---|---|---|
| i to viii (one scripted run per program, exit 0, zero native errors, no Aspis bodiless declaration, completeness, boundary grammar and route, target_os, stack) | zk-db (lane 2: X7's driver on the head) | pass at d78cbfaa403; at 4dceeaab48e all pass except v |
| v Pool write order | zk-73 (agent Y3) | fails at 4dceeaab48e against X2c's reference text; being explained, not loosened |
| iii', iv' type-based write-loss gates | zk-db (lane 2) | written and tested on the privacy control crate; to run on the programs after mapping the five shapes |
| ix no dropped back function | zk-73 (agent Y1) | being built |
| x library writes tested positively | zk-73 (agent Y2) | being built |
| Fidelity run, verifier: recorded payments and mutants through the emitted Lean | zk-73 (agent F1) | never done before; in progress |
| Fidelity run, Pool: recorded transactions and post-states through the emitted Lean | zk-73 (agent F2) | never done before; in progress |
| Fidelity run, digests of the host build against the Solana build | zk-73 (agent F3) | never done before; in progress |

## Emission of the client prover

| Item | Owner | State |
|---|---|---|
| Whole-client emission at `r1p-check`, zero edits | zk-72 | hash-function branch rebased on 4e8dec876c7 (p2-rb3); remaining failures being rewritten in client-only lanes |
| No failing client declaration is on-chain-reached | zk-72 | measured join on the rebased hash-function head: zero; round-2 branch join pending; 55 failing declarations share a source file with a table function, under the rule "no table function edited, all ELFs identical" |
| Gates iii', iv', ix, x on the client emission | zk-72 with the scripts of the lanes above | pending the scripts |

## Trust inventory and library

| Item | Owner | State |
|---|---|---|
| Verifier externals mapped to rows | zk-11 | done against the native-library emission |
| Pool externals mapped to rows (69) | zk-11 | mapped (research 243c1e863e4); new rows in accepted classes go to the owner; two named uses answered |
| Client externals and untranslated shells (one list for the owner) | zk-72 | in preparation |
| Library port to Lean 4.36.0-rc2 and the two model theorems recompiled, statements compared | zk-11 | 993 of 1,392 modules at X6b-p11; failing modules fixed by proof changes only; next pass running |
| Refinement work list: per emitted function, the model definition it must refine | zk-11 | being drafted (planning only, no proofs) |

## The pin

When every row above is done, the lead writes the pin record: the commit; the ELF hashes; the emission
hashes and tool versions; the gate outputs; the fidelity results; and the trust inventory version. The
owner's condition for starting proofs on the verifier ("if the prover could still mean a rewrite of
on-chain then let's wait") is met when the client emission is complete with no on-chain-reached failure.

## After the pin

The pinned programs are not the ones deployed on devnet at the freeze. A theorem about the pinned
emission connects to deployed artifacts only after the pinned ELFs are deployed and the devnet run is
repeated. That deployment is the owner's decision. Mainnet is not approved.
