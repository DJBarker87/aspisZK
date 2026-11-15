# Aspis: what must hold before the pin

Status: target not yet established. A checklist of the extraction work that precedes the pin, under
ASPIS-PIN-RULES.md and the owner's direction of 12 November that everything required is extracted, for
soundness and for privacy, before proof work starts. Nothing here is a proof.

Candidate: branch `aspis-next`, head `cfcb11d3f2a` (15 November: 0e08c52c3ca, X8's differential tests (test code only), and the trace record confined to the binaries that read it (manifests only; `rounds/cfcb11d3f2a/`)). Round 2f (Pool reads after cross-program calls) is to land on it. Its built programs: verifier
33d66a28424051e56a2d33dadc5f29c717abbc5ff81e6023ada1987dd9d628ea, Pool
6302e3550929733736a07d035084438eb5dbf3397d856bb3a20613a938f7a83a (both differ from the deployed devnet
programs of the freeze 3d700effcab; see "After the pin").

Owners: zk-73 one-transaction lead, zk-11 soundness lead, zk-72 privacy lead, zk-db Stream C.

## Behaviour of the candidate (rewrite rounds 2a to 2e)

| Item | Owner | State on 14 November |
|---|---|---|
| Round gate (`fv_round_checks.sh`) on the head | zk-73 | PASSED on 0e08c52c3ca (NX7, record `evidence/aspis-extraction-20261112/rounds/0e08c52c3ca/`): every check as at d78cbfaa403; worst-case proofs, post-states and variant results equal the frozen gate's. PASSED again on a2e8a2a9e20 with X8's tests (NX8, `rounds/a2e8a2a9e20/`), compute identical. cfcb11d3f2a moves no program byte (`rounds/cfcb11d3f2a/`). Next gate on the head after round 2f |
| Differential tests for every rewritten function (X8) | zk-db (lane 3) | done: 16 tests (the earlier 17 was a miscount) on aspis-next a2e8a2a9e20 after the lead's review; all pass; suites and outcome lists unchanged; ELFs identical with and without (`evidence/aspis-extraction-20261112/sc-x8tests-20261114/`) |
| Next on-chain round after 2f (batch): `CM31::from_le_bytes` and `QM31::from_le_bytes` with `match` in place of `?` on an Option (removes the std externals `Option::branch` and `FromResidual::from_residual` from the verifier and the client; no row found for `from_residual`); `QueryScan::scan` as a counted loop only if the client emission still needs it; the comment batch below; the deposit compute fix if F3's accounting supports it | zk-73 (agent R2H) | started 15 November as round 2h, branch `aspis/r2h-shared-20261115` from cfcb11d3f2a, files disjoint from 2f and 2g: commit 1 the two from_le_bytes, the three `CodeField::try_inv` impls of r0/scalar.rs (same `?` on Option; taken here so aspis-core moves once) and the comment batch, expected byte-identical ELFs; commit 2 `QueryScan::scan` as a counted loop (the privacy lead confirmed on 15 November that it is the last user, with the statement lane's rewrite, of the failing `core::array::iter::IntoIter` Iterator instance in the client emission), round gate with compute if the verifier ELF changes. The deposit compute fix is round 2g |
| Comments that misdescribe deployed code (Stream C's review via zk-11): the aspis-statement `pool-v1-pair-forest-*-audit` features called "Audit-only" though the deployed `aspis` build enables all nine through `optimized-terminal`; the `optimized-terminal` comment calling the protocol "isolated R1" and unproved; `KbyKDot` labelled "FUTURE-VERSION EXPERIMENT" though the deployed path uses it | zk-73 | to batch with the round after 2f, comment text only, line counts kept (panic locations are in the ELF) |
| Independent review of every rewrite round (2a to 2e) by reading and standalone tests | zk-db | done (`evidence/aspis-extraction-20261112/sc-r2[a-e]review-20261114/`): no input found whose on-chain outcome changes in any round; findings acted on (shift-cast table completed, reads after calls added to 2f, write-order reference to include calls, trace confined to the binaries that read it); 2b's only non-equivalence is the failure code of a transaction that rejects either way, with the heap exhausted. Test gaps: verifier side being filled (Stream C), Pool side after 2f |
| Privacy harness (300 cases) | zk-72 | 300/300 identical on 8ba85f1946b and 4e8dec876c7 |
| Compute of the rounds | zk-73 | heaviest 1,263,741 at 0e08c52c3ca (frozen 1,262,410; +0.105 % cumulative); round 2d's range checks add 112 to 161 per payment; 125,562 under 1,400,000 with the allowance |

## Emission of the two on-chain programs (ASPIS-PIN-RULES section 3)

| Gate | Owner | State |
|---|---|---|
| i to viii (one scripted run per program, exit 0, zero native errors, no Aspis bodiless declaration, completeness, boundary grammar and route, target_os, stack) | zk-db (lane 2: X7's driver on the head) | pass at d78cbfaa403; at 4dceeaab48e all pass except v |
| v Pool write order | zk-73 (agent Y3) | explained: round 2d moved code and renamed locals; the per-handler, per-path (account, range) write sequences equal the frozen ones (from the frozen source by script, from the 2d diff, and through every call of the emitted Lean). Replaced by a sequence gate with a reference derived from the frozen source alone (`evidence/aspis-extraction-20261112/y3-writeorder/`): passes at d78cbfaa403, 4dceeaab48e and the head; fires on five planted violations, two of which the old text gate missed; read-after-write and single-route checks pass. Verifier reference and driver patch in progress |
| iii', iv' type-based write-loss gates | zk-db (lane 2) | written and tested on the privacy control crate; to run on the programs after mapping the five shapes |
| ix no dropped back function | zk-73 (agent Y1) | PASS for both programs at d78cbfaa403, 4dceeaab48e and the head with zero hits (rule B exact from the LLBC parameter types; the Lean metaprogram cross-check agrees). Iterator-walk rules E1 to E3 (from the privacy lead's shapes; eight plants, all fire): E1 and E3 zero on-chain; E2 exempts by signature exactly the 19 read-guard derefs; Pool passes, verifier passes provisionally on one TryFrom keep pending Y2's positive run. Trust coverage: rules C and D and check C2 (every external function and type names a trust row) pass for both programs against research 0ab843154e4; against the old r2 map C2 finds the three rows it lacked. Driver patch ready |
| x library writes tested positively | zk-73 (agent Y2) | being built |
| Fidelity run, verifier: recorded payments and mutants through the emitted Lean | zk-73 (agent F1) | CLEAN (`evidence/aspis-extraction-20261112/f1-fidelity-verifier/`): with all 50 externals executable and tested against the Rust, the emitted Lean, the host Rust and the deployed devnet program agree on all 9 verifier calls of the 12 November run (2 accepts, identical 792-byte return data; 4 settlement rejections; the redirect; 2 closes, same writes in the same order) and on 326 verify-level inputs covering every verdict; every digest call and the step values byte-identical on 14 inputs. The emission at the head is byte-identical to the one run. Limits listed in the record (allocator failure and duplicate accounts not modelled) |
| Fidelity run, Pool: recorded transactions and post-states through the emitted Lean | zk-73 (agent F2) | on 4dceeaab48e it FAILED (reads after cross-program calls stale). On round 2f (17ac974ab2e): CLEAN on 301 fixtures: the 34 recorded and constructed (all four handlers, both recorded settlements, creation variants, rejections) plus 267 generated (settlements at genesis and rollover with the marker absent, one-lamport and full-rent, from the worst-case tool; 256 deposits through genesis, same page and rollover, then the checkpoint, from F3's sequence). Result, every account's post-state, return data and the Pool's calls identical to the 2f ELF. Open: a rejection after a former write point (only a Token multisig source reaches one; multisig not modelled), a precreated marker, stack height other than 1. To rerun on the 2f fix commit, the run that counts |
| Round 2f: Pool reads after cross-program calls through a one-call copy-out boundary (fourth boundary form) | zk-73 (agent R2F) | 17ac974ab2e built and gated (record `r2f-cpi-read/`) but NOT accepted: Stream C's independent review (`sc-r2freview-20261115/`) found two behaviour changes: (1) the full data of two attacker-chosen registry accounts copied before their owner check, so a large account aborts on the 32 KiB heap where the frozen program returns its registry error; (2) the payer's full data copied and discarded, so a large-data payer with a prefunded marker aborts where the frozen program accepts. Fix commit in progress: post-call reads left in place where the runtime clause makes them non-stale (reason printed per read), no allocation before the guarding check, no payer copy, frozen error order including CPI errors, heap high-water per handler, MockCpi refreshing only writable non-executable accounts, accepted settlement and rollover deposit in LiteSVM, panic comparison, the cheap open test gaps. Trust rows for the three boundaries added (research) |
| Round 2g: deposit's repeated stored-root validation removed (on top of 2f; no verifier-reached function changed) | zk-73 (agent F3) | built at 568e34ed9c3 on the 2f fix 093bd37aef4 (record `r2g-deposit/`): check A kept as the single instance, D kept; verifier ELF 33d66a28 and its emission unchanged; differential tests (64 decoded lanes equal; of 1,200 corrupted lanes the decoder rejects exactly the 950 the frozen append rejects); against the base Pool byte-identical apart from compute over 15 runs, the 258-step sequence, the settlements and R2F's 24 LiteSVM cases; every deposit under 1,400,000 (worst 1,351,159 at page rollover, base 255 of 256 over); heap high-water at rollover 13,022 of 32,768 bytes, initialize 23,831; round gate PASSED. X7 driver failures (vi), (viii'), (v) identical to the base's, so R2F's. Independent review (lane V2G, `v2g-review/`): no input found whose outcome differs except through compute (2,258 handler-level inputs, field by field, deployed features, release and debug; test fires on three plants). Follow-ups decided by the lead, for the rebase: (1) check A is now the deposit's only stored-root check, kept only by the choice of decoder: add a handler-level test that a deposit into a lane whose stored root disagrees with its frontier is rejected with the frozen error (fires if A is skipped) and a round-gate step that the emitted deposit path reaches the validating decoder before the append; (2) the new method's precondition (a validated tree) in its doc comment, a proof obligation for the refinement. To rebase onto R2F's final commit, then review of the rebase diff only |
| Fidelity run, digests of the host build against the Solana build | zk-73 (agent F3) | verifier done (`evidence/aspis-extraction-20261112/f3-hostsbf/`): 66 runs (the two recorded payments, their negatives, 60 seeded rejected mutants), 19,914 digests (12,344 Merkle parents, 924 leaves, 6,646 transcript) equal in value and order, same decisions and rejection points; a planted host-only fault is caught in every run that reaches it; the deployed-config ELF rebuilt from the instrumented tree is 33d66a28…. Pool tree hashing (deposit, forest checkpoint) in progress |

## Emission of the client prover

| Item | Owner | State |
|---|---|---|
| Whole-client emission at `r1p-check`, zero edits | zk-72 | hash-function branch rebased on 4e8dec876c7 (p2-rb3); remaining failures being rewritten in client-only lanes |
| No failing client declaration is on-chain-reached | zk-72 | both measured joins ZERO: the hash-function branch rebased on 4e8dec876c7 (p2-rb3) and the round-2 branch rebased head 845c86cc6cb (whole-client emission, zero edits): no failing, not-emitted or axiom declaration matches an on-chain-table function (tables 714 + 876 rows). Caveats: the join tool does not read every template entry (the soundness lead's classify.py will be run on the final emission); same-file declarations are being fixed under the rule "all ELFs byte-identical" |
| Gates iii', iv', ix, x on the client emission | zk-72 with the scripts of the lanes above | gate ix on p2-rb3 finds one real write loss, in the timing-record shell (prover.rs:188-192, `CHECK_TIMES` emitted as `sorry`), which is on the owner's shell list; 11 other hits classified as no loss; `Weights::materialize` (`iter_mut().enumerate()`) is a type error and needs a rewrite. To rerun on the final client emission |

## Trust inventory and library

| Item | Owner | State |
|---|---|---|
| Verifier externals mapped to rows | zk-11 | done against the native-library emission |
| Pool externals mapped to rows (69) | zk-11 | done (research 243c1e863e4). New rows, all in accepted classes and reported to the owner, not put to the owner as a decision: RuntimeCpi, SdkInstructionBuilders, SdkAddressDerivation, RuntimeRent, RuntimeStackHeight. Named uses closed (bc32e68ba92): the marker-seed `from_utf8` on the ASCII fact, with the seed's provenance checked through both call sites; MaybeUninit needs no row. RuntimeRent re-keyed to the head and closed (2c4659fdc23); computed minimum balances carried by value, so no floating point enters the proofs; open: the cluster rent parameters at the pin's deployment, for the manifest. RuntimeStackHeight closed with its direction of transfer: acceptance facts transfer, rejection facts at that check do not (201b6551c00). Inventory: research `evidence/pin2-replay-20261111/ASPIS-TRUST-ROWS-20261112.md` |
| Client externals and untranslated shells (one list for the owner) | zk-72 | in preparation |
| Library port to Lean 4.36.0-rc2 and the two model theorems recompiled, statements compared | zk-11 | DONE (pass X6b-p20; research 9ec7f0ca4d6 and 9985186f204, `evidence/pin2-replay-20261111/port-l1/`): all 1,392 carried modules compile against the native 0d21a9ec library with no failure and nothing skipped; the two model theorems depend only on propext, Classical.choice and Quot.sound; their printed statements equal the 4.32 reference except the Fintype instance of Fin 32 and Fin 256 (4.32 resolved it through a SimplexCategory instance that no longer exists, 4.36 uses Fin.fintype), proved equal by Subsingleton.elim under 4.32, source text byte-identical; no carrier or omitted module in their 7,430-module closure; patches reviewed independently by Stream C |
| Refinement work list: per emitted function, the model definition it must refine | zk-11 | being drafted (planning only, no proofs) |

## Found on the way (not extraction)

| Item | Owner | State |
|---|---|---|
| Deposit compute (F3, 15 November): a deposit into a lane that already holds leaves exceeds 1,400,000 compute units on the head Pool (1,742,239 to 1,759,126) and on the frozen devnet Pool (2,003,720 to 2,020,775); only the first deposit into each of the eight lanes fits. Accounting of all 81 node compressions (`f3-hostsbf/` section 6): A (20) re-derives the current root and compares it with the stored root, the only comparison with stored state; B (20) repeats A exactly; C (20) computes the new root; D (20) recomputes the new root and compares the two copies. Same at the frozen commit; found in September (v7 deposit-invariant audit), whose feature was never selected for the Aspis Pool, with no recorded decision. Removing B only (one instance of the check kept, no check reordered) gives 1,333,659 to 1,350,811 (about 49,000 headroom at the page rollover), with post-states identical over 15 independent runs, a 258-step sequence of 256 real deposits and the settlements | zk-73 | round 2g (removing B), after round 2f, written so that no verifier-reached function changes. Dropping D's comparison (to about 926,000-943,000) or adopting the September feature (which also removes A) is a removed check: the owner's decision. Soundness lead's view for the owner: D compares two of the program's own computations of one value and checks no input or stored state; once the refinement proves the two paths equal it cannot fail, so keep it now and drop it after the pin only if that equality is proved (if dropped now: "removes a runtime self-consistency check whose equivalent is a proof obligation not yet discharged"). A is an integrity check of the program's own past writes; removing it adds the invariant that every handler writes frontier and root consistently as a proof obligation; not recommended unless the headroom is needed |

## The pin

When every row above is done, the lead writes the pin record: the commit; the ELF hashes; the emission
hashes and tool versions; the gate outputs; the fidelity results; and the trust inventory version (the
research commit of ASPIS-TRUST-ROWS-20261112.md at pin time). The
owner's condition for starting proofs on the verifier ("if the prover could still mean a rewrite of
on-chain then let's wait") is met when the client emission is complete with no on-chain-reached failure.

Program ids. The gate's measurement builds (verifier 33d66a28…, Pool 6302e355…) carry the PIN2 Pool id 37hdATMk… so
that they replay the recorded PIN2 payments; the emission config carries the Aspis devnet Pool id 4hxEyoU8… of the 12
November run. The pin record must name the deployable builds with the ids of the deployment the theorems will speak
about, show that the emission's constants equal those ids, and keep the measurement builds as what they are. The
fidelity lanes take their recorded inputs from the 12 November run (evidence/aspis-freeze-20261112/devnet/), whose ids
match the emission.

Which ids are compiled in (15 November, from the source and the build scripts): the verifier embeds exactly two,
the Pool program id (`ASPIS_R1_POOL_PROGRAM_ID`) and the registry program id (`ASPIS_R1_REGISTRY_PROGRAM_ID`),
read by `option_env!` in `programs/r1-cost-probe/src/r1_pool_adapter.rs:81-85`; the Pool has no `declare_id!` and
embeds no program id. The emission config (`fv_emit_cfg_verifier.json`) carries Pool 4hxEyoU8… and registry
9pWwAcBg…. So a deployment that upgrades the Pool in place at 4hxEyoU8… (upgradeable, authority the payer) and puts
the pinned verifier at a new program id registered in 9pWwAcBg… runs exactly the constants of the emission; the
12 November verifier 8EEVxFAX… is immutable and cannot take the pinned code. The deployable verifier for the pin
record is the measurement build with 4hxEyoU8… in place of 37hdATMk… (as at the freeze, 32 bytes differ); the
deployable Pool is the Pool build. A deployment at a new Pool id would change the verifier's constant and need the
verifier emitted again. The deployment itself is the owner's decision.

## After the pin

The pinned programs are not the ones deployed on devnet at the freeze. A theorem about the pinned
emission connects to deployed artifacts only after the pinned ELFs are deployed and the devnet run is
repeated. That deployment is the owner's decision. Mainnet is not approved.

## First proof work (recorded now, done when proof work opens)

| Item | Owner | State |
|---|---|---|
| Model: the row-33 message is derived by the verifier (soundness lead's finding of 14 November, research a65a6a61854 and its correction). The model treats row 33 as a prover message (AspisOneTxDecision.lean:95-101), while the Rust computes it (`claims_bytes(claim, rhs2)`, one_tx.rs:627); so a reduction from a Rust attacker must make at least 33 queries, and the headline as stated gives about 1.085 · 2^-100 at zero attacker queries. Fix: the model verifier derives row 33 from its own transcript values, as the Rust does; FinalPart, decodePairS, the capLambda charge and the 40-row protocol and transcript definitions are re-proved, with before and after statements recorded. Re-proof obligation for the charge: every lambda an attacker can reach is either a counted prover query (an ordinary oracle query at the row-33 address, inside Q·capMax) or the verifier's single first read charged at capLambda inside verifierCharge40, with no third route. Dated notes above every small-Q figure (d5ed23356eb) | zk-11 | decided by the soundness lead; the lead checked the Rust (the bytes depend only on proof rows read before row 33 and the challenges before it) |
