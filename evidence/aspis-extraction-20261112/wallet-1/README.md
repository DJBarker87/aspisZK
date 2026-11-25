# WALLET-1 handoff to zk-73, 17 November 2026

Status: target not yet established.

Production WALLET-1 is **not complete**. This branch supplies a tested wallet
core and concrete pinned-interface counterexamples. It does not supply a
conforming deposit/submission client, local-validator run, or RR proof.

Design-before-code commit: ad6f2db5a81. Code: b51a7edac3b20e9a7bcd33ab463da795709b7264,
based on ea976ef67b6. The design and conformance matrix are [WALLET-DESIGN.md](WALLET-DESIGN.md)
and [CONFORMANCE.md](CONFORMANCE.md). Final source/lock hashes are in
[final-inputs.sha256](final-inputs.sha256), external carrier hash in
[reused-carrier.sha256](reused-carrier.sha256). Host and local files match those
hashes. No other lane, branch or build directory was modified.

## What exists

Standalone crates/aspis-wallet (own workspace and lock; root workspace/lock
unchanged) implements OS-only note generation, canonical 31-bit rejection
sampling, protocol owner derivation, positive-value validation and the single
salt-only commitment-limb-7 conditioning rule. Fixture RNG/hash traits are
private. The HPKE envelope production body is a byte-identical reuse of the
existing wallet's body; no legacy transaction modules are imported. Its old
known-answer references were corrected from pinned registry/entry constants,
using the independent RFC9180 calculation in hpke_reference.py; the original
failed test is retained in the receipts.

PreparedSpend has immutable request/compilation state, a finite explicit call
budget, eight fresh independent OS nonce draws per call, one invocation of
RealR1_client::prove_for_publication_os, and a result projection containing only
the request, proof, used key and append index. Audit, attempt index, unused keys
and key order do not enter that object. The publication wrapper's OS entropy
choice and capped retry loop are reused unchanged, not newly proved.

DeviceLedger opens an existing private absolute directory, rejects component
symlinks, holds an exclusive lock and checks inode continuity. The pinned
NonceLedger handles create-new reservations, global duplicate refusal,
file/directory sync and refusal of partial crash records. Its path-based StdFs
still relies on the E2 environment throughout a call. This code does not prove
anti-rollback, prevent all hostile filesystem races, or enforce that an
application never opens another device ledger.

Terminal preparation derives canonical hints and ordered accounts, including
rollover, nullifier marker, withdrawal custody and the final verifier checkpoint.
The unchanged one-transaction ASC8 carrier is imported directly from the old
wallet source. terminal_with_delivery binds encrypted recipient/change openings
to the immutable request commitments and pair positions, then returns [ASC8,
ASQ8]. SPL Noop availability must be verified in a future local deployment/run.
No stage-1 verification transaction or two-transaction path is constructed.

## Required dispositions and missing implementation

1. **K5 versus deposit ABI.** AS8D contains owner_key at bytes 8..40 and salt
   at 48..80 in clear. The decoder recovers both despite encrypted_note_payload.
   `pinned_deposit_publishes_opening_despite_k5` demonstrates it. Proposed spec
   change: explicitly allow this deposit opening disclosure and include it in
   public auxiliary information for witness hardness. Alternatively the lead
   needs a separately approved on-chain protocol round. This lane did neither.
2. **Literal E1' versus upload ABI.** E1' requires raw fresh OS keys also to be
   the proof-account addresses. The pinned upload program only writes accounts
   at create_with_seed(base, seed, upload_program). A random raw address has no
   available seed preimage. Proposed spec change: independent fresh OS seed per
   attempt; derived addresses as nonce keys; publish only the used seed/address,
   with no common tag or ordinal linking unused candidates. The privacy lead
   must review the nonce-law change. No arbitrary-key upload or predictable
   eight-account layout was substituted.

The earlier design's third alleged conflict was corrected: ASQ8's lack of a
ciphertext field is resolved by its existing ASC8 companion instruction and
requires no spec amendment. The exact-length ASQ8 test is not a K6 impossibility
claim. The two conflicts above still prevent literal-conforming broadcast;
`broadcast_supported()` fails closed and there is no RPC or submission API.
Deposit assembly and proof-account upload are intentionally absent pending
those dispositions. There is no CLI/harness end-to-end run.

## Gates and validation

| Gate | Result |
| --- | --- |
| G-ONCHAIN | PASS for source/write boundary: all changes confined to new crate and wallet-1 evidence; programs/ git tree unchanged. No ELF rebuilt, overwritten or deployed. Four pinned binaries were not remeasured. |
| G-PROVER | PASS for unchanged-source option: aspis-prover, aspis-statement, aspis-r1-cost-probe and root Cargo files unchanged. Resolved probe features are default + r1p-check and their declared dependencies; no aspis/trace/phase-observer. |
| G-SPEC | NOT ESTABLISHED. 31 release unit tests pass; 16 compiled source plants FIRE then PASS. Source probes are separately identified. K5 and E1' submission conflicts, E2 operational clauses and full public-transcript conformance remain open. |
| G-E2E | NOT RUN. Mac solana-test-validator is available; no conforming submission path exists yet. No deposit/withdrawal transaction bytes or transaction hashes are claimed. No RPC transaction was sent. |
| G-SIZE | NOT RUN. No complete production spend path is available for the requested paired baseline measurement. This record does not infer a +10% result from unchanged prover source; a paired measurement remains required. |

Final complete unit run: WALLET1-core-11, `cargo +1.94.1 test --release --lib`,
31 passed, exit 0, wall 1.30 s including cached compilation, peak process RSS
240,556 KiB, cgroup peak 137,338,880 bytes, swaps 0. This wall time is **not proof
generation time**. No actual prover invocation or dense elimination ran.

Compiled plants: WALLET1-plants-06 (11), WALLET1-plants-07 (4),
WALLET1-plants-12 (1 delivery-slot mutation); every accepted plant result is an
assertion failure, not a compilation failure, followed by restored-source PASS.
Results carry source/plant hashes and focused test names. Failed predecessor
WALLET1-plants-10 did not execute its test: stale local lockfile copied over the
updated host lock prevented --locked; it is not counted as a FIRE.

All host work used fv_slot.sh, FV_CAP_G=4, MemoryHigh=3 GiB,
MemoryMax=4 GiB and MemorySwapMax=0, with CARGO_BUILD_JOBS=2 and the lane's own
CARGO_TARGET_DIR under W/wallet-1. Fourteen of the sixty attempts were used.
Time was spent compiling dependencies and running tiny tests, not generating
proofs. Detailed commands, wall/RSS/cgroup/swap data and failures are in
receipts/ and attempts.json. No Lean result was produced; #print axioms is N/A.

Other failures retained: core-01 missing Cargo PATH; core-02 missing staged
unchanged glue_gen.rs; core-03 old wallet's four removed-API import errors;
core-04 inherited HPKE vector using obsolete AAD versions; record-13 incorrect
relative path in the new carrier-hash inventory. Each replacement corrected
that identified cause. No memory kill or cap increase occurred.

Unchanged pin source inputs are identified by staged archive hashes and
pin-boundary.json. Failed early development snapshots are not release artifacts;
only the final file hashes and the explicit mutation hashes support final-code
claims. No keys, funded accounts, refundable rent, or authority were destroyed.
No task wallet was funded; only local un-funded test data and ledger fixtures
were created, and those directories remain retained on the host.

## What remains before RR can cover this code

The lead must dispose of the two literal spec conflicts, then implement and
test the real deposit/upload/submission path, securely retain note authority
before funding, complete per-device ledger/environment integration, run the
local deposit+withdrawal gate with transaction-byte hashes, measure G-SIZE and
finish G-SPEC for the whole observable path (including failures and re-proofs).
After that, extract the new wallet at the recorded client configuration and
prove source conformance of the honest sampler, compiler domain, immutable
statement/proof binding, nonce/entropy environment, payload and broadcast bytes.
Existing RR simulator, witness-hardness and composition obligations remain;
nothing here discharges them. Redirect resistance of observed proofs: not
established. No change to the security target is proposed.
