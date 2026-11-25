# WALLET-2 submission design

Status: target not yet established.

Base WALLET-1 2b872224dde73844397b16f7d23bcf9d5c3cef2c; pin ea976ef67b6.
HW-SPEC section 10 read on future-version: K5' and E1'' replace the two
blocked clauses. No program, prover or statement change is authorized here.

Add a deposit builder binding HPKE to the exact opening, lane, pair position,
asset and master; emit the pinned AS8D public owner/value/salt plus K6 payload.
Generate one OS Ed25519 base and eight independent OS 32-character URL-safe
seeds per publication call; derive nonce addresses with create_with_seed.
Retain the base through a caller-supplied durable key-retention boundary before
any possible funding. Project only the selected seed/address on success.
Generate no on-chain account until successful publication. Upload only the
selected proof, with independent fixed-size offset writes; confirm all writes
and read back the proof before terminal submission. Keep runtime effects behind
a narrow transport trait. CLOSE refunds the proof to the base; a system transfer
returns it to the retained payer. Keep all keys on errors and uncertain outcomes.

Use one explicit payment approval followed by delegated ephemeral signatures.
ASC8 immediately precedes the final ASQ8. A versioned transaction plus a lookup
table is needed for the 496-byte carrier and 324-byte terminal with its account
list at the local validator's packet limit. Only selected/public identities may
enter that table. No stage-1 verification call. Re-proof requires another fresh
publication call of the same immutable PreparedSpend; no automatic retry loop.

Tests extend WALLET-1 coverage for K5', E1'', used-only uploads, close/refund,
public failure and re-proof traces. Every new gate gets a compiled plant before
its real PASS. broadcast_supported stays fail-closed until complete evidence.
G-E2E uses pinned ELFs only, localhost only, with secure retained keys and notes.
G-SIZE compares the same compilation through wallet and direct OS entry in
release on fv_slot, with separate durable ledgers and fresh nonce sets.

Final implementation clarification (target not yet established): the timing
protocol uses the SAME per-device ledger for both paths, with fresh nonce sets;
the initial separate-ledger proposal above is superseded by E2's device rule.
The terminal also requests the pinned verifier's required 256KiB heap. Registry
and entry roles are canonical PDAs, not the registry program ID. Funding approval
is currently one per publication call; re-proof needs another callback. The
payment-level UX and genesis history-page provisioning limitations are explicit
in CONFORMANCE.md and README.md.
