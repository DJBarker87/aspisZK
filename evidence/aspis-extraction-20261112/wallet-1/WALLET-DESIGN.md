# WALLET-1 design, 17 November 2026

Status: target not yet established.

Base: aspis-next ea976ef67b6. Requirements read from future-version
3d68a452edc329265dc6a32c28f2907be3c1d0b4 because HW-SPEC.md and ASPIS-PIN-RULES.md
are absent at the base (HW-SPEC blob a844438be215e22691c155d150192a546e64912c).
Owner decision item 2 authorizes this client branch. No program, statement or
prover source changes are planned. This design is committed before coding.

## Architecture and requirement map

Standalone crates/aspis-wallet with its own [workspace] and lock file: do not
change the pinned workspace manifest/lock or unify client features into a pinned
program build. Pure functions handle canonical sampling, commitments, domain
checks, spend identity and instruction layout. OS RNG, ledger filesystem, HPKE
and the library prover are narrow effect boundaries. No network transport is
provided until the contradictions below are resolved. No key cleanup is provided.

| Item | Planned function/boundary | Check / planted violation |
| --- | --- | --- |
| K1 | generate_note, OsRandom | scripted independent draws / reused salt |
| K2 | sample_m31, sample_digest | p rejected; high bit accepted / 30-bit mask |
| K3 | generate_note | no lane predicate / lane-conditioned selection |
| K4 | generate_note, derive_owner_key | exact protocol owner / wrong derivation |
| K5 | publication projection | only proof and used account / leaked key list; deposit conflict below |
| K6 | seal_note using existing encrypt_note_v1 | recipient round trip and tampering / clear opening |
| K7 | Random::fill error propagation | injected OS failure / fallback |
| K8 | explicit scope documentation | scope inventory / unsupported at-rest claim |
| B1 | terminal_instruction | request round trip and exact account order / missing account |
| B2 | canonical Pool hint helper | PDA bump comparison / changed hint |
| B3/B3' | private publication projection | only selected key / unused key disclosure |
| R1 | prove, single library entry | source-call audit / extra retry loop |
| R2 | Result-only release boundary | injected failure / success artifact on failure |
| P1 | ReproofBudget | fresh call required / cached proof reused |
| P2 | immutable PreparedSpend identity | changed request rejected / modified destination |
| E1/E1' | fresh_nonce_keys | eight independent 32-byte OS reads / derived keys |
| E2 | DeviceLedger + existing NonceLedger | duplicate, partial reservation and symlink rejection / redirected directory |
| E3 | concrete OsEntropy at prove call | source audit / deterministic provider |
| C1 | positive_value | zero rejected / zero note |
| C2 | generate_note salt-only loop | forced zero limb 7 then accepted salt / accepted zero |
| C3 | accepted_commitment | only public limb-7 predicate / extra lane predicate |

Tests and plants will be recorded separately; planned rows are not results.
K8 and E2 backup/device exclusivity include operational obligations which a unit
test cannot establish. Randomness tests do not establish an entropy law.

## Exact existing interfaces

The publication entry is in **aspis-r1-cost-probe**, re-exported through
RealR1_client, not in aspis-prover:

```rust
pub fn prove_for_publication_os(
    public: Public<'_>, compiled: &PoolV1PairForestMergedC1CompilationV1,
    directory: std::path::PathBuf, keys: [[u8; 32]; 8],
) -> Result<Publication, DurablePublicationError<std::io::Error, std::io::ErrorKind>>
```

It calls prove_for_publication_durable::<StdFs, _, _> with OsEntropy. The lower
entry takes a durable store and entropy provider; callers must bind public to
compiled.public_statement. Use default + r1p-check only for this dependency.
Statement builders: compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
and compile_pool_v1_pair_forest_withdrawal_merged_c1_v1. Build terminal common
from that compilation and verified live checkpoint/lane identities; encode
PoolV1PairForestTerminalRequestV1 with encode_pool_v1_pair_forest_terminal_request_v1.
Pool helper encode_pair_forest_terminal_instruction_data_v1 appends four bumps
from pool_v1_pair_forest_terminal_bump_hints_v1; split is its inverse. Reject
full trees before the helper's next_leaf_index + 1 calculation.

OPEN-B proposed answer: pin pair_forest.rs plan_pair_forest_spend_layout_v1,
1680-1820: master RO, checkpoint RO, output lane RW, current page RW,
optional rollover page RW, marker RW, payer signer RW, system RO, registry RO,
entry RO, verifier RO, selected proof RO; withdrawal then mint RO, vault RW,
destination RW, vault authority RO, token program RO; verifier checkpoint RO
last (r1-split-checkpoint). Genesis/rollover pages must already be initialized
as the handler requires. Only one terminal spend, no stage-1 verification tx.
Proof upload precedes it in separate transactions; these are not additional
spends. Upload instruction: WRITE [1, seed_len, seed UTF-8, offset LE32, data],
accounts [target RW, base signer RO]. CreateAccountWithSeed precedes WRITE.

Reuse only aspis-pool-wallet-v1::NoteOpeningV1, NoteContextV1, ViewingPublicKeyV1,
encrypt_note_v1 and scan_note_v1 (RFC 9180 envelope, not transaction machinery).
No legacy lane-forest, relayer, V7 or two-transaction call paths.

OPEN-P proposed answer: finite explicit ReproofBudget, default one initial call
plus zero automatic re-proofs. Caller explicitly authorizes a finite number of
fresh calls for the exact immutable spend. Count failures too toward Q_P.

## Blocking spec/source conflicts and proposed amendments

1. K5 forbids clear secrets, but AS8D deposit uses DepositRequestV1 containing
owner_key and salt in clear; the decoder returns both. Proposed spec amendment:
explicitly exclude deposit opening disclosure from K5 and carry that public
auxiliary information in the game. Alternatively change deposit protocol through
a separately approved on-chain round. This lane cannot silently do either.
2. Literal E1' requires raw independent OS nonce bytes to ALSO be the selected
upload-account address. The pinned upload program authenticates ONLY
create_with_seed(base, seed, upload_program). Arbitrary OS addresses have no
known preimage for that hash. Proposed amendment: eight independently OS-random
seeds, distinct upload addresses derived from them, no shared tag/index; publish
only the selected seed/address. This needs the privacy lead's explicit review
of the changed nonce law. Random Ed25519 keypairs do not fix the upload ABI.
3. K6 requires transfer ciphertext publication, but ASQ8 has no ciphertext field.
Proposed client-only amendment to B1: an explicitly specified additional
ciphertext-carrier instruction in the same terminal transaction, with recipient
and change payloads bound to the commitments and append positions. Exact carrier
and data-availability policy need lead selection. Do not invent a wire format
and call it conforming.

Consequently strict-conforming broadcast/upload and G-E2E cannot be completed
under all current requirements without disposition. Build and test the unaffected
core and retain the contradictions as release blockers; no devnet/mainnet, no
RPC URL files, no unsafe substitute upload path. G-SIZE is meaningful only once
an executable conforming production path exists. No proof claim follows from
source checks or unit tests.
