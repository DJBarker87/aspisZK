# Redirect-resistance source gaps inventory — Round 13

Date: 16 November 2026. Lane P1-ACC. Source inventory only; no Lean claim.

## Scope and result

All source citations below refer to **aspis-next ea976ef67b607cd4895de3663cc24d4e05965f87**,
not the older verifier/Pool emission pin. Line numbers are from `git show ea976ef67b6:<path> | nl -ba`. The contract reviewed is origin/future-version's
ONE-TRANSACTION-GAME.md §§12.1–12.5 (including the corrections in §§12.4–12.5).
The local pin record also identifies this client pin (ASPIS-PIN-RECORD.md:10).

**G-BROADCAST: no production wallet/client path connects the pinned R1 library
entry to chain submission at this pin.** The operational caller is the
`devnet_spend` fixture planner; its staged route has an RPC driver and a
LiteSVM harness. Its one-transaction route returns publication artifacts and
instruction descriptions, but no in-tree network driver selecting that route
was found. Generic wallet transaction/RPC facilities and the separate older V7
live-proof tools do exist; their presence does not supply the missing R1 entry
connection. Exact source paths and bytes are below.

**G-HONEST-SAMPLE: no getrandom-based generator of note openings or their
nullifier/spending keys remains after excluding `create_live_operation_secrets`
and the deterministic planner.** In particular, no unconditioned production
note sampler is identified at this pin. The statement in §12.4 that the honest
sampler is getrandom-based with no lane conditioning has no separate note-generator
implementation to cite here. Proof-mask entropy and viewing/encryption randomness
exist, but are not a note/nullifier-key distribution for εWH.

## G-BROADCAST: entry boundary

The actual R1 API does **not** return a `(statement, proof)` pair.
`prove_for_proof_accounts_sha256` takes `public` and `compiled` and returns
`RetriedProof { proof, audit, attempts }`; the caller retains/encodes the statement.
It chooses `CoreCheck`, has no duration log, and delegates to the retry core
([crates/aspis-r1-cost-probe/src/RealR1_client.rs:48](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-r1-cost-probe/src/RealR1_client.rs#L48),
[crates/aspis-r1-cost-probe/src/RealR1_client.rs:62](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-r1-cost-probe/src/RealR1_client.rs#L62),
[crates/aspis-r1-cost-probe/src/prover.rs:790](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-r1-cost-probe/src/prover.rs#L790)).
The loop returns the first accepted proof with `attempts=k+1`, retries only
`Error::Rejected`, aborts on other errors, and stops at the attempt cap
([crates/aspis-r1-cost-probe/src/prover.rs:939](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-r1-cost-probe/src/prover.rs#L939)).
Thus the §12.1 game interface hides metadata which this source API exposes;
byte equality alone does not establish equality of observable interfaces.

The publication wrapper also returns no statement:
`Publication { proof, selected_account_index, attempts, audit }`
([crates/aspis-r1-cost-probe/src/RealR1_publication.rs:16](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-r1-cost-probe/src/RealR1_publication.rs#L16)).
It packs the retry result into the one-transaction body, verifies that body,
and prefixes the encoded candidate afterstate. Its returned `proof` is this
**framed, packed** payload, not the raw retry result. It explicitly requires
the caller to bind `public` to `compiled.public_statement`
([crates/aspis-r1-cost-probe/src/RealR1_publication.rs:49](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-r1-cost-probe/src/RealR1_publication.rs#L49),
[crates/aspis-r1-cost-probe/src/RealR1_publication.rs:72](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-r1-cost-probe/src/RealR1_publication.rs#L72),
[crates/aspis-r1-cost-probe/src/RealR1_publication.rs:153](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-r1-cost-probe/src/RealR1_publication.rs#L153)).

## G-BROADCAST: all R1 entry-connected paths

### B1. Fixture planner, one-transaction branch

`action="prove"` reaches `prove`; `one_tx=true` calls
`RealR1_client::prove_for_publication_os`. The branch takes `result.proof`
unchanged, selects `result.selected_account_index`, and writes that payload to
`proof.bin`. Independently it encodes its own terminal `statement` and writes
`statement.bin` ([crates/aspis-r1-cost-probe/src/RealR1_publication.rs:139](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-r1-cost-probe/src/RealR1_publication.rs#L139),
[tools/r1-cost-probe/src/bin/devnet_spend/plan.rs:76](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/plan.rs#L76),
[tools/r1-cost-probe/src/bin/devnet_spend/plan.rs:110](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/plan.rs#L110),
[tools/r1-cost-probe/src/bin/devnet_spend/plan.rs:118](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/plan.rs#L118)).

The planner emits JSON, not a network send. Its returned `settle` description
contains `encode_pair_forest_terminal_instruction_data_v1(encode(request), hints)`;
the request carries fixed PROFILE/RELEASE, the supplied Pool program, and the
same `payment` used to construct the semantic statement. The ASQ8 encoder
includes magic/version/kind/digest version, profile, release, Pool program and
encoded payment. It is **not** the ASF8 `statement.bin` byte string and does not
inline the proof ([tools/r1-cost-probe/src/bin/devnet_spend/plan.rs:140](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/plan.rs#L140),
[crates/aspis-statement/src/pool_v1/pair_forest_terminal.rs:432](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-statement/src/pool_v1/pair_forest_terminal.rs#L432)).

Exact settle accounts, in order (`R` readonly, `W` writable, `S` signer):
master R, forest checkpoint R, selected output lane W, page 0 W, nullifier marker W,
payer WS, system R, registry R, registry entry R, verifier R, selected proof
account R; for withdrawal append mint R, vault W, destination W, vault authority R,
SPL token program R; finally verifier checkpoint R. The emitted `stage1` uses
verifier program, data `[3,10]`, accounts selected proof R, public/statement R,
verifier checkpoint W. These descriptions are emitted in **both** branches;
that does not prove that stage1 is necessary for the one-transaction route
([tools/r1-cost-probe/src/bin/devnet_spend/plan.rs:143](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/plan.rs#L143),
[tools/r1-cost-probe/src/bin/devnet_spend/Client64_accounts.rs:31](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/Client64_accounts.rs#L31)).

Additional JSON fields are `client_route`, `one_tx`, `off_nodes`,
`off_certificate`, `proof_account`, `attempt_index`, `prove_wall_seconds`,
`attempts`, `p_r1`, `mask_audit`, `proof_bytes`, `proof_upload_count`,
`statement_upload_count`, `marker`, `output_lane`, `page`, `needs_zero_page`,
`settle`, `stage1`. They are observable to the process consuming stdout;
they are not all serialized into settlement instruction data. The selected
proof account itself reveals the selected index to anyone with the ordered
account list ([tools/r1-cost-probe/src/bin/devnet_spend/plan.rs:149](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/plan.rs#L149)).
The binary prints planner output and exits for an action request. Without an
action it signs caller-supplied instructions, printing wire hex/signature/size;
it never sends RPC. Its TxV1 config adds priority fee 10,000, CU limit 1,400,000,
loaded-account limit 8 MiB and heap 256 KiB
([tools/r1-cost-probe/src/bin/devnet_spend.rs:13](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend.rs#L13)).

No in-tree network caller setting `one_tx=true` or consuming the one-transaction
publication output was found. Consequently this branch establishes only a
source-level artifact equality: `proof.bin = Publication.proof`. It does not
establish a deployed production broadcast equality.

### B2. Same fixture planner, staged branch and RPC driver

With `one_tx` absent/false, the planner calls
`prove_for_proof_accounts_sha256`, then explicitly creates
`proof = encode(candidate_afterstate) || result.proof`, chooses account
`attempts−1`, and writes the two artifacts. Therefore the complete upload
payload is **not** equal to the raw entry's proof; its suffix is exactly that
proof. The ASF8 statement is caller-constructed, not returned by this entry
([tools/r1-cost-probe/src/bin/devnet_spend/plan.rs:118](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/plan.rs#L118)).
The accounts, settlement data and JSON metadata are those in B1.

The network continuation is `[scripts/r1_devnet_spend.py:176](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/r1_devnet_spend.py#L176)`: it obtains the
plan through `proof_plan`, reads `proof.bin` and `statement.bin`, creates carrier
accounts of those lengths, uploads both, creates the 1,768-byte verifier
checkpoint, sends stage1 then settle. Its identity/request does not set
`one_tx`, and it asserts the frozen staged upload counts `(16,1)`
([scripts/r1_devnet_spend.py:180](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/r1_devnet_spend.py#L180),
[scripts/r1_devnet_spend.py:190](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/r1_devnet_spend.py#L190)).
`proof_plan` persists request, plan and artifact hashes, checks the selected
account/attempt mapping, and reuses a successful saved result rather than
reproving on resume; an entered/failed invocation is not silently reset
([scripts/Client64_proof_accounts.py:89](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/Client64_proof_accounts.py#L89),
[scripts/Client64_proof_accounts.py:149](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/Client64_proof_accounts.py#L149)).

Uploads broadcast to `C['carrier']` with sole explicit instruction account
`[target, signer=true, writable=true]`; data is `LE32(offset) || chunk`, up to
3,763 bytes. Fee payer and target key sign. At most four chunks are in flight,
staggered by `(i mod 4)*0.25s`; all finalize before byte readback, which asserts
the full account data equal the artifact. Account creation uses System
CreateAccount with payer/target writable signers, requested rent/space/owner
([scripts/r1_devnet_spend.py:103](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/r1_devnet_spend.py#L103),
[scripts/r1_devnet_spend.py:119](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/r1_devnet_spend.py#L119)).
Stage1 and settle send the exact planner instruction descriptions through the
signer in B1 ([scripts/r1_devnet_spend.py:38](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/r1_devnet_spend.py#L38),
[scripts/r1_devnet_spend.py:195](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/r1_devnet_spend.py#L195)).

Transport is observable: each instruction set is simulated before submission;
there are at most three outer blockhash attempts, with new blockhash/signature
on expiry or `BlockhashNotFound`. Send RPC uses base64, `skipPreflight=negative`,
`maxRetries=5`, preflight commitment confirmed; finality polling sleeps 2s.
The common RPC helper itself can repeat the same request up to eight times
on rate-limit/busy/transport failures, with pacing 0.65s remotely (0.01s locally)
and exponential delay capped at 16s. Counts, signatures, simulation results,
fees, slots and wall times are retained in receipts. No attempt count or
proving duration is added to the on-chain instruction data by this driver
([scripts/r1_devnet_spend.py:39](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/r1_devnet_spend.py#L39), [scripts/r1_devnet_rpc.py:12](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/r1_devnet_rpc.py#L12)).

The driver also sends explicit fixture checks after success: settlement replay;
a one-byte proof-header mutation at `len(proof)−57607`; stage1 with a fresh
negative checkpoint; then restoration of the original byte. These deliberate
negative-test broadcasts are not equal to an honest entry return and must not
be counted as honest proof publication ([scripts/r1_devnet_spend.py:204](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/r1_devnet_spend.py#L204)).

### B3. Offline test continuation of B2

`[tools/r1-cost-probe/src/bin/pv_client_gate.rs:708](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/pv_client_gate.rs#L708)` invokes the real planner,
reads the two artifacts, and installs them as LiteSVM account images (including
an explicit equality check for the framed proof). It sends planner stage1,
a direct verifier stage2 with seven readonly accounts (proof, master,
checkpoint, lane, registry, entry, verifier checkpoint), then planner settle.
This is signed LiteSVM execution, **no chain/RPC broadcast**; its extra direct
verifier call is a harness operation
([tools/r1-cost-probe/src/bin/pv_client_gate.rs:765](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/pv_client_gate.rs#L765),
[tools/r1-cost-probe/src/bin/pv_client_gate.rs:805](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/pv_client_gate.rs#L805),
[tools/r1-cost-probe/src/bin/pv_client_gate.rs:861](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/pv_client_gate.rs#L861)).
Other retry examples, byte gates and client tests call entries for local
verification/measurement; they do not add a network continuation.

### B4. Exposed upload helpers, not an additional connected sender

`Pin2_upload` exposes `pin2_writes`: a supplied body is split into 3,763-byte
chunks, with data `[WRITE_TAG, seed_len] || seed || LE32(offset) || bytes`,
accounts seed-derived target W and base/payer RS. It also emits System
CreateAccountWithSeed and fixed close instruction descriptions. Dispatch is
JSON-only; no source caller of `pin2_writes` was found beyond the definition.
This facility does not independently consume an entry return or prove a network
continuation ([tools/r1-cost-probe/src/bin/devnet_spend/Pin2_upload.rs:71](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/Pin2_upload.rs#L71),
[tools/r1-cost-probe/src/bin/devnet_spend/Pin2_upload.rs:83](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/Pin2_upload.rs#L83),
[tools/r1-cost-probe/src/bin/devnet_spend/Pin2_upload.rs:115](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/Pin2_upload.rs#L115),
[tools/r1-cost-probe/src/bin/devnet_spend/Pin2_upload.rs:156](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/Pin2_upload.rs#L156)).

## Other wallet/tool facilities: scope exclusions, not missing R1 paths

The wallet crate has transaction builders and a real RPC send facility, but
no dependency on `aspis-r1-cost-probe`/the R1 entry. The generic sender sends
its supplied signed wire as base64 (`skipPreflight=true`, finalized preflight,
`maxRetries=0`, `minContextSlot`); HTTPS explicitly disables automatic replay.
A sender accepting already-signed bytes is not evidence that those bytes came
from the R1 prover ([crates/aspis-pool-wallet-v1/Cargo.toml:24](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/Cargo.toml#L24),
[crates/aspis-pool-wallet-v1/src/relayer_rpc_json.rs:571](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/relayer_rpc_json.rs#L571),
[crates/aspis-pool-wallet-v1/src/rpc_https_transport.rs:120](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/rpc_https_transport.rs#L120)).
The native Tag-73 authorization builder accepts a caller-supplied proof body
and checks its length/digest, rather than calling the R1 entry
([crates/aspis-pool-wallet-v1/src/verifier_transaction_builder.rs:175](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/verifier_transaction_builder.rs#L175),
[crates/aspis-pool-wallet-v1/src/verifier_transaction_builder.rs:435](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/verifier_transaction_builder.rs#L435)).

A separate V7 live-tool path must not be conflated with that entry:

- `[tools/v7-live-pool-proof/src/lib.rs:63](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/lib.rs#L63)` and
  `[tools/v7-live-pool-proof/src/lib.rs:93](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/lib.rs#L93)` call the V7 onefold production
  builders, not R1. Its payload helper transcodes the fixed Tag-73 section to
  canonical-fixed wire and returns `encode(afterstate) || transcoded_body`
  ([tools/v7-live-pool-proof/src/lib.rs:41](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/lib.rs#L41)).
- `prove_from_live_bundle` writes plan ASQ8, ASF8, expected ASR8, candidate,
  proof body and returned proof payload to separate files; metadata includes
  work counter, frontier and timing/selection data. It does not send RPC
  ([tools/v7-live-pool-proof/src/bin/prove_from_live_bundle.rs:272](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/prove_from_live_bundle.rs#L272),
  [tools/v7-live-pool-proof/src/bin/prove_from_live_bundle.rs:371](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/prove_from_live_bundle.rs#L371)).
- The live child invokes that external prover then the configured upload child
  on `proof-payload.bin` ([scripts/v7_live_pool_initialize_child.sh:400](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/v7_live_pool_initialize_child.sh#L400)).
  The supplied upload child uses `build_proof_upload_requests`: System create
  followed by verifier init `[0] || LE32(payload_len)` (proof WS, payer RS),
  writes `[1] || LE32(offset) || LE32(chunk_len) || chunk` in 960-byte pieces
  (proof W, payer RS), then seal `[62]` on the same accounts. The legacy signed
  RPC requests use confirmed preflight, skipPreflight true, minContextSlot;
  maxRetries is unspecified. The child simulates then sends each request,
  polls with 0.1s sleeps and checks finalized payload readback equality
  ([tools/v7-txv1-honest-proof/src/bin/build_proof_upload_requests.rs:73](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-txv1-honest-proof/src/bin/build_proof_upload_requests.rs#L73),
  [tools/v7-txv1-honest-proof/src/bin/build_proof_upload_requests.rs:109](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-txv1-honest-proof/src/bin/build_proof_upload_requests.rs#L109),
  [scripts/v7_txv1_upload_honest_proof_child.sh:88](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/v7_txv1_upload_honest_proof_child.sh#L88),
  [scripts/v7_txv1_upload_honest_proof_child.sh:143](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/v7_txv1_upload_honest_proof_child.sh#L143)).
- The V7 terminal tool reads ASQ8, builds the Pool terminal instruction plus
  a real HPKE ciphertext-carrier instruction, signs a TxV1 transaction, and
  emits simulation/send request JSON. Terminal accounts are master R,
  checkpoint R, lane W, current page W (or current R/next W on rollover),
  marker W, payer WS, system R, registry R, entry R, verifier R, proof R;
  withdrawal adds mint R/vault W/destination W/authority R/token R. Terminal
  data is ASQ8 plus four bump hints, not ASF8 or proof bytes. Additional
  ciphertexts and note context are in the carrier; no R1 attempt count is
  added. Send uses finalized preflight, skipPreflight true, maxRetries 0,
  minContextSlot. The live child submits that JSON at its success branch and
  also has explicit negative/replay branches. These are older V7 tools, not
  an R1 production wallet path
  ([crates/aspis-pool-wallet-v1/src/lane_forest_transaction_v1.rs:527](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/lane_forest_transaction_v1.rs#L527),
  [crates/aspis-pool-wallet-v1/src/lane_forest_transaction_v1.rs:571](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/lane_forest_transaction_v1.rs#L571),
  [tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs:273](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs#L273),
  [tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs:388](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs#L388),
  [tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs:414](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs#L414),
  [tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs:472](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs#L472),
  [scripts/v7_live_pool_initialize_child.sh:810](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/scripts/v7_live_pool_initialize_child.sh#L810)).

## G-HONEST-SAMPLE: source census and exact laws

“Note secret” here means the note's nullifier/spending key and opening salt,
not proof-mask seeds, private Merkle-leaf salts, viewing IKM or signing keys.
No generator for that pair was found outside the two specified exclusions.
The wallet's `NoteOpeningV1::new` validates supplied bytes; the live adapter
accepts supplied note/key bytes and canonical-decodes them. Neither samples
([crates/aspis-pool-wallet-v1/src/lib.rs:247](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/lib.rs#L247),
[crates/aspis-pool-wallet-v1/src/live_pool_witness_adapter_v2.rs:384](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/live_pool_witness_adapter_v2.rs#L384),
[crates/aspis-pool-wallet-v1/src/live_pool_witness_adapter_v2.rs:455](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/live_pool_witness_adapter_v2.rs#L455)).
The live prover consumes a secrets file
([tools/v7-live-pool-proof/src/bin/prove_from_live_bundle.rs:267](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/prove_from_live_bundle.rs#L267)).

The following adjacent getrandom sites explain why a raw entropy-search hit
is not a substitute honest-note generator. Distribution statements below are
**conditional on ideal fresh independent uniform OS bytes and successful OS
calls**; reading `getrandom` calls does not prove that external assumption.

| Source | Exact source-level draw/selection | Relevance |
|---|---|---|
| [crates/aspis-prover/src/state_only_entropy.rs:343](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-prover/src/state_only_entropy.rs#L343), :347 | `generate`: each candidate is 96 OS bytes split into public nonce, field-mask seed, leaf-salt seed (256 bits each); reject whole candidate if any block is all zero; at most 16 candidates. On success uniform on the product of three nonzero 256-bit blocks; exhaustion probability `[1−(1−2^-256)^3]^16`, aside from OS failure. No bit mask/lane predicate. | Prover-attempt material, not notes. |
| [crates/aspis-prover/src/state_only_entropy.rs:377](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-prover/src/state_only_entropy.rs#L377), :383 | `generate_for_mask_nonce`: supplied nonce must be nonzero; each candidate is 64 OS bytes split into two private 256-bit seeds, reject pair if either zero, at most 16. Success gives independent uniform nonzero blocks; exhaustion `[1−(1−2^-256)^2]^16`. No masking/lane predicate. OS errors return immediately. Limit at :71; OS delegation at :82. | Used by R1 account/publication providers (RealR1_client.rs:94; RealR1_publication.rs:38), and V7 live tools. The supplied public nonce is not freshly sampled by this helper. |
| [tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs:331](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs#L331), :388 | A fresh unmasked 32-byte IKM per recipient (transfer only) and change viewing key, no selection or zero rejection. `derive_viewing_keypair_v1` is the deterministic HPKE KEM derivation, not a note-key sampler ([crates/aspis-pool-wallet-v1/src/lib.rs:211](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/lib.rs#L211)). | 256-bit viewing IKM; not a nullifier key. |
| [tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs:48](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/build_live_transfer_terminal.rs#L48) | `OsEntropy` fills the HPKE library's requested byte buffers without masking/rejection in this wrapper; failure panics. Encryption receives already supplied note openings (:311, :323). | Encryption randomness; no note generation. |

For avoidance of doubt, the excluded test tool draws each digest as eight
independent little-endian u32 words masked with `0x3fffffff`: 240 uniform bits,
eight limbs in `[0,2^30)`, not uniform over all M31 digests. Its input key and
salt are fresh draws per candidate, with the same-lane/optional-required-lane
selection at up to 1,024 candidates. Its recipient/change owner-key and salt
fields are fresh masked digests without that lane selection; those output
owner fields are not derived from retained new nullifier keys in this tool
([tools/v7-live-pool-proof/src/bin/create_live_operation_secrets.rs:14](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/create_live_operation_secrets.rs#L14),
[tools/v7-live-pool-proof/src/bin/create_live_operation_secrets.rs:53](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/create_live_operation_secrets.rs#L53),
[tools/v7-live-pool-proof/src/bin/create_live_operation_secrets.rs:81](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/v7-live-pool-proof/src/bin/create_live_operation_secrets.rs#L81)).
The excluded planner's input keys/salts are the deterministic `digest(10+j)` /
`digest(100+j)` search, with deterministic output secrets too
([tools/r1-cost-probe/src/bin/devnet_spend/plan.rs:24](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/plan.rs#L24),
[tools/r1-cost-probe/src/bin/devnet_spend/plan.rs:107](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/tools/r1-cost-probe/src/bin/devnet_spend/plan.rs#L107)).
Neither supplies the missing production honest-note law.

Other entropy search hits are proof material or tests: V5 production mask-word
buffers and private leaf salts ([crates/aspis-prover/src/v5_real_host_proof.rs:875](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-prover/src/v5_real_host_proof.rs#L875),
:893, :992), public FS salts (:1135), test-only state-only entropy/hiding calls,
random temporary identifiers/nonces in R1 tests, and the simulation/speed probes.
The wallet store encryption nonce uses caller-supplied RNG, not a getrandom note
generator ([crates/aspis-pool-wallet-v1/src/note_store_crypto.rs:172](https://github.com/DJBarker87/aspisZK/blob/ea976ef67b607cd4895de3663cc24d4e05965f87/crates/aspis-pool-wallet-v1/src/note_store_crypto.rs#L172)).
These do not draw note nullifier keys or note-opening salts.

## Validation, limits and next obligation

Read-only `git ls-tree`, `git show`, and `git grep` ran locally against the exact
pin. Census covered active `crates`, `programs`, `tools`, `scripts`, `xtask`,
workspace manifests; repository-wide Rust/Python/shell entry-name searches also
checked archived/documented callers. Searches included all `prove_for_publication*`,
`prove_for_proof_account*`, retry-entry references, `getrandom`, RNG wrappers,
note/nullifier-key constructors, sendTransaction/send_transaction and artifact
consumers. Historical evidence/provenance copies are not separate active client
paths. No runtime trace, OS-randomness proof, network send, host job, compile,
new theorem or axioms audit was run; none is claimed. No Lean, Rust, emitted
source, key or contract file was changed.

G-BROADCAST remains open for a production R1 client and its complete observable
interface, including retries, errors, selected account, counts and timing.
G-HONEST-SAMPLE remains open for a production note/key generator and its exact
joint law; the test-tool lane density cannot be used for εWH. These inventories
do not discharge either source refinement or redirect resistance. The payment
join still waits on X20-DISC's joint import. Next: identify/land the production
client integration and honest-note generator, then refine those concrete paths;
resume the concrete payment join when the joint environment is available.

Status: target not yet established.
