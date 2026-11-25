# WALLET-1 conformance matrix

Status: target not yet established.

`FIRE/PASS` below means the named compiled source mutation produced a test
assertion failure (exit 101, not a compiler error), followed by exit 0 after
restoration. These are finite tests, not entropy-law proofs or complete source
refinement. Inputs and mutations are in plants-06/results.json,
plants-07/results.json and plants-12/results.json. Source-only probes are
separately labelled; they are not promoted to semantic tests.

| HW-SPEC | Function(s) | Test / check | Plant and real result; limit |
| --- | --- | --- | --- |
| K1 | notes::generate_note, sample_digest, salt_with | k1_independent_draws_k4_protocol_owner | Salt replaced by owner: FIRE/PASS (06). Independence of the OS source is a trust obligation. |
| K2 | notes::canonical_draw, sample_m31 | k2_full_31_bit_law_rejection | 30-bit mask: FIRE/PASS (06). Finite boundary checks, not statistical evidence. |
| K3 | notes::generate_with, salt_with | source-probes K3/C3 | Named lane selector plant FIRE/PASS in source probe only. General absence of secret-conditioned filtering not formally established. |
| K4 | protocol derive_owner_key | k1_independent_draws_k4_protocol_owner | Identity instead of protocol derivation: FIRE/PASS (06). One-wayness not proved. |
| K5 | spend::project_publication; no RPC/logging API | b3_unused_keys_order_and_audit_not_projected; pinned_deposit_publishes_opening_despite_k5 | Projection tested, but K5 overall BLOCKED: pinned AS8D publishes owner and salt. No conforming deposit assembly provided. |
| K6 | notes::seal_note, delivery::terminal_with_delivery; unchanged envelope/carrier | inherited HPKE known-answer/negative scans, k6_delivery_binds_note_commitment_and_pair_slot, k6_transfer_encrypts_two_distinct_slots | Wrong HPKE info: FIRE/PASS (07); wrong change slot: FIRE/PASS (12). Independent reference verified legacy vector then derived pinned AAD/tag. Actual transaction submission untested. |
| K7 | Random::fill -> getrandom; sample_m31 | k7_rng_failure_aborts | Dropped RNG error: FIRE/PASS (06). OS failure is injected through private trait. |
| K8 | README scope and retention contract | documentation review | Named exclusions retained. No planted runtime test; storage/compromise/side channels remain excluded, not established. |
| B1 | terminal::terminal_instruction, delivery::terminal_with_delivery | b1_b2_exact_request_hints_account_layout; inherited carrier binding tests | Wrong proof account: FIRE/PASS (06). Layout checked on fixtures. Full B1 BLOCKED on raw nonce vs upload address conflict; no upload transaction sequence. |
| B2 | canonical Pool hint helper | b1_b2_exact_request_hints_account_layout | Flip current-page bump: FIRE/PASS (07). Pool helper uses find_program_address; no independent formal PDA proof. |
| B3 / B3' | private ProofArtifact and projection | b3_unused_keys_order_and_audit_not_projected | Force first key for every success: FIRE/PASS (07). Artifact-field leak plant fires in source probe. No broadcast trace or attempt-index privacy theorem. |
| R1 | PreparedSpend::prove -> OS publication entry once | r1_invalid_attempt_counts_have_no_artifact; one-call source probe | Accept mismatched index/count: FIRE/PASS (07). Eight-attempt loop itself reused unchanged; not re-proved or exercised with a new full proof. |
| R2 | fallible fresh_nonce_keys, fallible publication, no transport | r2_rng_failure_has_no_artifact | RNG-error fixture returns no keys; same error-dropping plant covered by K7. Prover-failure-to-network composition not tested; no network API exists. |
| P1 | charge_call, PreparedSpend::prove | p1_explicit_finite_budget | Do not decrement budget: FIRE/PASS (06). Fresh call path inspected. No chain-failure/re-proof end-to-end run. |
| P2 | private immutable PreparedSpend/ProofArtifact request; terminal binding | p2_changed_pool_fails_binding | Remove pool-program binding: FIRE/PASS (06). No API changes destination/amount on an artifact; changed destination proof invalidity not newly tested. |
| E1 / E1' | fresh_nonce_keys | e1_e1_prime_independent_keys, e1_reuse_aborts_without_retry | Fixed repeated draw: FIRE/PASS (06). Eight raw OS bytestrings supplied per call. BLOCKED as upload-account addresses: pinned upload authenticates seed-derived addresses only. |
| E2 | DeviceLedger + pinned NonceLedger/StdFs | e2_missing_ledger_is_not_recreated; e2_exclusive_lock_and_no_redirect; e2_durable_reservation_global_and_partial | Remove path check: FIRE/PASS (06). Duplicate across statement and partial crash record refused. Runtime OS guarantees, directory stability during call, anti-rollback and one ledger per device remain operational assumptions. Full owner-approved privacy-statement wording was not found in supplied snapshots beyond HW-SPEC's reference. |
| E3 | concrete prove_for_publication_os wrapper | source-probes R1/E3; client-features.txt | Deterministic-entry-name source plant FIRE/PASS only. Actual prover call and external entropy boundary not exercised in these tests. |
| C1 | positive_value; PreparedSpend constructors | c1_zero_value_rejected | Remove zero guard: FIRE/PASS (06). Upper bound also checked in code. |
| C2 | salt_with, accepted_commitment | c2_zero_sentinel_resamples_only_salt | Bypass sentinel check: FIRE/PASS (06). Injected hash returns zero once, then success; owner/value/asset remain fixed. |
| C3 | only public limb-7 salt conditioning | c2_c3_public_sentinel_only; source-probes | Sentinel shape test PASS; lane-selector source plant FIRE/PASS. Conditioned law and RR transport remain unproved. |

OPEN-B: account order is resolved by the pinned Pool source and implemented;
upload sequencing cannot meet literal E1' with that pin. OPEN-P: explicit finite
max_calls, proposed application default 1 (no automatic re-proofs). Neither is
an owner-approved spec change in this record.
