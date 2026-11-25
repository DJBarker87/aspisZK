# WALLET-2 conformance record

Status: target not yet established.

Requirements: HW-SPEC at future-version `f87bf7fd10b`, blob
`db55fc8106693a2e929a7b027e91c78de2e1e3e0`, including section 10's K5′ and E1″.
`FIRE/PASS` means a compiled mutation failed an assertion (exit 101), then the
restored source passed (exit 0). Mutation scripts, hashes and individual logs
are in `plants-*/`; these finite tests establish neither a randomness law nor
source refinement. W1 means the unchanged predecessor's recorded plant in
[`../wallet-1/CONFORMANCE.md`](../wallet-1/CONFORMANCE.md), not a new replay.
There are 18 new compiled plants, in addition to W1's 16. Source/document probes
in `source-checks.json` are explicitly weaker and are not compiled plants.

| Item | Implementation and test | Plant evidence; remaining qualification |
| --- | --- | --- |
| K1 | `notes::generate_note`, `sample_digest`; `k1_independent_draws_k4_protocol_owner` | W1 salt=owner FIRE/PASS. OS independence remains trusted. |
| K2 | `canonical_draw`, `sample_m31`; `k2_full_31_bit_law_rejection` | W1 30-bit mask FIRE/PASS. Full canonical boundary/rejection tests; no statistical proof. |
| K3 | `generate_with`, `salt_with`; `k3_no_lane_conditioning_on_first_draws` | 18: actual lane-conditioned retry FIRE/PASS. Local notes drawn once without lane selection. |
| K4 | Pinned `derive_owner_key`; K1 test | W1 identity substitution FIRE/PASS. One-wayness is a separate RR obligation. |
| K5 / K5′ | `deposit::deposit_instruction`, private artifact projection; `k5_prime_k6_deposit_public_opening_and_encrypted_payload`, `k5_prime_pinned_deposit_publishes_opening` | 13: suppress public owner FIRE/PASS. Deposit opening deliberately public. Actual signed transactions scanned for nullifier keys and nondeposit salts; none found. General leakage absence is unproved. |
| K6 | `envelope`, `delivery`, `deposit`; known-answer, wrong context/key/tag, commitment, pair-slot tests | W1 wrong info and change-slot FIRE/PASS; 13 deposit ciphertext FIRE/PASS. Independent RFC9180 reference decrypts ten recorded payloads, recomputes commitments; wrong-tag and wrong-position plants FIRE before each PASS (`public/payload-audit.json`). Includes locally recorded preflight failures, not ten accepted payments. |
| K7 | OS-only `Random`, propagated errors; `k7_rng_failure_aborts`, `e1_rng_error_each_draw_aborts_without_fallback` | W1 ignored RNG error FIRE/PASS; 35 error swallowed at base/seed generation FIRE/PASS (nine injected draw sites). |
| K8 | Crate README names storage, compromise, side channels, recipient leakage exclusions | Source/document removal probe FIRE/PASS only. No runtime plant can establish these exclusions as security guarantees. |
| B1 | `terminal`, `submission::submit`, `SelectedUpload::{create,writes,close}`, `signed_transaction`; submission/order/readback/refund tests | W1 wrong proof account FIRE/PASS; 13 corrupt readback, omitted CLOSE, resource acceptance FIRE/PASS; 28 wrong recent slot, 30 wrong registry account role, 32 insufficient heap FIRE/PASS. Actual pinned Pool/verifier accepted transfer and withdrawal. No production history-page provisioning path demonstrated. |
| B2 | Pinned canonical PDA/bump helper; `b1_b2_exact_request_hints_account_layout` | W1 flipped bump FIRE/PASS. Actual canonical registry V2 and entry PDAs derived from profile/release. SDK/PDA correctness external. |
| B3 / B3′ | `project_publication`, private non-cloneable artifact, selected-only LUT and upload | W1 wrong selected projection FIRE/PASS; 13 unused address appended to upload bytes FIRE/PASS. Every recorded signed transaction inspected for all unused seeds/addresses; scan after benchmark includes unpublished benchmark calls. No unused arrays exported. Off-device proof timing evidence contains no nonce index or audit/mask/salt records. |
| R1 | `PreparedSpend::prove` calls concrete OS publication entry once; `r1_invalid_attempt_counts_have_no_artifact` | 35 count/index-guard deletion FIRE/PASS, using correctly bound keys so another guard cannot mask the defect. The eight-attempt loop is pinned and unchanged; this lane does not re-prove its cap. |
| R2 | Fallible prover before transport; `r2_real_os_entry_nonce_refusal_has_no_publication`, `r2_bad_binding_is_empty_public_transcript` | 13 premature funding FIRE/PASS. Real pinned OS entry refuses a pre-reserved nonce; no artifact or RPC exists on that path and budget is consumed. This is not an eight-rejection campaign. Public failure transcript is empty for this call; finalized on-chain rejection is separately recorded below. |
| P1 | Explicit `max_calls`, `charge_call`; `p1_explicit_finite_budget`, `p1_finalized_rejection_refunds_but_unknown_outcome_retains` | W1 budget nondecrement FIRE/PASS; 13 unknown outcome treated as rejection FIRE/PASS. Actual failed terminal then fresh proof for byte-identical request; retained bases differ. One funding approval per entry call, so the one-approval-per-payment UX across re-proofs remains open. |
| P2 | Immutable request/compilation, consumed artifact, `terminal_with_delivery`; `p2_changed_pool_fails_binding` | W1 removed pool binding FIRE/PASS. No API mutates amount/destination on an artifact. A new request requires a new constructor/proof. Formal destination-change theorem remains open. |
| E1″ | `CallKeys::fresh/draw`, `seed_symbol`, `RetainBase`, `SelectedUpload`; seed-law, alphabet, collision and draw-failure tests | 13 fixed base, biased alphabet, duplicate acceptance and unused-wire leak FIRE/PASS. Exactly one OS base and eight independent 32-character alphabet64 seeds per call; only selected account created. Actual CLOSE/refunds confirmed; all keys retained. Privacy lead's review of the changed law remains external. |
| E2 | `DeviceLedger` + pinned sync-durable `NonceLedger`; missing/exclusive/no-redirect/partial-record tests | W1 path-check removal FIRE/PASS. Same device ledger for wallet and direct calls. Operational no-rollback, one-device exclusivity, OS sync semantics and path stability are documented assumptions; source/document plant only for their disclosure. |
| E3 | Concrete `RealR1_client::prove_for_publication_os` | Deterministic-entry source substitution FIRE/PASS only. Real OS entry exercised by all E2E and paired calls, plus refusal test. OS entropy independence/external implementation is not proved. Resolved features in `public/client-features.json`; no trace/phase observer. |
| C1 | `positive_value`, note/spend/deposit constructors; `c1_zero_value_rejected` | W1 removed zero guard FIRE/PASS; canonical upper bound checked. |
| C2 | `accepted_commitment`, `salt_with`; `c2_zero_sentinel_resamples_only_salt` | W1 sentinel bypass FIRE/PASS. Only salt changes; owner/value/asset held fixed. |
| C3 | Only public limb-7 sentinel conditioning; `c2_c3_public_sentinel_only` | 18 extra commitment filter FIRE/PASS. Conditioned sampler's probability law and RR transport remain unproved. |

The full release unit run is `WALLET2-final-tests-40`: 42 passed, exit 0.
No unchanged full regression was repeated afterward. `broadcast_supported()`
remains fail-closed: G-SIZE has failing individual pairs, G-SPEC is finite and
operationally qualified, and the fresh production page path remains unresolved.

The public failure/re-proof is slots 1232 → 3043: the failed terminal exhausted
its deliberately tiny compute budget; the later terminal accepts the same
320-byte request hash `416710e32cd72a4f449fce55efe7cddd6b651d96b6dc3163776e6acee3426c46`.
The public transaction bytes, upload writes, fees, closes and refunds are retained
along with finalized metadata in `public/`. Transport/preflight errors are
distinguished from finalized rejection; ambiguous outcomes preserve accounts
and authority for reconciliation. The final slot 4087 is withdrawal.
