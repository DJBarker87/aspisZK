# Verifier Refinement Fixture and Non-Vacuity Port to V2-PIN-5 (`REFINE10`)

We ported the sixteen remaining staged verifier-refinement targets listed in [REFINE9.md](REFINE9.md) from V2-PIN-3 (`ASPIS5FG`) to V2-PIN-5 (`ASPIS5F5`, Option B3 explicit occupancy bit with Faerie Gold D1 included, `AspisV2/Funs.lean` `323ccaad`, verifier ELF `72256713`, Pool ELF `48502802`, `AspisV2Prover/Funs.lean` `6dd16b61`, `AspisV2Pool/Funs.lean` `5b6689ea`). We also fixed `docs/v2-128/refine/online_sources.py` so that it emits `OnlineRoots`, `OnlineSlices`, and `OnlineReports` directly without hand shims. Across a fresh isolated build workspace on `BUILD_HOST` that reused `v2-port5b-r2-20261221/lib` read-only alongside `bchlink.zCi22z5M/lib` and the pinned Aeneas/Mathlib tree (with zero mixed pins on `LEAN_PATH`), all 373 compiled modules exited with status `0`, zero `sorry` warnings, zero swaps, and peak resident set size at or below `6,826,160` KiB (`6.51` GiB). The full machine-readable receipts are recorded in [refine/refine10-receipts.tsv](refine/refine10-receipts.tsv) and the `#print axioms` output is recorded in [refine/refine10-axioms.txt](refine/refine10-axioms.txt).

## Fixtures and Generator Changes

Both fixture proofs come directly from the recorded V2-PIN-5 chain fixtures in `docs/v2-128/b3replay/chain-fixtures/`, each 65,372 bytes with `ASPIS5F5` magic (`byte6 = 70`, `byte7 = 53`) and a 2,037-byte statement:

- Withdrawal: `step3_withdrawal_C1_to_C2.proof.bin` (SHA-256 `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f`), statement `step3_withdrawal_C1_to_C2.statement.bin` (`b5471730...`), `output_lane = 3`, `anchor_sequence = 1`, `append_index = 1 -> 2`, `asset = 77`, `amount = 250`, `fee = 37`, 1,263 oracle queries (190 transcript, 63 leaves, 1,010 parents), sibling tables `330`/`330`/`290` with 17 zero-digest padding slots each, and 21 distinct query indices starting `[929484, 980561, 913697, ...]`.
- Transfer: `step2_transfer_A_to_R_C1.proof.bin` (SHA-256 `8434fcae4683369229630444e47140101702ef4ebbfec5c4aa0aa55b50c4a071`), statement `step2_transfer_A_to_R_C1.statement.bin` (`9b7d7a95...`), `output_lane = 2`, `anchor_sequence = 0`, `append_index = 1 -> 2`, `asset = 77`, `fee = 37`, and 1,254 oracle queries.

We kept `docs/v2-128/refine/fwd8/SPL-withdrawal-fee37.bin` and `docs/v2-128/refine/rev/{withdrawal,transfer}.bin` untouched.

To replace hand shims for `OnlineRoots`, `OnlineSlices`, and `OnlineReports`, we updated `docs/v2-128/refine/online_sources.py` to create the output directory when missing and to fall back to `namespace V2.Refine` when slicing `ParseRows.lean` (which no longer contains `end V2.Sound.RO.Exchange`). Running `python3 -B docs/v2-128/refine/online_sources.py` emits all 13 `Online*.lean` modules directly, and `OnlineRoots`, `OnlineSlices`, and `OnlineReports` compiled cleanly from that generated output.

For the fixture and non-vacuity modules, we updated `fwd8/RealOrder8.lean` and `fwd8/Fixture8.lean` to load `step3_withdrawal_C1_to_C2.proof.bin` with the updated sibling counts (`330`/`330`/`290`, pad `17`) and `ASPIS5F5` header; `fwd8/Withdrawal8.lean` required no source edits. We added `iff/gen_pin5_nonvacuity.py` to emit self-contained `iff/NonVacuity.lean` and `iff/TransferNonVacuity.lean` from `b3replay/replay_data.py`, including real 32-byte pool and delivery addresses, `P7/Validation.lean` (`paymentValid`, `transitionValid`, `canonicalTree`) checks, and self-contained `fixtureScanBlocks` / `fixtureResidues` / `fixtureIndices` proofs without depending on the old PIN-3 `rev/FixtureScan.lean` values. We updated `iff/gen_pin3_trace.py`, `iff/gen_pin3_merkle.py`, and `iff/gen_pin3_algebra.py` for the V2-PIN-5 withdrawal (`1,263` queries, `1,010` parents, `138` edges from `Payment.Pin3.edges`, `213` active rows, `occupancyB3` on row `1017`, inactive rows `1018` and `1019`, tweak `0x41531006` and explicit lane `22` on blocks `4` and `33`, `domainWord` `0x41530007` on block `29` lane `0`, `amount = 250`, `append_index = 1`, and no `recSaltOffNat` offset). During generator validation, Python cross-checking against `b3replay/terminal_witness.py` caught block `29` having been placed in `pay_fixed` / `payFixedB` instead of only setting `payChunkN 29 = 0`; correcting both matched `d1sound/Base.lean` and `terminal_witness.py` with zero differences across all 1,024 rows and 24 packed lanes, matching `wd["sem_steps"][-1] = (52268780, 899274755, 1376949389, 1227873157, 1037012935)`.

In `iff/Pin3Trace.lean` and `iff/AcceptingFixture.lean`, we updated the initial transcript key length from `2139` to `2143` (and `Pin3Trace`'s frame exclusion from `2107` to `2111`) to match V2-PIN-5's 74-byte `P5.Grammar.header`, and updated `fwd8/TraceFromClean.lean` lines 887 and 917 from `header.length = 70` to `74`. In `iff/Pin3ParseNodes.lean`, we updated sibling padding from `9` to `17`, replaced `Rev.Withdrawal.*` references with `fixtureScanBlocks` / `fixtureIndices` / `fixture_stopsMinimal_scan`, and added a symbolic `partial_scan_extend_21` lemma extending the 21-draw scan to `23` (`8 * fixtureStops.scan + 7`) and `64` draws without kernel reduction timeouts. In `iff/Pin3Algebra.lean`, we ported `evalF_payValNat`, `payVal_zero_of_not_active`, and `evalF_atSlotNat` to `Payment.paymentD1`, `occupancyB3`, `domainWord`, `138` edges, and zero offset. In `iff/Referee/IffProbe.lean`, we aligned `badPub_not_statementValid` with the real pool address prefix byte `0x22`, updated `fixture_order_not_sorted` to draws `1` and `2`, and brought `probe_wireMiss_iff_exact`, `probe_modelExtracts_implies_fwd8_extractsAt`, and `probe_adaptiveIffFailure_from_publicMatch_bound` in line with `Payment.Pin3.relation`, `V2Model.D1AirRelation`, and `orderedScaledRunExtractable_pin3`. `iff/Referee/BchDischargeProbe.lean` compiled cleanly with no edits.

## Campaign `Forward` and `Audit` under Option B3

Under V2-PIN-5 Option B3 (`AspisV2/Funs.lean:29912-30025`), `PaymentPublic24.validate` removed the `cm[9] != 0` non-empty sentinel checks (`V2Model.NonEmptySentinel`) and enforces `fee_amount < VALUE_LIMIT` together with `(fee_amount = 0) ↔ (fee_payout_token_account = 0)`. In `docs/v2-128/campaign/Forward.lean`, we removed the superseded `nonEmptySentinels_*` lemmas and proved `feeChecks_of_validate` and `feeChecks_of_source` for `FeeChecksOk`. Because `TopForward8.emitted_accepts_v8_library4` concludes with `Pin3.orderedScaledOnlineAccepted` (matching `model/Bridge/Batch.lean`'s `Pin3.acceptedAt`, rather than the pre-D1 `campaign/Batch.lean`), `Forward.lean` continues to import `model.Bridge.Batch` and defines `acceptsB3` (omitting `V2Model.NonEmptySentinel`), `recoveredB3`, and `recoverBatchB3` directly from `Pin3.runExtract`, `Dense.extract_d1`, `Payment.Pin3.extractTrace`, and `Payment.spendD1`. We could not modify `model/Bridge/Batch.lean` because it sits outside `docs/v2-128`; its legacy `V2.Campaign.Pin3.accepts` predicate therefore still carries `V2Model.NonEmptySentinel`, whereas `Forward.lean`'s `toOffer`, `recoverBatchB3`, and `emitted` prove extraction and cost bounds without it.

## Measured Compilation Receipts

All compilations ran single-file via `lean -j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` on `BUILD_HOST` using `LEAN_PATH` ordered with the fresh scratch `lib/` first, `v2-port5b-r2-20261221/lib` read-only, `bchlink.zCi22z5M/lib`, and Aeneas/Mathlib. No `sorry` occurred in any compiled module, and every run recorded `0` swaps. The table lists measured results for the key targets; the full 373-module log table is in [refine/refine10-receipts.tsv](refine/refine10-receipts.tsv).

| Module | Status | Wall (s) | Peak RSS (KiB) | Swaps | Sorry | Printed axioms |
| --- | --- | ---: | ---: | ---: | --- | ---: |
| `OnlineRoots` | ok | 2.71 | 4,300,556 | 0 | no | 8 |
| `OnlineSlices` | ok | 7.25 | 4,929,632 | 0 | no | 9 |
| `OnlineReports` | ok | 11.73 | 4,320,612 | 0 | no | 12 |
| `fwd8.TraceFromClean` | ok | 6.55 | 3,858,368 | 0 | no | 12 |
| `fwd8.OrderedScaled` | ok | 13.03 | 3,819,408 | 0 | no | 11 |
| `fwd8.RealOrder8` | ok | 3.06 | 4,480,444 | 0 | no | 5 |
| `fwd8.Fixture8` | ok | 11.91 | 4,736,024 | 0 | no | 9 |
| `fwd8.Withdrawal8` | ok | 2.88 | 4,889,888 | 0 | no | 4 |
| `iff.NonVacuity` | ok | 20.13 | 5,236,244 | 0 | no | 14 |
| `iff.TransferNonVacuity` | ok | 19.60 | 5,233,876 | 0 | no | 9 |
| `iff.Pin3TraceData` | ok | 33.54 | 4,653,432 | 0 | no | 0 |
| `iff.Pin3Trace` | ok | 31.39 | 5,125,340 | 0 | no | 6 |
| `iff.Pin3MerkleData` | ok | 18.38 | 5,738,264 | 0 | no | 0 |
| `iff.Pin3ParseNodes` | ok | 30.30 | 6,826,160 | 0 | no | 6 |
| `iff.Pin3AlgebraData` | ok | 160.21 | 6,497,696 | 0 | no | 0 |
| `iff.Pin3AlgebraCore` | ok | 22.38 | 4,996,848 | 0 | no | 12 |
| `iff.Pin3Algebra` | ok | 35.36 | 4,971,180 | 0 | no | 3 |
| `iff.AcceptingFixture` | ok | 3.84 | 4,797,204 | 0 | no | 11 |
| `iff.Referee.IffProbe` | ok | 33.36 | 4,963,316 | 0 | no | 14 |
| `iff.Referee.BchDischargeProbe` | ok | 2.35 | 4,515,948 | 0 | no | 8 |
| `Forward` | ok | 2.61 | 4,714,948 | 0 | no | 4 |
| `Audit` | ok | 1.72 | 4,673,584 | 0 | no | 5 |

The scratch workspace on `BUILD_HOST` was deleted after copying receipts and axiom logs back to the repository.

## Axiom Audit

We confirmed zero occurrences of `sorryAx` across [refine/refine10-axioms.txt](refine/refine10-axioms.txt). The algebraic and trace certificates (`fixture_cleanTrace`, `fixture_parseProof_some`, `fixture_stopsMinimal`, `fixture_nodesOrd`, `fixture_distinct`, `fixture_first`, `fixture_second`, `fixture_check`, `fixture_readG_claims_0`, `fixture_readG_claims_1`, `final_poly_ne_zero`, `fixture_semantic`, `fixture_final`, `fixture_acceptOrd`, `fixture_wireAcceptance`, `fixture_modelAccepted_true`, `frozenTrace_no_extract`, `wireMiss_on_frozenTrace`), `V2.Campaign.feeChecks_of_validate`, `V2.Campaign.recoverBatchB3`, `V2.Campaign.sound`, `V2.Campaign.Checks.{joint,numeric,redirectWithWitness}`, and `probe_modelExtracts_implies_fwd8_extractsAt` depend only on `[propext, Classical.choice, Quot.sound]` (with `frozenDigest_injective` omitting `Classical.choice`). The pure verifier theorems (`fixture_verify_iff_model_recorded_pure`, `transfer_verify_iff_model_recorded_pure`, `fixture_true_iff_true`, `fixture_reject_empty_trace`, `fixture_reject_mutated_c1_root`, `verifierWireFailure_inhabited`, `probe_adaptiveIffFailure_from_publicMatch_bound`, `feeChecks_of_source`, and all eight `BchDischargeProbe` theorems) add only Aeneas allocation axioms (`alloc.collections.TryReserveError`, `alloc.vec.Vec.try_reserve_exact`) and zero `solana_hash` axioms. Only theorems mentioning the uninstantiated syscall dispatch (`OnlineReports`, `state_supplied`, `prepared_supplied`, `withdrawalFailure_on_frozenTrace`, `withdrawalFailure_inhabited`, `probe_pureDispatch_defeq`, and `V2.Campaign.emitted`) carry `solana_hash.{Hash,Hash.to_bytes}` and `solana_sha256_hasher.hashv`.

## Security Status and Remaining Obligations

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical security without grinding within 1,300,000 CU for verification and settlement in one transaction. This work proves verifier-refinement non-vacuity, genuine rejections, and `Forward`/`Audit` fee-check and Option B3 recovery theorems on V2-PIN-5, and does not close the separate remaining obligations: updating the upstream `model/Bridge/Batch.lean` `V2.Campaign.Pin3.accepts` definition outside `docs/v2-128` to drop `V2Model.NonEmptySentinel` if callers import `model.Bridge.Batch` directly, reconciling any pre-D1 `campaign/` checks with Option B3, and closing the repository's remaining >128-bit classical security derivation items outside this refinement fixture port.
