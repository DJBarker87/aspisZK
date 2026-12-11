# Checking Aspis in fifteen minutes

Run `./review.sh` from the repository root with Python 3.10 or later and stable Rust. Cargo fetches the dependencies on the first run. You can leave it compiling while you read the [soundness theorem](proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean#L194-L204).

## Which verifier runs on devnet?

For the [devnet build](build/programs/build-programs-devnet.sh#L32-L55), use the [`aspis` features](programs/r1-cost-probe/Cargo.toml#L17-L41). Follow the [instruction](programs/r1-cost-probe/src/lib.rs#L74-L88) through the [pool adapter](programs/r1-cost-probe/src/r1_pool_adapter_owned.rs#L575) to [`verify_unobserved`](crates/aspis-r1-cost-probe/src/one_tx.rs#L930-L970). Compare it with the [Aeneas translation](proofs/extracted/relayer-base/verifier/src/AspisX1/Funs.lean#L25747-L25770). The older experiments under `history/` and the profiling entry point are outside this path.

Only the pool program still has an upgrade authority. Check the [devnet accounts and program hashes](review/README.md#devnet-authorities) with `python3 review/authorities.py`.

## Verify a payment

I generated a [transfer](review/transfer.packed.bin) and a [withdrawal](review/withdrawal.packed.bin) from public test data. Each proof occupies 55,815 bytes. In the [test](crates/aspis-r1-cost-probe/examples/review.rs#L9-L32) I call the [same Rust function](crates/aspis-r1-cost-probe/src/one_tx.rs#L930-L970) as the [Solana program](programs/r1-cost-probe/src/r1_pool_adapter_owned.rs#L575). The command tests both proofs, first with the baseline verifier and then with the [optimised arithmetic and Merkle checks](crates/aspis-r1-cost-probe/Cargo.toml#L16-L33). For each proof, both versions must reject the other payment’s statement, a missing final byte and a changed bit in an opening. See the [test matrix](review/README.md#test-matrix) for the browser, pool and Solana checks.

The times you see are medians of 31 calls on your computer. For the cost on Solana, compare the [devnet transaction](https://explorer.solana.com/tx/4QWi74gzmnDTzGzg3FjrT2CkEUc2L4qPE7xx7TQz14iQjeGtVLm4uvryi9AV5orPBexFqhnCTMaogaxpw6xSZhUY?cluster=devnet) with the [saved logs](review/devnet.json#L44-L56), or run `./review.sh --live`. The verifier used 1,148,227 of the 1,200,779 compute units for the withdrawal, including settlement. The relayer had already uploaded the proof. I measured the [cost of each operation](review/profile/README.md) separately in LiteSVM.

## Check the claims

| Claim | Where to start | What to check |
| --- | --- | --- |
| Knowledge soundness | [Failure event](proofs/soundness/rust-verifier/src/AspisBlitzRustEmbFinal.lean#L267-L282) and [translated Rust bound](proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean#L194-L204) | Count both the attacker's hash queries and the proofs submitted. Compare the collision term with the [model bound](proofs/soundness/verifier-and-pool/refine/AspisRRKSC5Final.lean#L24-L47). |
| Extraction | [Validity of a recovered witness](proofs/foundations/core/GSByteJointSpendExtractor.lean#L27-L41) | Read the [spend relation](proofs/foundations/relayer-updates/SpendRelation.lean#L42-L47), including the fee and change. |
| Honest-verifier zero knowledge | [Exact equality](proofs/privacy/certificates/AspisHVZK.lean#L166-L182) and [one payment](proofs/privacy/certificates/AspisHVZK.lean#L107-L118) | Compare the observations in the two experiments. Exact equality applies to the masked algebraic data. |
| Rust correspondence | [Acceptance](proofs/soundness/rust-verifier/src/AspisBlitzRustConvW5Caller.lean#L202-L208), [campaign comparison](proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean#L25-L42) and [translation recipe](build/proofs/emission/README.md#L3-L11) | Trace the verdict the attacker sees and the log the extractor uses. |
| 22 queries without proof of work | [Transcript](crates/aspis-r1-cost-probe/src/transcript.rs#L40-L60) and [sample without replacement](crates/aspis-core/src/r0_transcript.rs#L187-L227) | Follow a repeated index through the loop. Compare the [probability calculation](docs/verifier.pdf) with the charges for each hash and submission. |

You can read the [types and axioms from the cached Lean check](review/lean-audit.txt#L12-L81). For the other theorems and their hypotheses see [Coverage](docs/COVERAGE.md) and [Trust](TRUST.md). The [reproduction instructions](review/README.md) cover the import check, inspection of compiled Lean objects and a full project rebuild.
