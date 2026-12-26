# PIN-6 pool theorems with client R13

The [single-payment theorems](../CLOSEOUT7.md) supersede the statements in [Pool6.lean](Pool6.lean). I retained the original proof files and receipts for the [audit](../AUDIT6.md). The retry and browser dependencies below also enter the new proofs.

## What is random in each field

For `funds`, `resistance` and `privacy` we use the same experiment law. We require the initialisation, physical history, SDK and verifier call conditions in `GenesisExecutedVisibleRuntime` and the chronological note and hash conditions in `GenesisOrderedNoteContext`. The wallet conditions include correct inputs, fingerprints and tree, uniform coins, coverage of queries, pointwise equality of the recorded observation law with the wallet drive, a sublist of the query log and durable publication. Device and verifier allocation success are premises.

We apply the PIN-6 compilation of `v2_theoremA5_pin5` to that history. For redirect resistance we apply `real_wallet_marginal_close10` to the joint distribution of keys and observations. We bound the probability of a redirect by the probability of an offer redirect on the projected view. We compare the latter with the ideal view, then with the finite tape simulator, and charge a key guess or a nullifier clash on that tape. Thus [redirect_of_wallet](Redirect6.lean) needs neither a separate `E.Coupling` nor equality of the oracle log with a particular serial execution. With `t = Campaign.work Npriv Qpriv k U`, the bound is

    ε + 1369 Npriv (Qpriv + 1124 Npriv) / radix
      + oracleCost (Qpriv + 1124 Npriv) + 2 min(1, t / 2^128),
    ε = 620901 / 10^45 + 2^(-211).

We use `wireAccounted`, `OwnerNfPreLevel` and `NullifierCRLevel` for the last term. We charge the wallet distance ε once. For privacy alone we obtain distance at most ε, with ε strictly below 2^(-130).

For `page` we quantify over browser clients for the same family. In [Browser6.lean](Browser6.lean) we reduce the emitted Rust execution with an oracle digest to the framed drive and apply `clientTen` in `R3.FieldOrder.layout`. The observer receives the full framed body. We require successful preparation of the same fixed request, statement, trace, hints and carrier on every oracle, durable publication and `Wrap4ProofVerified` for each receipt. The last predicate requires length 65,372 and successful verification for a successful result with index below eight. We proved `wrap4ReceiptPasses_real_witness` for the recorded withdrawal with expiry zero under verifier allocation success. The generic encoding lemma writes all four expiry bytes, including for nonzero slots.

The simulation uses the same framing parameters. To infer secrecy of information outside the transcript one must account for what those parameters disclose. The pointwise host equality `emittedBrowserExecuteHostFramedDrive_eq_ro` applies when the host agrees with the particular oracle. We use the digest parameter in the random experiment. Requiring a single fixed implementation to equal every possible oracle would make the hypothesis untenable.

For `fresh` we fix any key vector and any payment index in the run and start a fresh table and uniform master seed. We reuse the family's honest input facts via `atKey`. In [Retry6.lean](Retry6.lean) we derive `RefinesAttemptAt` from the balanced guard decision and arithmetic refinement. The schedule uses the real index and seed derivation. For a live row the private draws succeeded and preceding attempts rejected. The pool field retains only the first conjunct of `pinned_row_refines`. A publishing guard requires a successful result, while a rejecting guard allows either rejection or success. The separate second conjunct requires `Transcript` on a scan abort. The oracle version is `wallet_row_refines`. The translated schedule follows in `pinned_row_refines` under pointwise host and fast hash fidelity. We need no claim about unused rows or an arbitrary vector of independent challenges.

We use the stopping law and rare event bounds of FIX11 for the distributional step. In `fresh_bound` the probability of `AttemptsExhausted` is below 42078/10^13. With `VPub.commonCaller_pubV` for the same payment and its canonical slices, the probability of no driver output accepted by `verify_unobserved_with_slices` is bounded by

    (897443 / 10^7)^8 + 8 / 2^70 + ε + 620901 / 10^45 + 2^(-179)
      < 4208 / 10^12.

This inequality concerns a single fresh call. The `expiry` field is a deterministic implication for every successful ASQ2 entrypoint call. Its clock slot is at most the decoded expiry. Neither field assigns a probability to submission, landing or settlement.

## Reproducing the focused checks

The proofs are at `a4cc253734ebcfe65a9cced3ce4074af0ef3ae58`. For the R13 emission use a fresh copy of the client checkout at `5f86b572a7a`, including the wallet crates and tools under `docs/v2-128`. Set `ASPIS_TOOLS_BIN` to the directory of tools in `extract/tools.sha256`. The following commands run from the root of the disposable copy on BUILD_HOST. The sed substitution limits the old recipe to two jobs in that copy.

```sh
set -eu
v=docs/v2-128
python3 -B "$v/pin18/v2_pin6.py" . --mode client --wasm-integrity sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8=
python3 -B "$v/pin20/v2_wallet13.py" .
python3 -B "$v/xclient6/closure_check6.py" . --manifest-only
sed -i 's/JOBS=3/JOBS=2/g;s/--jobs 3/--jobs 2/g' "$v/wrap4/emit_v2_wrap4.sh"
SRC_DIR="$PWD" OUT_DIR="$PWD/../em" bash "$v/wrap4/emit_v2_wrap4.sh"
```

We measured 405 functions and normalised LLBC SHA-256 `435289e220e28698ecbd4b3506f443c9279c9b203a2601d3722e3857fba6008d`. Charon exited 0 in 118.73 s with peak RSS 726,708 KiB. Aeneas exited 0 in 17.58 s with peak RSS 818,224 KiB. Both ran with swap disabled and zero swaps. [raw.sha256](raw.sha256) identifies the four outputs.

Use the parent of that copy as a fresh working directory with `em` present. Set `C` to the absolute path of this directory of proof scripts in the proof checkout. Export `REPLAY` for the [REDO6](../REDO6.md) output at `99a3fd1974ded7546480c4af01f661030b7d5a00`, together with its `BCHLINK_LIB`, `AENEAS_LEAN` and `LEAN_BIN_DIR`. The name `pin5_base` in that replay denotes the base built with `compiled6.sha256`. We check all four imported translation hashes, the driver and the replay revision before using those objects through LEAN_PATH.

```sh
python3 -B "$C/stage.py" em
python3 -B "$C/verify.py" --src src
bash "$C/check-one.sh" Bounds
```

The final command checks the first file. Continue through [SELECTION.tsv](SELECTION.tsv) in order, replacing dots with slashes in module arguments. Each invocation runs only one file with Lean 4.36.0-rc2, one thread, MemoryHigh 6 GiB, MemoryMax 8 GiB and MemorySwapMax zero. The 15 successful checks took 67.31 s in sum, with maximum peak RSS 5,466,232 KiB and zero swaps. After compilation use `python3 -B "$C/collect.py" . "$REPLAY" evidence` for the focused tables. Fourteen driver audits come from the matching REDO6 log. The other 115 come from the new logs.

Run `python3 -B "$C/verify.py" --out combined` to write the complete selection and per-theorem axiom lists in a new directory. The script checks the receipts, ledger order, axiom sets and [combined hashes](combined.sha256) without running Lean. It keeps separate source revisions for both groups of receipts. In [HEADLINES.tsv](HEADLINES.tsv) only the two driver fill lemmas add `getrandom.error.Error` and `getrandom.fill` to the REDO6 set, and only `client_wallet_driver_non_s2` adds `wallet_driver.invoke` and `wallet_driver.reserve_seed`. All four are existing externals. Each pool theorem uses exactly the original 86 names.
