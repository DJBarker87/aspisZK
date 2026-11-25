# Fresh-clone soundness runner

`stage.py` reads the specified manifest and source blobs from Git, checks every
SHA-256, and uses the manifest's canonical source for each module. The two
`AspisX1` emission classes are selected from the manifest, including the
previous-pin verifier. Other manifest entries must agree with the selection
table. `order.py` computes the dependency order and rejects missing imports or
cycles. `ORDER.tsv` is the order for the pinned manifest sources.

Stage into an empty local directory, run `order.py`, archive that directory,
and transfer it to an empty host WORK. Supply all host-specific inputs at
invocation; no machine is a default. The host runner rehashes all sources,
checks its environment identity, and uses only WORK objects and the specified
base package roots. Run `build.py --help` for its required arguments. Run
`--mode smoke` first and then `--mode all` only on success. Smoke compiles the
first 25 and the dependency cone of `AspisX1.Types`; the full run resumes from
verified successful receipts. A failure or low disk stops the run. Preserve
WORK, the slot wrapper's receipts and the driver log for inspection.

The wrapper is the shared RR-KS slot wrapper. Each compile is one scope with
MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, Lean `-j1 -M7000
-DElab.async=false`, and no additional `-D` option. The runner checks recorded
scope limits, source and object hashes, and zero reported swaps. It writes
`receipts.jsonl`, `disk.jsonl`, and per-attempt logs. After the full run it
runs the five checks and axiom queries as a separate capped audit.

This runner does not rebuild the base dependencies or establish their public
provenance; that is a separate base recipe. A successful run applies only to
the pinned source selection, toolchain, and supplied base.

To collect a finished or partial run on the host, use
`python3 collect.py --work "$WORK" --output "$EXPORT"` with this directory's
`collect.py`; copy the export plus `driver.log` and `driver.exit` back through
the existing secure transport. `RECEIPTS.json` contains the short per-module
receipts and aggregate compile wall time and maximum RSS. The audit output
contains both statements and axiom lines. Check the driver exit and failure log
before reporting success. The earlier `DRYRUN-REPORT.md` is historical: its
selection disagreement was resolved by the explicit manifest choice above.
