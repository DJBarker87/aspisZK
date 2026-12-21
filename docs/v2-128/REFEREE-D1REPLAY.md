# Independent referee audit of the linked PIN-4 verifier replays

**Verdict: PASS on the model-verifier replay and `AcceptedPair` claims, with three minor reporting corrections.** I audited commit `c924e49c02c` (`docs/v2-128/D1REPLAY.md` and `docs/v2-128/d1replay/`), which targets candidate [V2-PIN-4](V2-PIN-4.md) (Option D1). Every check required by the brief succeeded: the replayed bytes match the archived `chainfix` proofs byte-for-byte, all 2,535 random-oracle entries in the shared trace match real SHA-256 outputs with zero mismatches, `tAccepts` and `wAccepts` are closed theorems with no trivialising hypotheses, `acceptedPair` genuinely removes the nine fields of `Linked.AcceptedPair` while leaving the campaign-level premises explicit, `generate.py --check` matches all 40 generated Lean files byte-for-byte, and all 50 modules compile from an empty object directory inside capped `6G`/`8G` zero-swap scopes on `BUILD_HOST` with 159/159 axiom audits restricted to standard axioms.

Target not yet established. Overall classical security above 128 bits without grinding within 1,300,000 CU for verification and settlement after proof staging remains open. The audited theorems prove acceptance of two archived fixtures inside the Lean model verifier and supply the `AcceptedPair` component of `Linked.Witness`; they do not prove the remaining campaign hypotheses, multi-submission soundness over shared hash logs, the named collision and binding assumptions, or correspondence between the model and the compiled PIN-4 verifier, prover, and pool executables.

## 1. Fixture bytes, SHA-256 digests, and acceptance theorems

I checked `docs/v2-128/pin4/chain-fixtures.tsv` from commit `04c6181ea224057e652a7abdb7fd77b83e4b8309` (`archive/v2-128-chainfix`). In `docs/v2-128/d1route/fixtures.py`, the emitted `Blob` definitions unpack byte-for-byte to all four archived binaries: `transferStatement` (2,037 bytes, SHA-256 `c50f8436ea1939149028878378b136e2da88adda38ea20ccc74d3db00ef0ecc2`), `withdrawalStatement` (2,037 bytes, SHA-256 `05187698280a371edd219aaf37a9dee895d305e468f56a876b33ffd92ebece10`), `transferProof` (65,372 bytes, SHA-256 `1a8abaacd0eb3b0eb877b22e3b65c9283d8c975bdd1d499718bf6024c111d81b`), and `withdrawalProof` (65,372 bytes, SHA-256 `049373489fd484fbaaec6b48352c1e292a56a8d3c4580fd30fe5fa80090db25c`). The 16 unpacked subtrees `tSub0..tSub15` in `d1replay/TProof.lean` and `wSub0..wSub15` in `d1replay/WProof.lean` match those same two 65,372-byte proof binaries byte-for-byte, and `tProof_eq` and `wProof_eq` prove definitional equality (`rfl`) with `V2Model.D1Route.Linked.transferProof.data` and `withdrawalProof.data`. Likewise, `transfer_publicBytes_eq` and `withdrawal_publicBytes_eq` in `d1replay/Public.lean` prove equality between `Run.publicBytes` on the structured payment records and the archived statement bytes. The archived `chain_summary.json` records `verifier_elf_sha256` `ac8ac8494451d6fe5b600a7bb4bb6d621ebc33f183c1667576cd6b981e525fc0` and `pool_elf_sha256` `f1eb3289fa208abe5e587cad3df4109bcd1fa1959c87d2cf4f0dce578fa5db4f`, matching `pin_check4.sh`.

Because `Exchange.Trace` models a random oracle as a list of input-output pairs, I checked every entry of the concrete trace against `hashlib.sha256` in Python outside Lean. All 1,076 transfer Merkle queries, all 1,079 withdrawal Merkle queries, all 190 transfer transcript queries, and all 190 withdrawal transcript queries match real SHA-256 with zero mismatches. Across `d1replay/Merkle0.lean` through `d1replay/Merkle3.lean`, all 2,029 `MerkleEntry.branch` nodes match `SHA-256([0x52, 2] || left || right)` with zero mismatches, and all 126 leaf entries (42 `leaf546` and 84 `leaf194`) match the real leaf SHA-256 digests. Across `d1replay/TransData.lean`, all 380 `transDigVal` outputs match the real SHA-256 transcript digests in exact little-endian order.

Scanning all 50 `.lean` files in `docs/v2-128/d1replay/` finds zero occurrences of `sorry`, `axiom`, `opaque`, `admit`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`, `ofReduceBool`, or `trustCompiler` outside `#print axioms` lines. Both `V2Model.D1Replay.tAccepts : V2.Campaign.Pin3.accepts 2535 tr (offers 0)` and `V2Model.D1Replay.wAccepts : V2.Campaign.Pin3.accepts 2535 tr (offers 1)` are closed theorems taking no hypotheses. The `Pin3` namespace name is retained from `priv3/campaign3.py`, and the checks inside the replayed model do enforce Option D1: `tFmt_magic` checks the `ASPIS5F4` header, and `d1replay/Terminal.lean` unfolds `Pin3.payment` to `Payment.paymentD1` with 141 copy edges. Every conjunct of `V2.Campaign.Pin3.accepts` (`Payment.validate`, log consistency, `Run.Recorded`, `readCoins`, leaf recovery, `parseProof ≠ none`, `traceScanTuple`, `Run.Nodes`, claim equalities, 10-round semantic sumcheck, distinct out-of-domain points, both fold checks, residual vanishing, 6-round final sumcheck, change sentinel, and enabled recipient sentinel) is proved directly on the concrete offers and trace.

## 2. `secureD1Linked` premise comparison (before and after)

Before `d1replay/LinkedReplay.lean`, combining `V2Model.D1Route.Linked.ordered`, `Linked.twoEntries`, and `V2Model.D1Route.secureD1Adaptive` required `g : Linked.Scenario 2535`, `W : D1Route.Wallet g`, `law : PMF (Keys 1)`, `x : Keys 1`, `v : View (Fin 2)`, `base : Redirect3.Pin.Pool g`, `start : Linked.Initial g base x v`, `w : Linked.Witness g W law x v`, `reg`, `a : Meter`, `checks : Checks`, and `ideal : Model`.

| Premise category | Before (`Linked.Witness` + `secureD1Adaptive`) | After (`V2Model.D1Replay.secureD1Linked`) |
|---|---|---|
| `Linked.AcceptedPair 2535 tr offers` (9 fields, including `∀ i, V2.Campaign.Pin3.accepts 2535 tr (offers i)`, statement/proof equalities, kinds, amount `250`, distinct nullifiers) | Required inside `w.accepted` | **Removed** (discharged by `V2Model.D1Replay.acceptedPair`) |
| Trace and offer bindings (`htr : v.1 = tr`, `hoffers : (plan g x).submit v = offers`) | Absent | **Added** to connect arbitrary `(g, x, v)` to the concrete `tr` and `offers` |
| Remaining 8 fields of `Linked.Witness` (`uniform`, `records`, `requests`, `outcomes`, `first`, `second`, `values`, `requested`) | Bundled inside `w` | **Retained** explicitly as separate arguments |
| Scenario, wallet, initial pool, `reg`, `a`, `checks`, `ideal` | Required | **Retained** unchanged |

The replays genuinely discharge the verifier-acceptance predicate and all eight concrete field equalities of `AcceptedPair`. One nuance deserves plain wording: in `d1route/Linked.lean`, `Linked.settle` defines `slots` at `(x, v)` (when `base.slots x v = []`) directly as `[.inr 0, .inr 1]`, so the list ordering in `Linked.ordered` follows from `settle`'s definition together with `start.empty`; what `acceptedPair` supplies to `settle` are the `Pin.Pool.accepted` and `Pin.Pool.markers` invariants (acceptance of both offers and distinct nullifiers). `secureD1Linked` does not construct an inhabitant of the campaign-level premises (`g`, `W`, `law`, `x`, `v`, `base`, `start`, `reg`, `a`, `checks`, `ideal`, `htr`, `hoffers`, or `outcomes`).

## 3. Clean 50-target recompilation, `local_match` audit, and `generate.py --check`

Running `bash docs/v2-128/pin_check4.sh .` locally passed all 35/35 checks. Running `python3 -B docs/v2-128/d1replay/generate.py --check` locally passed all 40/40 generated `.lean` files byte-for-byte.

Diffing the five modules marked `local_match = no` in `d1replay/checks.tsv` against the cached build-host sources confirmed the changes are tactic/import edits only, though `D1REPLAY.md` line 40 slightly understates them: `TFramesA.lean` and `WFramesA.lean` replaced `simp only [List.append_assoc]` with `try simp only [List.append_assoc]` and also added `try rfl`; `TFramesB.lean` and `WFramesB.lean` replaced `simp only [List.append_assoc]` with `try simp only [List.append_assoc]`; and `TMerkle.lean` replaced one `open` line with two `open` lines adding four namespaces (`V2.Sound.Geom`, `V2.Sound.GeomDec`, `V2.Cost`, `V2.Cost2`).

On `BUILD_HOST`, I created a new sibling workspace with an empty `lib/` directory, synced the exact 50 committed `.lean` files from `docs/v2-128/d1replay/`, reused the upstream compiled dependency libraries (`d1route`, `d1inst`, `d1sound`, `unlink`, `fgred`, `model4`, `priv3`, and base libraries) on `LEAN_PATH`, and compiled every module with `one.sh` (`lake env lean -j1 -M7000 -DElab.async=false`, each inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`). My first attempt in `checks.tsv` order stopped at module 7 because `DecodeCore.lean` imports `RecordCore.lean`, which appears one line later in both `d1replay/checks.tsv` and `d1replay/receipts.py` `TARGETS`; that is the only out-of-order dependency edge across the 50 files. Continuing cleanly from `RecordCore`, `DecodeCore`, and the remaining 42 targets completed all 50/50 modules from the empty `lib/` directory with exit status 0, zero `sorryAx`, zero errors, zero hash mismatches against the committed `.lean` files, and zero swaps (measured).

| Metric or module (measured, empty `lib/` run) | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Local SHA-256 prefix |
|---|---:|---:|---:|---:|---|
| Full 50-target closure | 0 (50/50) | 1,285.28 (sum) | 6,740,208 (`TSemantic`) | 0 | 50/50 match committed files |
| `d1replay.RecordCore` | 0 | 3.46 | 4,787,068 | 0 | `d95090a9e2f6e08d` |
| `d1replay.DecodeCore` | 0 | 3.16 | 4,778,024 | 0 | `a23625d746d5e573` |
| `d1replay.TFramesA` | 0 | 5.42 | 4,833,864 | 0 | `ccc723661ed997a0` |
| `d1replay.TFramesB` | 0 | 4.37 | 4,843,756 | 0 | `5d06dd1a3e298e81` |
| `d1replay.WFramesA` | 0 | 5.51 | 4,830,908 | 0 | `0946682cbbbf302d` |
| `d1replay.WFramesB` | 0 | 4.27 | 4,844,640 | 0 | `d37d21e414c09de3` |
| `d1replay.TMerkle` | 0 | 20.37 | 5,191,656 | 0 | `a4f374deca1b4c6c` |
| `d1replay.TSemantic` | 0 | 206.04 | 6,740,208 | 0 | `996a0786aaf7bd59` |
| `d1replay.TFinal` | 0 | 155.62 | 5,671,852 | 0 | `8aa9d770bb69962f` |
| `d1replay.TAccept` | 0 | 2.00 | 4,804,752 | 0 | `b3b9bd82392cf527` |
| `d1replay.WSemantic` | 0 | 214.75 | 6,726,072 | 0 | `d8268ac9b623ae18` |
| `d1replay.WFinal` | 0 | 160.94 | 5,662,880 | 0 | `9434a9ac3ab7e11a` |
| `d1replay.WAccept` | 0 | 1.96 | 4,809,228 | 0 | `85ae418ebff646f7` |
| `d1replay.LinkedReplay` | 0 | 2.17 | 4,840,676 | 0 | `d6f7cccc3e77e4df` |

## 4. Axiom audits

Parsing all 50 fresh compile logs yields 159/159 axiom reports with zero disallowed axioms: 154 declarations depend on `[propext, Classical.choice, Quot.sound]` and 5 depend on `[propext, Quot.sound]`. All six headline declarations (`V2Model.D1Replay.tAccepts`, `wAccepts`, `acceptedPair`, `linkedChainFacts`, `mkWitness`, and `secureD1Linked`) depend only on `[propext, Classical.choice, Quot.sound]`.

## 5. Minor reporting discrepancies noted

1. `d1replay/results.txt` records `source 6d02c62769b`, whereas the committed snapshot audited here is `c924e49c02c`.
2. `d1replay/checks.tsv` and `d1replay/receipts.py` list `DecodeCore` before `RecordCore`, even though `DecodeCore.lean` imports `RecordCore`.
3. `D1REPLAY.md` line 40 omits the `try rfl` lines added in `TFramesA.lean` and `WFramesA.lean` and describes the `TMerkle.lean` `open` change as three extra lines rather than two lines adding four namespaces. The fresh empty-`lib/` run confirms all five committed files compile cleanly as committed.

None of these three points affects the soundness of `tAccepts`, `wAccepts`, `acceptedPair`, `linkedChainFacts`, `mkWitness`, or `secureD1Linked`. No CU measurements were taken in this audit, and no source files outside `docs/v2-128/` were edited.
