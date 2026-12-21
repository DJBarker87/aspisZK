# V2-PIN-5 replay, `Joint3` wiring, and `B3CHAIN2` closures (`B3REPLAY`)

Target not yet established. Achieving more than 128 bits of classical attack-work security without grinding within 1,300,000 CU for verification and pool settlement in one Solana transaction after proof staging against [V2-PIN-5](V2-PIN-5.md) still requires the obligations enumerated in Section 6.

We ported the `V2.Cost3` byte reader and replay pipeline from V2-PIN-4 to V2-PIN-5 (`ASPIS5F5`, domain tag `v2-f5h-a2t-gaff-b21-q21-fg5`, `138` copy links, `213` active rows, `pair_leaf_compress_24` with explicit block-63 occupancy bit `occB3` and no `cm[9] != 0` sentinel check), generated and verified the linked signed LiteSVM chain fixtures and zero-change proofs on `BUILD_HOST`, unconditionally replayed both 65,372-byte chain proofs through the Lean model verifier `V2Model.B3Replay.acceptsB3 2517`, removed `formatAccept`, replaced `V2Model.B3.GoodKey = True` with a non-trivial zero-digest exclusion predicate, retired `joint/{Example,Settled,Witness96}.lean`, replaced the two-proof lookup with the trace-reading extractor `extractFromAir`, and wired the PIN-5 replays directly into `V2Model.B3.Joint3.joint`.

## 1. Signed LiteSVM chain and zero-change fixtures

The pre-flight check `bash docs/v2-128/pin_check5.sh .` passed `38/38` (**measured**). In a fresh sibling workspace on `BUILD_HOST`, we copied the pinned ELFs (`aspis_r1_cost_probe_program.so` SHA-256 `722567136051d4bf63a3b7e9cb0c4b372953b36a008c7553b29c7050df8f3a19`, `1,761,064` bytes; `aspis_pool.so` SHA-256 `48502802b3051d76cdd08fbdfe09f8b60b3e3608550210ca6843060d634d7765`, `505,272` bytes; `spl_noop.so` SHA-256 `79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9`) and ran `v2_pin5_chain_fixtures` in a `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0` scope. The run exited `0` in `11.06` s with `70,880` KiB peak RSS and `0` swaps (**measured**), producing a `chain_summary.json` byte-identical to `v2-pin5-evidence/v2_pin5_chain_summary.json` (which retains one stale descriptive string naming V2-PIN-4 on line 118 even though its ELFs, bindings, and `ASPIS5F5` headers are V2-PIN-5).

| Step | Proof bytes | Header | SHA-256 | LiteSVM CU (measured) | Replay status |
|---|---:|---|---|---:|---|
| `AS2I` pool init | — | — | — | `105,587` | — |
| `AS2D` deposit `1,000` | — | — | — | `750,856` | — |
| `ASQ2` transfer `1,000 -> 600 + 363` (fee `37`, seq `0`) | `65,372` | `ASPIS5F5\x02` | `8434fcae4683369229630444e47140101702ef4ebbfec5c4aa0aa55b50c4a071` | `1,252,748` | `672/672` muts, replay unchanged |
| `ASQ2` withdrawal `363 -> 250 + 76` (fee `37`, seq `1`) | `65,372` | `ASPIS5F5\x02` | `ae8c6915a176868e987d367896b2c9b6be63c7d7881f67198fb8e7470cb9705f` | `1,264,808` | `672/672` muts, replay unchanged |
| Zero-change transfer `1,000 -> 963 + 0` (fee `37`) | `65,372` | `ASPIS5F5\x02` | `6a45d4f7816a03c572540d4ab0e61eee9784418081c9980a62b8bbc059fbf5b7` | `1,242,148` | cached from `v2_pin5_negative.json` |
| Zero-change withdrawal `1,000 -> 963 + 0` (fee `37`) | `65,372` | `ASPIS5F5\x02` | `d99d9c22a7bb86773c01ae6ef1e09f529c123027b921edb6499fffd15728dac4` | `1,248,805` | cached from `v2_pin5_negative.json` |

All `31` fixture files and their hashes are recorded under [b3replay/chain-fixtures.tsv](b3replay/chain-fixtures.tsv).

## 2. Ported `V2.Cost3` reader and header checks (`b3sound`)

In [b3sound/](b3sound/), `wire.py` and `stage.py` specialise the six wire and byte-reader modules (`P5.Grammar`, `P9.Wire`, `Cost2.Decode`, `Cost3.ByteReplay`, `Cost3.ByteExtractor`, `fwd8.TraceFromClean`) to `ASPIS5F5` (`0x35, 0x46, 0x35`), domain tag `v2-f5h-a2t-gaff-b21-q21-fg5`, and the PIN-5 header constants. Checking `python3 -B docs/v2-128/b3sound/stage.py --check` passed `6/6` (**measured**). We compiled all six modules plus [b3sound/HeaderCheck.lean](b3sound/HeaderCheck.lean) in a fresh Lean `4.36.0-rc2` workspace on `BUILD_HOST` with zero `d1sound`, `d1replay`, `d1inst`, or `d1route` `.olean` directories on `LEAN_PATH`. All seven modules exited `0` with `0` swaps inside `6G/8G` zero-swap scopes (`36.4` s total across the seven focused compiles, peak RSS `3,842,636` KiB in `Cost3.ByteExtractor`, **measured**). Every declaration in [b3sound/axioms.tsv](b3sound/axioms.tsv) (`68/68`) uses only standard axioms, and all five header theorems in `HeaderCheck.lean` (`magicPrefix_pin5`, `magicPrefix_rejects_pin4`, `magicPrefix_rejects_pin3`, `header_pin5`, `header_rejects_pin4`) depend on no axioms (**proved**).

## 3. Unconditional PIN-5 Lean replays (`b3replay`)

The Option B3 AIR model in [b3replay/Pin5Air.lean](b3replay/Pin5Air.lean) replaces the PIN-4 geometry with the `64`-word `activeMasksB3` table (`activeCountB3` proves `213` active rows symbolically, `edgesB3_endpoints_active` checks all `138` copy links in `V2.Sound.IOP.Payment.edgesB3`, row `1017` uses collapsed occupancy `occB3`, rows `1018` and `1019` are inactive, `pair_leaf_compress_24` applies tweak `0x41531006` with `st[22] = second_occupied` on blocks `4` and `33`, and `cm[9] != 0` sentinel rejections are removed). The Python replay and terminal witness checks (`b3replay/replay_data.py` and `b3replay/terminal_witness.py`) match both real PIN-5 proofs with `380` transcript queries and `2,137` Merkle queries (`1,064` transfer plus `1,073` withdrawal, total `2,517`, **calculated**).

The generator [b3replay/generate.py](b3replay/generate.py) emits `40` symbolic Lean modules (`generate.py --check` passed `40/40`, **measured**). Together with the `13` handwritten core modules (`Blob`, `Pin5Air`, `Geometry`, `Bytes`, `Field`, `LastWeight`, `Terminal`, `TerminalEval`, `ReplayCore`, `RecordCore`, `DecodeCore`, `FixtureBlobs`, `LinkedReplay`), all `53` `b3replay` modules compiled in the isolated PIN-5 workspace with exit `0` and `0` swaps inside `6G/8G` zero-swap scopes (**measured**). Representative focused timings appear below; full source and `.olean` digests are stored in [b3replay/sources.tsv](b3replay/sources.tsv) and all `164/164` standard-axiom records in [b3replay/axioms.tsv](b3replay/axioms.tsv).

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Key result |
|---|---:|---:|---:|---:|---|
| `b3replay.Pin5Air` | `0` | `3.03` | `4,573,828` | `0` | `activeCountB3 = 213`, `edgesB3_endpoints_active` |
| `b3replay.Trace` | `0` | `1.75` | `4,606,724` | `0` | shared `2,517`-query `tr` (`535, 535, 535, 532`) |
| `b3replay.TSemantic` | `0` | `173.63` | `6,481,632` | `0` | symbolic transfer semantic window |
| `b3replay.TFinal` | `0` | `130.82` | `5,485,208` | `0` | transfer terminal and claims check |
| `b3replay.TAccept` | `0` | `1.66` | `4,630,528` | `0` | `acceptsB3 2517 tr (offers 0)` |
| `b3replay.WSemantic` | `0` | `170.20` | `6,482,952` | `0` | symbolic withdrawal semantic window |
| `b3replay.WFinal` | `0` | `128.76` | `5,485,620` | `0` | withdrawal terminal and claims check |
| `b3replay.WAccept` | `0` | `1.77` | `4,630,288` | `0` | `acceptsB3 2517 tr (offers 1)` |
| `b3replay.LinkedReplay` | `0` | `1.95` | `4,667,616` | `0` | `replay_accepts_both`, `pool_conservation_arithmetic`, `fakeProofB3_ne_replayed` |

All four theorems in `LinkedReplay.lean` depend only on `[propext, Classical.choice, Quot.sound]` (**proved**), proving unconditional acceptance of both real PIN-5 proofs on the shared `2,517`-query trace `tr`, distinct nullifiers (`821423474` and `2109873211` in word `0`), pool-wide conservation `1,000 = 600 + 250 + 76 + 37 + 37`, and inequality between `fakeProofB3` and both replayed proofs at Merkle root byte `16`.

## 4. `B3CHAIN2` and `JOINT3` closures in the bridge workspace

To keep the pure PIN-5 workspace free of `d1sound`/`d1replay`/`d1inst`/`d1route`, we built a second sibling workspace on `BUILD_HOST` placing `b3replay-lean-20261221/lib` (the PIN-5 `P5`, `P9`, `Cost2`, `Cost3`, `fwd8`, `b3sound`, and `b3replay` objects) ahead of upstream libraries, with zero `d1replay` objects on `LEAN_PATH`. In that workspace we note the exact pin boundary: `b3sound` and `b3replay` (`53` modules plus `7` wire/header modules) depend on zero `d1sound`/`d1replay`/`d1inst`/`d1route` objects, whereas `b3replay.Joint3Wired` imports `joint3.Combined`, which transitively imports `b3model.Ledger` and the generic routing definitions in `d1route.Adaptive`.

We completed the following code changes and verified all `45` bridge modules with exit `0`, `0` swaps, and `205/205` standard-axiom records in [b3replay/bridge-axioms.tsv](b3replay/bridge-axioms.tsv) (digests in [b3replay/bridge-sources.tsv](b3replay/bridge-sources.tsv)):

- **Non-trivial `V2Model.B3.GoodKey`:** In [b3model/Privacy.lean](b3model/Privacy.lean), we replaced `def GoodKey (_ : Keys h) : Prop := True` with `∀ j : Fin h, x j ≠ zeroDigest24`, proved `goodKey_nontrivial` (`0 < h → ∃ x, ¬ GoodKey x`), `delta_of_supported` (zero abort mass for laws supported on `GoodKey`), and `delta_uniform` (abort mass `≤ h / p^10` for uniform `Keys h`). Downstream theorems in `b3model/{Adaptive,Coupling,Model}.lean` and `b3couple/{Campaign,Coupled,Interface,Running}.lean` now take `hsupp : ∀ x ∈ law.support, GoodKey x`; in `joint/Campaign.lean` and `histext/Adaptive.lean` we call `Retry.perKey` directly through `Close.bind_right` because neither theorem uses `sentinelAbortMass`. The unused section variable warning in `b3model/Model.lean` is resolved (`0` warnings, **measured**).
- **Removal of `formatAccept`:** In [b3witness/ChainInstance.lean](b3witness/ChainInstance.lean) and [b3witness/ChainFixture.lean](b3witness/ChainFixture.lean), we deleted `formatAccept` and set `accept := V2Model.B3Replay.acceptsB3 2517`. `fixturePool_requires_replay` enforces that `.inr 0` enters `fixturePool.slots` only via `acceptsB3 2517`; `replaySlots_eq_both` and `replaySlots_markers_nodup` populate `[.inr 0, .inr 1]` strictly from `tAccepts` and `wAccepts` with distinct nullifiers; `fakeProof_not_replayed` separates the all-zero-payload `ASPIS5F5` proof from both replayed proofs. `b3chain2.B3Chain2Probe` (`2.06` s, `5,052,120` KiB, exit `0`, **measured**) compiles against the updated theorems.
- **Retired degenerate `joint` instances:** We retired `joint/Example.lean`, `joint/Settled.lean`, and `joint/Witness96.lean` following the `b3model/Instance.lean` retirement pattern, and updated the docstring of [joint3/ReplayWired.lean](joint3/ReplayWired.lean) to mark it superseded by [b3replay/Joint3Wired.lean](b3replay/Joint3Wired.lean).
- **Trace-reading extractor:** [b3replay/LinkedExtract.lean](b3replay/LinkedExtract.lean) (`1.72` s, `4,864,844` KiB, exit `0`, **measured**) defines `extractFromAir` and `extractFromAirOpt`, reading `pub` via `Payment.validate` / `publicPaymentOfValidated` and `wit` directly from an Option B3 AIR witness via `V2Model.B3.readRows`, with no byte-equality lookup against hardcoded fixture proofs or fixture spend entries.
- **Direct `Joint3.joint` wiring:** [b3replay/Joint3Wired.lean](b3replay/Joint3Wired.lean) (`2.77` s, `5,066,616` KiB, exit `0`, `0` warnings, **measured**) proves `reader_matches_pin5_not_pin4` (zero axioms), `replay_pair_accepted_and_extractable`, `pool_conserved_pin5`, and `wired_pin5_joint3`, instantiating `V2Model.B3.Joint3.joint` itself (not `D1Route.secureD1Adaptive`) with `g.accept = acceptsB3 2517`, `v0.1 = B3Replay.tr`, and `(plan g x0).submit v0 = B3Replay.offers`.

A lexical scan across all `86` new and edited files found zero `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` tokens outside `#print axioms` lines, and zero private host, login, or local-directory strings (**measured**).

## 5. Verification summary

- `bash docs/v2-128/pin_check5.sh .` passed `38/38` (**measured**).
- `python3 -B docs/v2-128/b3sound/stage.py --check` passed `6/6` (**measured**).
- `python3 -B docs/v2-128/b3replay/generate.py --check` passed `40/40` (**measured**).
- `b3sound` (`7` modules): `68/68` standard axioms, `0` failures (**proved**, **measured**).
- `b3replay` (`53` modules, pure PIN-5 `LEAN_PATH`): `164/164` standard axioms, `0` failures (**proved**, **measured**).
- `b3replay-bridge` (`45` modules including `b3model`, `Couple`, `b3witness`, `b3chain2`, `joint`, `histext`, `joint3`, `LinkedExtract`, `Joint3Wired`): `205/205` standard axioms, `0` failures (**proved**, **measured**). `joint.Dialogue` (referencing retired `One.law`) and `joint.Linked` (importing superseded PIN-4 `d1replay`) were excluded.

## 6. Remaining obligations

Target not yet established. Closing the full claim of more than 128 bits of classical security without grinding within 1,300,000 CU for verification and pool settlement in one Solana transaction against [V2-PIN-5](V2-PIN-5.md) still requires:

1. Constructing 1,024-row symbolic Option B3 traces for nonzero-change `pay0` (transfer, change `363`) and `pay1` (`appendIndex = 1` withdrawal, change `76`) so `coupleGame` and `fixtureGame` stop relying on zero-change `Build.wData` (rejected by the PIN-5 prover change guards).
2. Discharging the explicit campaign-level premises retained by `wired_pin5_joint3` (`menu`, `normalised`, `P`, `j`, `complete`, `meter`, `proj`, `shape`, `data`, `route`, collision games, `BatchClosure`, and `BaseCosted` reductions), plus full raw-byte knowledge extraction into `Witness M` without passing `w` externally (including PIN-5 `OrderedTables` construction).
3. Instrumenting `memWrite` and `publicBytes` directly inside `CostM`, proving the memoised `50`-call cost of `findNodePair`, proving the operational conversion equating one extraction step to at most one Poseidon2-24 call instead of assuming `BatchClosure`, and capping journal history length, root-history rollover eviction, and `assetId` separation.
4. Replacing the placeholder SHA-256 `2^128` birthday bound and fixed Plonky3 `0.6.1` Poseidon2-24 collision assumptions with concrete security arguments, and closing `d1route.Adaptive` separation from `b3model.Ledger` so the combined theorem compiles with zero `d1route` imports.
5. Proving model-to-code refinement against the pinned V2-PIN-5 Aeneas translations (`AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, `AspisV2Pool/Funs.lean` `5b6689ea`) and verifying SBF runtime correspondence for the pinned ELFs (`72256713`, `48502802`) inside `1,299,999` CU.
