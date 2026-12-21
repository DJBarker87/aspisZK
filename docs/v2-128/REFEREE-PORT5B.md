# Independent Referee Report on `PORT5B` (V2-PIN-5 Port Repair)

**Verdict: PROMOTE.** Every blocking defect raised in [REFEREE-PORT5.md](REFEREE-PORT5.md) has been repaired and independently reproduced from the repository at commit `7efe24f12048343c57702e6ec3fd0ff6b190a161`. The `d1route` fixture generator and `d1route.LinkedBytes` embed `V2-PIN-5` (`ASPIS5F5`) bytes, `port5b/stage.py` reproduces all `1,209` compiled modules byte-identically against `docs/v2-128/port5b/compiled.sha256`, the coexisting `AspisV2` and `AspisV2Prover` libraries preserve all four pinned `Funs.lean` and `Types.lean` hashes while dropping only exact duplicate declarations, a clean capped rebuild of all `1,209` modules from an empty object directory passes with zero failures, zero swaps, and zero unknown axioms, and `strace` confirms zero `.olean` opens outside the isolated `LEAN_PATH`. Three non-blocking follow-up notes are recorded in Sections 3, 5, and 6. Target not yet established. Reaching more than `128` bits of classical security without grinding and within `1,300,000` CU for verification and settlement in one Solana transaction still requires closing full Rust-to-model refinement against `AspisV2` (`323ccaad`), `AspisV2Prover` (`6dd16b61`), and `AspisV2Pool` (`5b6689ea`), `funds5p/`, multi-submission campaign soundness, and runtime correspondence.

Throughout this report we separate **proved** facts (source inspection, Lean kernel checks, and exact byte or hash comparisons) from **measured** facts (timed commands run inside capped `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` cgroups on `BUILD_HOST` with zero swap). Before auditing we ran `bash docs/v2-128/pin_check5.sh .`, which passed `38/38` checks against commit `7efe24f12048343c57702e6ec3fd0ff6b190a161` (**measured**).

## 1. `d1route` fixtures and `LinkedBytes` (`ASPIS5F5`)

All `31` entries of `docs/v2-128/b3replay/chain-fixtures.tsv` match their files under `docs/v2-128/b3replay/chain-fixtures/` by both byte length and SHA-256 digest (**measured**). Running `docs/v2-128/d1route/fixtures.py` produces a `LinkedBytes.lean` source with SHA-256 `d1e10a3c74d33a6982c8de7b7a523df4e19b960a5958f601a8d130608c9beba4`, matching `PORT5B.md` and `docs/v2-128/d1route/checks.tsv`. Decoding every `packed` literal inside the generated definitions confirms exact byte equality with the `V2-PIN-5` chain fixtures (**proved**):

| Definition | Bytes | Header | Source fixture | Match |
|---|---:|---|---|---|
| `transferStatement` | `2,037` | `b'ASF24V01ASP24PT1'` | `step2_transfer_A_to_R_C1.statement.bin` | exact |
| `transferProof` | `65,372` | `b'ASPIS5F5\x02\x00\x00\x00\x00\x00\x00\x00'` | `step2_transfer_A_to_R_C1.proof.bin` | exact |
| `withdrawalStatement` | `2,037` | `b'ASF24V01ASP24WD1'` | `step3_withdrawal_C1_to_C2.statement.bin` | exact |
| `withdrawalProof` | `65,372` | `b'ASPIS5F5\x02\x00\x00\x00\x00\x00\x00\x00'` | `step3_withdrawal_C1_to_C2.proof.bin` | exact |

## 2. Repository-only reproduction against `compiled.sha256`

We fetched the eight raw `V2-PIN-5` Aeneas `.lean` files from `BUILD_HOST` and checked all eight digests against `docs/v2-128/pin5/pin5-lean.sha256` (`323ccaad`, `55183fd4`, `7db8c821`, `0319aaf1`, `6dd16b61`, `1a966f92`, `00040b7f`, `42943cc4`), with zero mismatches (**measured**). We checked `docs/v2-128/port5b/compiled.sha256` for case-insensitive path collisions (`0` collisions across `1,209` entries) and for filename overlap with `docs/v2-128/port5b/nolib-excluded.tsv` (`0` overlapping entries across `1,209` compiled and `50` excluded files).

Running `python3 docs/v2-128/port5b/stage.py ... --compiled-only --tar` from the repository alone staged `1,209` compiled Lean files with `0` mismatches. Unpacking that archive into a new empty sibling directory `v2-port5bref-20261221` on `BUILD_HOST` passed `sha256sum -c --quiet compiled.sha256` across all `1,209/1,209` files and matched `v2-port5b-r2-20261221/src/` byte-for-byte with `0` differences (**measured**). The quarantined historical directory `v2-model3-20261220/lib/model/` now holds a `README.md` warning against reuse and noting the three overwritten `.olean` files from 21 Dec 2026.

## 3. `TypesExternal` and `FunsExternal` coexistence

All four pinned `Funs.lean` and `Types.lean` modules match `docs/v2-128/pin5/pin5-lean.sha256` identically in both the raw emission directories and the staged tree (**proved**):

- `AspisV2/Funs.lean`: `323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d`
- `AspisV2/Types.lean`: `7db8c82121895934b7d630f577accd18ff6ee42b09f02d13e2b0e7b67c39fb61`
- `AspisV2Prover/Funs.lean`: `6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8`
- `AspisV2Prover/Types.lean`: `00040b7f2cbe7e177edb67e1c04bb3f0179045e17b1316f69f7e999b8d465d38`

Comparing the raw templates `AspisV2Prover/{Types,Funs}External_Template.lean` against `AspisV2/{Types,Funs}External_Template.lean` confirms that `alloc.collections.TryReserveError` (`1` of `5` prover type declarations) and all `9` removed prover function declarations (`9` of `41`) are declared identically as `axiom` with identical types and signatures, and no other declaration was dropped (**proved**). Comparing against the staged `AspisV2/TypesExternal.lean` (hash-identical to its template) and `AspisV2/FunsExternal.lean` (`85c5228c`, transformed by `refine/library.py` and `refine/library4.py`) shows one precision detail: `alloc.collections.TryReserveError` and three of the nine functions (`alloc.vec.Vec.try_reserve_exact`, `core.iter.traits.iterator.Iterator.any.default`, `core.result.Result.is_err`) remain opaque `axiom`s, whereas the other six functions (`Slice.Insts.CoreCmpPartialEqArray.ne`, `core.mem.drop`, `core.option.Option.Insts.CoreCmpPartialEqOption.eq`, `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual`, `core.option.Option.Insts.CoreOpsTry_traitTry.branch`, `core.slice.Slice.as_chunks`) are replaced by concrete `def`s with identical signatures and standard Rust semantics (**proved**). Replacing an opaque `axiom` by a faithful concrete definition is strictly stronger and introduces no unsoundness. We inspected the diff of `AspisV2/FunsExternal.lean` line by line and confirmed `core.slice.Slice.as_chunks` panics on `N = 0` and partitions via `verifierChunks` (`length / n` chunks plus remainder), `core.mem.drop` returns `ok ()`, and the remaining four delegate directly to the corresponding Aeneas `core` helpers.

## 4. Clean capped rebuild, `#print axioms`, and `strace` audit

From the reproduced `v2-port5bref-20261221/src/` tree on `BUILD_HOST`, we built all `1,209` modules into a completely empty `v2-port5bref-20261221/lib/` directory under Lean `4.36.0-rc2` (`b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) with `LEAN_PATH` restricted solely to `v2-port5bref-20261221/lib`, the pin-independent `bchlink.zCi22z5M/lib` (`315` `.olean` files, `0` symlinks), and the pinned Aeneas/Mathlib build (**measured**). Every invocation ran as `-j1 -M7000` inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with at most three concurrent workers.

- **Result:** `1,209/1,209` compiled, `0` failed, `0` blocked (`1,207` reachable from the main roots plus `QuinticArith` and `StdSemantics`).
- **Resources:** `2,043.7 s` wall elapsed, `5,043.45 s` sum wall across modules, `6,359,212 KiB` peak RSS, `0` swaps, `1,209` `.olean` files, `0` symlinks, `741.4 MiB`.
- **Axioms:** `4,282` `#print axioms` reports scanned across all `1,209` logs, `0` `sorryAx` hits, and `0` unknown axioms. Every axiom outside `[propext, Classical.choice, Quot.sound]` is one of the `76` Aeneas external declarations in `AspisV2`/`AspisV2Prover` `{Types,Funs}External.lean`, appearing only in `Prover*`, `Observe*`, `StdSemantics`, and verifier-refinement modules. All modules under `funds.*`, `fgred.*`, `d1sound.*`, `d1inst.*`, `d1route.*`, `priv3.*`, `Priv3.*`, and `model.*` use solely `[propext, Classical.choice, Quot.sound]`, including `V2Model.secure` (`priv3.Secure`, `1` report), `funds.TheoremA5V2` (`4` reports), `d1sound.Audit` (`30` reports), `d1inst.Audit` (`20` reports), `d1route.Audit` (`16` reports), and `model.Hypotheses` (`14` reports).

Running `strace -f -e trace=openat` while importing each root under the same restricted `LEAN_PATH` confirmed `OTHER=0` (zero successful `.olean*` opens outside the fresh `lib`, `bchlink`, Aeneas/Mathlib, and `elan`) on every target (**measured**; counts include Lean 4.36 module-system `.olean.server`/`.olean.private` siblings):

| Target | `rc` | Fresh `lib` | `bchlink` | Aeneas/Mathlib | `elan` | `OTHER` |
|---|---:|---:|---:|---:|---:|---:|
| `funds.TheoremA5V2` | `0` | `25` | `0` | `8,802` | `5,169` | `0` |
| `funds.NonVacuityV2` | `0` | `42` | `0` | `8,814` | `5,169` | `0` |
| `d1sound.Audit` | `0` | `1,104` | `545` | `11,502` | `7,269` | `0` |
| `d1inst.Audit` | `0` | `1,194` | `545` | `11,502` | `7,269` | `0` |
| `d1route.Audit` | `0` | `1,128` | `545` | `11,502` | `7,269` | `0` |
| `priv3.Secure` | `0` | `1,069` | `545` | `11,502` | `7,269` | `0` |
| `model.Hypotheses` | `0` | `756` | `545` | `11,502` | `7,269` | `0` |
| `Campaign` | `0` | `680` | `545` | `11,502` | `7,269` | `0` |

After verifying the axioms and `strace` results, we deleted `v2-port5bref-20261221` from `BUILD_HOST` and confirmed it absent (`39G` free on root).

## 5. `funds` `BoundedCollision`, `TheoremA5V2`, and `epsP2Coll24`

In `docs/v2-128/funds/BoundedCollision.lean`, `Queries24` now carries `pairLeaves : List (Digest24 × Digest24 × Bool)`, `found24` adds `search pairLeafCompress q.pairLeaves` and `searchZero pairLeafCompress q.pairLeaves`, `charge24` adds `q.pairLeaves.length`, `empty24` covers the four-field empty transcript, and `epsP2Coll24 t` computes `min 1 ((13 * C(t, 2) + 11 * t) * p^14 / (p^24 - t))` for `t < p^10` (else `1`). Summing the five generic bounds from `PROOF128.md` and `SENTINEL.md` Section 2.2 gives `(2 + 1 + 4 + 4 + 2) C + (1 + 1 + 4 + 4 + 1) t = 13 C + 11 t`, matching `epsP2Coll24` identically (**proved**). In `docs/v2-128/funds/UtxoConservation24.lean`, `ledgerQueries24` populates `pairLeaves` from `seqPairLeafInputs24` and `seqPoseidon2Break24_imp_found24` maps every `SeqPoseidon2Break24` disjunct into `BoundedCollision.found24`. In `docs/v2-128/funds/TheoremA5V2.lean`, `V2FundsOpenObligations.o6_poseidon2Bound` decomposes `t = external + allowance`, bounds `charge24 (ledgerQueries24 ...)` by `allowance`, and applies `CollisionBound24` via `poseidon2Break_prob_le_epsP2Coll24`.

Two precision notes apply for future tightening (neither blocks promoting `PORT5B`, because `o6_poseidon2Bound` remains an explicit open-obligation hypothesis):

1. `TheoremA5V2.lean` connects `SeqPoseidon2Break24` through `seqPoseidon2Break24_imp_found24` to `BoundedCollision.found24` rather than through the separate `UtxoConservation24.found24B3` definition (`seqPoseidon2Break24_imp_found24B3`). Both implications are logically valid in the `Break → found` direction, leaving `found24B3` redundant relative to `BoundedCollision.found24`.
2. In `SENTINEL.md` Section 2.2 and `PROOF128.md`, the generic `(4C + 4t) b24` ideal-permutation bound holds only for the **witnessed-child** events (where at least one child of a collision or zero preimage is a valid `note_commitment_24` output). Because `pairLeafCompress` and `nodeCompress` truncate `permute24(st)[0..10]` without feed-forward and fix only four capacity lanes, raw unwitnessed `search pairLeafCompress`, `searchZero pairLeafCompress`, and `search nodeCompress` in `BoundedCollision.found24` allow an unwitnessed zero preimage in roughly `p^4 / 2 ≈ 2^123` inverse queries. Thus `CollisionBound24` on unwitnessed `found24` is strictly stronger than the witnessed-child generic calculation supports; future closure of `o6_poseidon2Bound` should restrict `found24` to witnessed-child pairs matching `SeqPoseidon2Break24`.

## 6. Before/after statements for `occupancyValid` and `NoEmptyCommitment`

Direct comparison against commit `d12f4ab3b9c` gives the exact statement changes (**proved**):

| Declaration | Before (`V2-PIN-3`/`V2-PIN-4`, `d12f4ab3b9c`) | After (`V2-PIN-5`, `7efe24f1204`) |
|---|---|---|
| `PairLeaf24.occupancyValid` (`funds/UtxoConservation24.lean:139`) | `(secondOccupied = false → secondCommitment = zeroDigest24) ∧ (secondOccupied = true → secondCommitment ⟨9, by decide⟩ ≠ 0)` | `True := trivial` |
| `NoEmptyCommitment` (`Priv3.Core`, `d1sound.Ledger`) | `NoEmptyCommitment ops L := ∀ n ∈ createdNotes ops L, n.commitment ≠ zeroDigest24` required in conjunct (d) and proved by `pin3_no_empty_commitment` | Removed from `Priv3.Core` (`priv3.Secure`) and `d1sound.Ledger`; `model/NoDuplicateNotes.lean` retains the historical definition for PIN-2/PIN-3 lemmas |

Both changes preserve soundness under Option B3 (`V2-PIN-5`):

- Spending an unallocated empty slot (`zeroDigest24`) leaves `pairLeafCompress24 ops pairPre.first pairPre.second pairPre.secondOccupied = zeroDigest24` together with `IsNoteCommitment24` on the selected child, triggering `SeqPairLeafZeroPreimage24` regardless of `cm[9]`.
- Spending the unoccupied second slot of a deposit or withdrawal sets `(w.path 0).1 = true`, which `SpendRelation24.slotSpendable` forces to `w.pair.secondOccupied = true`, while the historical leaf carries `secondOccupied = false`. Because lane `22` enters `pairLeafCompress24` under tweak `0x41531006`, `pairPre ≠ depPre` (or `≠ termPre`) unconditionally triggers `SeqPairLeafCollision24` even if `cm[9] = 0` or `cm = zeroDigest24`.
- In `fgred/Ledger.lean`, `unique` and `source` do not depend on `NonEmptySentinel`, so removing `NoEmptyCommitment` drops no Faerie Gold uniqueness guarantee; deposit salts remain separated by `(lane, pairIdx)` and spend output salts by `(role, sk, salt)`.

## 7. Non-blocking receipt and hygiene notes

- `docs/v2-128/d1sound/results.txt` records `selection.tsv` SHA-256 `84bb32d2...` (from Round 1 commit `953495f497e4...`), whereas the committed `docs/v2-128/d1sound/selection.tsv` hashes to `2b856225...` (updated in Round 2 `5b3fa9a13cb`); `checks.tsv` (`216` rows, `0` failures, `0` swaps) and `axioms.tsv` hashes match. All three `results.txt` files (`d1sound`, `d1inst`, `d1route`) still cite source `953495f497e4...` prior to the Round 2/Round 3 commits.
- `docs/v2-128/lean436/Pin3/runs.tsv` combines `67` rows at `a04ed5b6c31e...` and `138` rows at `6f29cbadc234...` (zero failures, zero swaps).
- `docs/v2-128/d1route/stage_deps.py` (not called by `port5b/stage.py`) still carries the pre-B3 `d1_no_empty` snippet.
- Overall contract status remains **Target not yet established**: `PORT5B` covers model-level Lean packages and repository-only staging against `V2-PIN-5`, and does not close full Rust-to-model refinement (`AspisV2` `323ccaad`, `AspisV2Prover` `6dd16b61`, `AspisV2Pool` `5b6689ea`), `funds5p/`, multi-submission campaign soundness, or runtime correspondence.
