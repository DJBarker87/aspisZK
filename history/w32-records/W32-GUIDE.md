# 32-Bit / Word-Width-Polymorphic Proof Guide (`W32-GUIDE.md`)

Guide for workers repairing the remaining privacy-chain lanes after `gm-w32a` (foundation).

## 1. The Method

1. **Shared foundation module**: `evidence/r2l-pin3-20261202/w32/PlatformWord.lean` (module `PlatformWord`, importing only `Aeneas`).
   - Defines:
     ```lean
     abbrev PlatformWord : Prop :=
       System.Platform.numBits = 32 ∨ System.Platform.numBits = 64

     theorem platformWord_holds : PlatformWord :=
       System.Platform.numBits_eq
     ```
   - All existing platform aliases are redefined as `abbrev` for `PlatformWord`:
     - `I1.PlatformWord64` (`evidence/pv-i1-20261117/lean/Scan.lean:6`)
     - `PVSim.SourceGuard.PlatformWord64` (`lean/vendor-pv-compose-20261118/SourceBase.lean:8`)
     - `PVGuard.Word64` (`lean/vendor-pv-sim-lane5-20261116/GuardBase.lean:9`)
     - **Still open in `r2l-pin3-20261202`**: `Platform64` in `evidence/r2l-pin3-20261202/lean-join/R2LJoinNoPoleCounterexample.lean:50` (change to `abbrev Platform64 : Prop := PlatformWord`), plus inline `(platform : System.Platform.numBits = 64)` parameters (e.g. `evidence/r2l-pin3-20261202/lean-glue/R2LGlueBalanceOk.lean:14,60,100,130`).
2. **Do NOT remove the parameter yet.** Because the aliases stay in place, ~64–90% of declarations only *forward* `platform` and compile **unchanged**. A scripted rename/elimination to `PlatformWord` comes only at the very end.
3. **Repair only direct-use declarations** (and tighten local helpers whose statement asserts `< 2^64` on `Usize`, `shift < 64` on `Usize`, or `Usize.numBits = 64`). If any real theorem about the prover is false on 32 bits, **STOP** and report it.
4. **Compile every module of the lane** (forwarding and dependent non-hypothesis modules too) into a new `pin3` work directory so no stale `.olean`s remain from 64-bit builds.

## 2. Shared Lemmas Available in `PlatformWord`

Import `PlatformWord` (already transitively imported by `Scan`, `SourceBase`, `GuardBase`, `GuardPortScalars`, `SourcePortScalars`).

| Group | Lemma names (all in `namespace PlatformWord`, unconditional via `platformWord_holds`) |
|---|---|
| Width & size | `numBits_eq`, `numBits_ge_32`, `numBits_le_64`, `usize_numBits_eq`, `usize_numBits_ge_32`, `usize_numBits_le_64`, `two_pow_32_le_two_pow_numBits`, `two_pow_numBits_le_two_pow_64`, `uscalar_usize_size_ge`, `uscalar_usize_size_le`, `usize_size_ge`, `usize_size_le`, `usize_max_ge`, `usize_max_le`, `usize_val_lt_size`, `usize_val_lt_uscalar_size`, `usize_val_lt_two_pow_numBits`, `usize_val_lt_two_pow_64`, `lt_usize_size_of_lt_2_32`, `lt_uscalar_usize_size_of_lt_2_32`, `le_usize_max_of_lt_2_32`, `mod_usize_size_of_lt_2_32`, `mod_two_pow_numBits_of_lt_2_32`, `mod_two_pow_usize_numBits_of_lt_2_32` |
| Literals | `usize_cMax_eq`, `usize_ofNatCore_val`, `usize_ofNatCore_val_of_lt_2_32`, `usize_ofNat_val`, `usize_ofNat_val_of_lt_2_32`, `usize_ofNat_bv_toNat`, `usize_lit_val` |
| Arithmetic (`< 2^32`) | `usize_wrapping_add_val`, `usize_wrapping_add_one`, `usize_wrapping_sub_val` (needs only `b.val ≤ a.val`), `usize_wrapping_mul_val`, `usize_add_ok`, `usize_sub_ok`, `usize_mul_ok` |
| Shifts (`s < 32`) | `usize_shiftLeft_ok`, `usize_shiftLeft_uscalar_ok`, `usize_shiftLeft_iscalar_ok`, `usize_shiftLeft_uscalar_eq`, `usize_shiftLeft_iscalar_eq`, `usize_one_shiftLeft_uscalar_ok`, `usize_one_shiftLeft_iscalar_ok`, `usize_shiftRight_ok`, `usize_shiftRight_uscalar_ok`, `usize_shiftRight_iscalar_ok`, `usize_wrapping_shl_val`, `usize_wrapping_shr_val` |
| Casts | `cast_u8_to_usize_val`, `cast_u16_to_usize_val`, `cast_u32_to_usize_val`, `cast_bool_to_usize_val`, `cast_usize_to_u32_val` (`x.val < 2^32`), `cast_usize_to_u64_val`, `cast_u64_to_usize_val` (`x.val < 2^32`), `u64_and_0xff_val`, `u64_and_0xff_lt`, `cast_u64_and_0xff_to_usize_val`, `cast_u64_and_0xff_to_usize_lt` |

## 3. Repair Patterns (Before & After, Real Examples)

### Pattern A: Wrapping add / add-one / mul (`< 2^32`)
*Before* (`evidence/pv-i1-20261117/lean/Scan.lean:16`):
```lean
theorem succ_val (platform : PlatformWord64) (i : Usize) (hi : i.val < 65536) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  simp [Usize.size, Usize.numBits, platform, PlatformWord64] at *
  omega
```
*After*:
```lean
theorem succ_val (_platform : PlatformWord64) (i : Usize) (hi : i.val < 65536) :
    (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
  PlatformWord.usize_wrapping_add_one i (by omega)
```
Likewise `PathFrame.wrap_add_small` → `PlatformWord.usize_wrapping_add_val a b (by omega)`, `PathLayout.wrap_mul_small` → `PlatformWord.usize_wrapping_mul_val a b (by omega)`.

### Pattern B: Wrapping subtraction (unconditional for `b.val ≤ a.val`)
*Before* (`evidence/pv-i2-20261118/lean/PathChildren.lean:73`):
```lean
theorem wrap_sub_small (platform : I1.PlatformWord64) (a b : Usize)
    (h : b.val ≤ a.val) : (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hs : UScalar.size .Usize = 18446744073709551616 := by
    simp [UScalar.size, Usize.size, Usize.numBits, platform, I1.PlatformWord64]
  ...
```
*After*:
```lean
theorem wrap_sub_small (_platform : I1.PlatformWord64) (a b : Usize)
    (h : b.val ≤ a.val) : (Usize.wrapping_sub a b).val = a.val - b.val :=
  PlatformWord.usize_wrapping_sub_val a b h
```

### Pattern C: Shifts (`<<<`, `>>>`, `wrapping_shl`, `wrapping_shr`)
*Before* (`lean/vendor-pv-compose-20261118/SourceMultilinearEvaluation.lean:29`):
```lean
  have hrows : aspis_statement.trace_v4.TRACE_ROWS = ok 1024#usize := by
    unfold aspis_statement.trace_v4.TRACE_ROWS
    change UScalar.shiftLeft_IScalar (1#usize) (10#i32) = ok 1024#usize
    simp [UScalar.shiftLeft_IScalar,UScalar.shiftLeft,UScalarTy.numBits,word64]
    apply UScalar.eq_of_val_eq
    simp [UScalar.val,BitVec.toNat_shiftLeft,word64]
```
*After*:
```lean
  have hrows : aspis_statement.trace_v4.TRACE_ROWS = ok 1024#usize := by
    unfold aspis_statement.trace_v4.TRACE_ROWS
    exact PlatformWord.usize_shiftLeft_iscalar_eq 1#usize 10#i32
      (by decide) (by decide) (by decide) 1024#usize (by decide)
```
For `Usize.wrapping_shl` / `Usize.wrapping_shr`, replace `rw [PVSourcePort.wrapping_shl_nat]; have hbits : UScalarTy.Usize.numBits = 64 := ...` with `PlatformWord.usize_wrapping_shl_val` / `PlatformWord.usize_wrapping_shr_val` (see `SourceRowWord.lean`, `SourceSparseRowMath.lean`, `SourceSparseValues.lean`, `SourceSuffixBits.lean`).

### Pattern D: Casts (`U8`/`U16`/`U32` → `Usize`, `Usize` → `U64`, `(x &&& 255#u64)` → `Usize`)
*Before* (`evidence/pv-i2-20261118/lean/AppendClosure12.lean:23`):
```lean
    have rp : (UScalar.cast .Usize link.producer.row).val=link.producer.row.val := by
      simp only [UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,platform]
      rw [Nat.mod_eq_of_lt (by omega)]
```
*After*:
```lean
    have rp : (UScalar.cast .Usize link.producer.row).val=link.producer.row.val :=
      PlatformWord.cast_u16_to_usize_val link.producer.row
```
And for round-trip `Usize → U16/U8 → Usize` (`TupleAttach7.lean`):
```lean
  rw [PlatformWord.cast_u16_to_usize_val, UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by omega)
```

### Pattern E: `UScalar.tryMk` and small concrete `simp [..., Usize.size, Usize.numBits, platform]` steps
*Before* (`evidence/pv-i2-20261118/lean/StorageAttachment.lean:46`):
```lean
    change UScalar.tryMk .Usize 1008 = ok 1008#usize
    simp [UScalar.tryMk,UScalar.tryMkOpt,UScalar.check_bounds,
      UScalar.max,UScalarTy.Usize_numBits_eq,platform,I1.PlatformWord64,Result.ofOption]
```
*After*:
```lean
    change UScalar.tryMk .Usize 1008 = ok 1008#usize
    rcases platform with hbits | hbits <;>
      simp [UScalar.tryMk,UScalar.tryMkOpt,UScalar.check_bounds,
        UScalar.max,UScalarTy.Usize_numBits_eq,hbits,Result.ofOption]
```
Only case-split `rcases platform with hbits | hbits` at the narrowest concrete `simp` step (or after hoisting forwarded calls such as `have happ := legacy_append_concrete10 platform` in `RegistryLegacy10.lean`), never around large symbolic loops.

### Pattern F: Loop counter `i < n` with `(n : Usize)` does NOT need `< 2^32` tightening
In `lean/vendor-pv-compose-20261118/SourceEvaluationFold.lean:34`, `evaluation_loop` had `(hn : n.val < 2^64)` and incremented `i` when `i.val < n.val`. Because `n : Usize` already satisfies `n.val < UScalar.size .Usize` (`PlatformWord.usize_val_lt_uscalar_size n`), `i.val + 1 ≤ n.val < UScalar.size .Usize` holds unconditionally on both 32-bit and 64-bit without changing `hn`:
```lean
      have hnext : (Usize.wrapping_add i 1#usize).val = i.val+1 := by
        rw [Usize.wrapping_add_val_eq, show (1#usize).val = 1 from rfl]
        exact Nat.mod_eq_of_lt (by have := PlatformWord.usize_val_lt_uscalar_size n; omega)
```

### Pattern G: Tightening false-on-32-bit local helpers
When a local helper's statement itself is false on 32 bits (e.g., `i.val + d.val < 2^64` in `SourceBase.add_val`, `shift.val < 64` in `SourceRawFactorEvaluation.raw_factor_digit`, `% 2^64` / `< 2^64` in `{Guard,Source}PortScalars.{usize_add_nat,usize_next}`):
- Tighten `< 2^64` → `< 2^32`, `shift.val < 64` → `shift.val < 32`, `% 2^64` → `% 2 ^ System.Platform.numBits`.
- Verify every caller passes values `< 2^32` (in the prover all indices/lengths are `< 2^25`), and record every tightened helper in your result report.

### Pattern H: Published `pin3` carry files (`v2carry` / `replay-pin3-20261202`)
Nine modules in `pv-i1`/`pv-i2` (`ValueEntries`, `EntryComposition`, `AcceptedPathStorage`, `AuxSource12`, `NativeRegistry6`, `PartsValue12`, `PathSource7`, `ReadbackJoin7`, `StorageAttachment`) had pre-`pin3` copies in `evidence/pv-i{1,2}-*/lean/` while `replay-pin3-20261202` built the `pin3`-updated versions from `codex/publish-pin3-final-20261203:evidence/v2carry-20261127/`. If an untouched module in `pv-i3` or `v2carry` fails on a `pin3`-specific emitted function (like `validate_fee`), check its SHA-256 against `OFFLOADS/replay-pin3-20261202/MODULES.tsv` and sync from `codex/publish-pin3-final-20261203` with a `PROVENANCE` header (keeping one version per module).

## 4. Direct-Use Scanner Script

Script: `evidence/r2l-pin3-20261202/w32/w32_direct_uses.py`

```bash
# List all DEFINE / TIGHTEN_STMT / DIRECT declarations in a lane
python3 evidence/r2l-pin3-20261202/w32/w32_direct_uses.py evidence/pv-i3-20261118

# Tab-separated output for scripting / ledgers (add --all to include FORWARD decls)
python3 evidence/r2l-pin3-20261202/w32/w32_direct_uses.py --tsv evidence/r2l-pin3-20261202
```

Categories:
- `DEFINE`: defines a 64-bit platform alias (`System.Platform.numBits = 64`)
- `TIGHTEN_STMT`: declaration header asserts a 64-bit-only bound on `Usize`
- `DIRECT`: proof body directly consumes the platform parameter (`simp [..., platform]`, `:= platform`, `2^64`, etc.)
- `FORWARD`: pass-through only (compiles unchanged)

## 5. Manifest Recipe & Path List of the New Root

- **Sealed foundation root produced by `gm-w32a`**: `project-offloads/pv-w32-pin3-20261206/objects` (format: `pin3`, runner rev 7 `11a6a063781d`, limits `6G / 8G / -M7000`, `swap=0`).
- **Rule**: every subsequent worker creates its **own new** `work_dir` (e.g. `project-offloads/pv-w32-<lane>-pin3-20261206`), never writes into `pv-w32-pin3-20261206`, and places `project-offloads/pv-w32-pin3-20261206/objects` at the **top** of its `paths_file`:

```text
project-offloads/pv-w32-pin3-20261206/objects
project-offloads/pin-20261202-v2/packages/client-quick/out
project-offloads/pin-20261202-v2/packages/pool/out
project-offloads/pin-20261202-v2/packages/verifier/out
project-offloads/replay-pin3-20261202/objects
project-offloads/base-20261125/work2/aeneas-direct
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/Qq/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/aesop/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/batteries/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/plausible/.lake/build/lib/lean
project-offloads/base-20261125/work2/aeneas/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

- **Manifest template** (copy `lane_run.py` rev 7 from `~/aspis-lead-infra/shared/lane-run/lane_run.py`, sha256 `11a6a063781d`):
```json
{
  "job": "gm-w32-<lane>",
  "format": "pin3",
  "source_revision": "<branch>",
  "source_root": ".",
  "search": [
    "evidence/r2l-pin3-20261202/w32",
    "<lane-dir>"
  ],
  "roots": ["<all modules of the lane>"],
  "paths_file": "<your-paths-file>",
  "admission": "streamb-slots/turn.sh",
  "toolchain": "leanprover/lean4:v4.36.0-rc2",
  "memory_high": "6G",
  "memory_max": "8G",
  "memory_swap_max": "0",
  "lean_mem_mb": 7000,
  "time_limit_s": 600,
  "disk_floor_gib": 64,
  "work_dir": "project-offloads/pv-w32-<lane>-pin3-20261206",
  "objects_dir": "project-offloads/pv-w32-<lane>-pin3-20261206/objects",
  "receipts": []
}
```
Note: do NOT list the already-compiled 4 foundation lanes in `search` once you put `project-offloads/pv-w32-pin3-20261206/objects` in `paths_file` — `lane_run.py` will treat them as `prebuilt` automatically and compile only your lane's modules.

## 6. Remaining Open Lanes in Dependency Order

| Order | Lane | Open files (scope count) | Direct-use files (worktree scan) | Notes |
|---:|---|---:|---:|---|
| 1 | `pv-i3` (`evidence/pv-i3-20261118`) | 364 | 26 (32 direct decls, 0 tighten) | Imports `pv-i2`, `compose`; check `replay-pin3-20261202/MODULES.tsv` for any `v2carry` overrides |
| 2 | `v2carry` (`evidence/v2carry-20261127`) | 76 | 0 in current subset (check full 76 on `publish-pin3-final`) | 6 helpers (`EntryPartialBitsS5Core`, `ReturnShapeS5`, `StorageRawS5Core`, `StoragePostCompilerS5`, `PartialWriterFrameS7Core`, `PartialWriterCellsS7Core`) already compiled in `pv-w32-pin3-20261206` |
| 3 | `ms-carry` (`evidence/ms-carry-20261202`) | 68 | 0 (4 forwarders) | Forwarding / transitive recompile above `pv-i3` & `v2carry` |
| 4 | `pin3` (`evidence/pin3-20261202`) | 19 | 0 (16 forwarders) | Forwarding / transitive recompile (`con/`, `lean/`, `redo/`) |
| 5 | `satisfier-v2` (`evidence/satisfier-20261127`) | 16 | 0 (18 forwarders) | Forwarding / transitive recompile |
| 6 | `quick` (`evidence/quick-20261203`) | 3 | 2 (3 direct decls) | `client-quick` bridge |
| 7 | `redirect` | 2 | — | Redirect layer above `satisfier-v2` / `pin3` |
| 8 | `evidence/r2l-pin3-20261202` | 419 | 147 (1 `DEFINE` `Platform64`, 58 `TIGHTEN_STMT`, 487 `DIRECT`, 1,158 `FORWARD`) | Final prover chain (`lean`, `lean-b3`, `lean-glue`, `lean-s57`, `lean-x8`, `lean-join`, `lean-pall`, `lean-final`, `lean-fix`, `lean-pvfinal`); ends with `PvFinalTheorem` & `PvFinalSat` |
