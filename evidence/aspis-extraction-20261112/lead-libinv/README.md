# Library-defined Lean declarations used by the on-chain emissions at 80a44547ef4

SUPERSEDED (15 November) by the privacy lead's Lean-resolved inventory (`import Aeneas`, `env.find?`), which finds
verifier 178 and Pool 137 names: this name-suffix scan misses 88, nearly all the macro-generated scalar families
(wrapping/checked operations, to/from_le_bytes, saturating_sub, scalar Clone/Copy/PartialEq/Ord/Default instances).
Kept for the record.

Status: target not yet established. An inventory, not a check: which declarations of the Aeneas Std library (native
library of Aeneas 0d21a9ec, host tree `W/x3/aeneas-src/backends/lean`) the emitted verifier and Pool reference, so that
the library models can be compared with Rust on the union of the client's and the programs' uses (the privacy lead's
library-model audit, started after lane Y2 found `Vec.insert` failing at `index == len` where Rust appends).

- Emissions: lane F3's X7 run of aspis-next 80a44547ef4 (`W/f3/r2g/x7c/runs/r2g-80a44547ef4`), `Funs.lean` and
  `Types.lean` only (the externals files are trust rows, not library definitions).
  Verifier `Funs.lean` sha256 69cebbeb698b24f353ef9a9f956290acfc2068fec299fe6974529f959216e700;
  Pool `Funs.lean` sha256 0d92e6ef3b00254724062ada63927527227fc765d6806ea036a90d9d715e1758.
- Script `libinv.py` (copied here); host scope LEAD-libinv-1 (FV_CAP_G=2): exit 0, wall 0:01.46, peak RSS 22,964 kB.
- Result `libinv-80a44547ef4.tsv`: 1,683 library declarations scanned; the verifier references 116 of them, the Pool
  87. Columns: emission, full library name, kind, defining file:line, reference count.
- Method and limits: a dotted identifier in the emission resolves to a library declaration whose full name equals it
  or ends with it (the emission opens `Aeneas` and `Aeneas.Std`); where several match, the `Aeneas.Std` one with the
  shortest name is taken, so a rare mis-resolution is possible. Operator notations (`+`, `<<<`, casts) resolve through
  instances and are not resolved here; the `#op` lines are raw token counts, and those of `-` and `/` include comment
  and path characters, so they are not meaningful. Unchecked arithmetic of the deployed build (overflow checks off)
  appears as the library's `wrapping_*` operations (verifier 548 wrapping_add, 143 wrapping_sub, 243 wrapping_mul;
  Pool 246, 11, 29), and checked arithmetic as `checked_*`; whether each library definition matches Rust is what the
  audit is for.
