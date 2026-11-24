# BORROW-FIX round 63 — symbolic word slice

Status: target not yet established.

The X21 environment is pinned at `25693841f3e`; the ordered search path and attempt receipts are in [the evidence directory](BORROW-FIX-ROUND63-20261118-evidence/COMPILES.json). The final source is [AspisMasterWord63.lean](../lean/refine/AspisMasterWord63.lean). This is a local list and source-helper result; it is not the master codec or a source-to-model refinement. Owner decisions 32 and 33 remain adopted; this result does not use them. Item 31 remains suspended.

The exact statements, with all hypotheses, are:

```lean
theorem word_slice63 (before after : List U8) (word : U64) :
    (before ++ (core.num.U64.to_le_bytes word).val ++ after).slice
      before.length (before.length + 8) = (core.num.U64.to_le_bytes word).val

theorem word_write_slice63 (bytes : List U8) (offset : Nat) (word : U64)
    (bound : offset + 8 ≤ bytes.length) :
    (List.setSlice! bytes offset (core.num.U64.to_le_bytes word).val).slice offset (offset + 8) =
      (core.num.U64.to_le_bytes word).val

theorem word_write_read63 (bytes : List U8) (offset : Nat) (word : U64)
    (bound : offset + 8 ≤ bytes.length)
    (hsize : ((List.setSlice! bytes offset (core.num.U64.to_le_bytes word).val).slice
      offset (offset + 8)).length = (8#usize).val) :
    core.num.U64.from_le_bytes (Array.make 8#usize
      ((List.setSlice! bytes offset (core.num.U64.to_le_bytes word).val).slice
        offset (offset + 8)) hsize) = word
```

`word_slice63` is at line 9, `word_write_slice63` at line 14, and `word_write_read63` at line 22. The bound ensures the eight-byte write fits; `hsize` supplies the array constructor's length proof. The last theorem uses the existing `u64_bytes_roundtrip`. These results do not establish that the emitted writer has the described list effect, nor that later writes preserve the bytes, nor that the emitted reader uses that slice.

The final compile `BF63-word-06` exits 0 with only `propext`, `Classical.choice`, and `Quot.sound`. Earlier attempts and their source hashes, failures and printed axioms are in the receipt. Attempts 02, 04 and 05 are failed proof elaborations; their `sorryAx` output is not a successful result. No raised limit was used.

Stopped at item 1: the scalar list fact is proved, but the emitted arbitrary-offset writer/reader connection, bool and eight-entry array invariants, and their composition are open. `MasterCodecGoal60` remains a premise. Item 2 was conditional on item 1 and was not attempted. No source-shaped checkpoint run or composed withdrawal witness is established. Next, connect the emitted mutable slice operation to `word_write_read63`, establish non-overlap/frame facts for successive writes and the eight-entry loop, and only then compose the master codec. No unchanged compile was replayed.

landing check exits 0.

Status: target not yet established.
