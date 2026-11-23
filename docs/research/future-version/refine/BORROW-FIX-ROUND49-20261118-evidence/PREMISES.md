# Round 49 hypotheses, by theorem and class

Classes: ROW-F, ROW-G (adopted SPL Token rows, projection form); ADOPTED (an adopted row or runtime class already carried by the
round 41 to 47 kind class); DOMAIN (a condition on the vault image or the transaction, no trust content); RESTATED (a conjunct of an
earlier antecedent, unchanged).

| Theorem | Hypothesis | Class |
|---|---|---|
| `nonNative_of_touch49`, `no_debit_frozen49` | `frozenRefuses49 exec token` | ROW-F, corrected: transfer and burn only (processor lines 249-251, 601-603) |
| | `Live11 (b key)`, `NonNativeShape48 token (b key)` | DOMAIN: owner is the Token program, 165 bytes, native bytes zero, state byte 1 or 2 |
| | the call decodes to a transfer or burn with the vault as endpoint | the claim's own case split, not an assumption |
| `toggle_effect49`, `thaw_amount49`, `thaw_gap48_excluded49` | `freezeThawState49 exec token` | ROW-G (item 25) |
| | first data byte 10 or 11, first account meta is the vault, vault image of width 165 | DOMAIN |
| `frozen_gap_unrelated49` | none beyond `ix.program_id = token`, data `[24]` | counterexample theorem |
| `full_of_weak16`, `full_of_weak29`, `full_of_weak34`, `full_of_weak24`, `full_of_weak40` (two modes) | the weak antecedent of the kind | RESTATED with `NonNative3` replaced by `NonNativeShape48` and `Live11` at the vault (DOMAIN) |
| | `frozenRefuses49 exec token`, `Raw6 writes exec root` | ROW-F; the runtime trace relation of the kind class (ADOPTED RUNTIME-CUSTODY21 instance, as in `TxClass47.kind`) |
| `full_of_weak24` | `poolThenSomeUsize24` | ADOPTED row E (item 18), as in `Tx41.withdrawal` |
| `full_of_weak40` | `poolSystemTokenDistinct`, `systemMetas33`, `SystemBodies26 system root` | ADOPTED rows (the rows bundle of `Tx41`, row S item 20) |
| `Tx49.toTx41`, `toClass47`, `sequence_solvency49` | the fields of `TxClass47.kind` (writes, exec, trace, rules, `tag12Packs47`) plus `frozenRefuses49` | as in round 47, plus ROW-F |
| `sequence_solvency49` | `TxClass47`'s `failed`, `foreign` and `token` constructors unchanged | the `token` constructor still carries `AmountDomain6` (state byte 1 at the vault before every third-party Token call): RETAINED |
