# Round 48 premises

No new axiom, no `sorry`, no `native_decide`, no raised limit. Classes: ADOPTED row, PROJECTION of an adopted row, CANDIDATE
(not adopted), OCCURRENCE, DOMAIN, STRUCTURE, DERIVED.

| Item | Statement | Class | Note |
|---|---|---|---|
| `frozenRefuses48 exec token` (contracts/SPL_LEGACY_EXEC21_frozenRefuses48.lean) | a successful Token instruction (`exec r.1 before = some after`) whose decoded operation (`instructionOp3`) is a transfer, burn or close has no frozen source or destination in `before` | PROJECTION of ADOPTED row F (OWNER-DECISIONS item 21, SPL Token) | hypothesis of `nonNative_of_touch48`, `no_debit_frozen48`; the gap theorem exhibits an `exec` satisfying it |
| `FrozenAccount48 token a` | Token-owned, 165-byte image, state byte (offset 108) equal to 2 | DEFINITION | the frozen token account of row F |
| `amountEffect3 exec token` | unchanged | ADOPTED (SPL-LEGACY-EXEC21) | only in the statement of `frozen_amount_gap48` (an `exec` satisfying it) |
| `Live11 (b key)`, `NonNativeShape48 token (b key)` | the vault's state byte is 1 or 2; owner, length 165, native bytes zero | DOMAIN | hypotheses of `nonNative_of_touch48`; `Live11` is a conjunct of `Inv44` and is preserved by every class of `TxClass47`; the shape is not yet derived from `Initial11` and `Inv44` |
| `TokenEffects4 .. (.call ix .. true body)` | unchanged definition | STRUCTURE | hypothesis of `tokenEffects4_nonNative48`, `tokenEffects4_excludes_frozen48` |
| `program : ix.program_id = token`, `data : ix.data.slice.val = [11#u8]` | an instruction for the legacy Token program with data the single byte 11 | DOMAIN | hypotheses of `frozen_amount_gap48` (any such instruction) |
