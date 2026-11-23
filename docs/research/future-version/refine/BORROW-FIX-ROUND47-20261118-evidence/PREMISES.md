# Round 47 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit. Classes as in rounds
40 to 46: ADOPTED row, PROJECTION of an adopted row, CANDIDATE (not adopted), OCCURRENCE, DOMAIN, STRUCTURE, DERIVED.

## Part 1. `TxClass47` and the Token clause of the six kinds

| Item | Statement | Class | Note |
|---|---|---|---|
| `poolAmount12 u s` | unchanged (AspisVaultPoolEffects12.lean:23) | ADOPTED (SPL-LEGACY-EXEC21) | used in `tag12Packs47_of_rows47` |
| `execLink46 u s exec` | unchanged (AspisTransferPacks46.lean:35) | CANDIDATE; identification 4(c) of the join statement (lead, round 46) | the only clause besides `poolAmount12` that the Token clause of the six kinds needs |
| `tag3Packs46 exec token` | not used | DROPPED for the six kinds | no Token instruction of the six kinds has first byte 3 (`receipts_tag12_47`) |
| `tag12Packs47 exec token` (AspisKeepTree47.lean:20) | the packing conclusion of `transferPacks45` for `ix.data.val.head? = some 12#u8`, no decoding premise, no `anc` | PROJECTION of `poolAmount12` through `execLink46` (`tag12Packs47_of_rows47`) | field `spl` of `TxClass47.kind` |
| `ReceiptsTag12_47 token root` (AspisTagTwelve47.lean:45) | every Token receipt of the tree has first data byte 12 | DERIVED for each kind from the kind's Layer 1 conclusion (`TransferChecked10 .. = .ok plan.instruction`, `scopedReceipts16 token [] root = [(plan.instruction,[pool])]`) | `receipts_tag12_47` |
| `TxClass47.kind` other fields (`trace`, `rules`) | as `TxClass45.kind` | `trace`: ADOPTED RUNTIME-CUSTODY21 instance; `rules`: PROJECTION of ADOPTED RuntimeOwnerChange8 at atoms | unchanged |
| classes `failed`, `foreign`, `token` | field for field as `TxClass45` | as in rounds 43 to 45 | `token` class does not use a tag 3 clause |

`tree47` differs from `tree45` in two premises only: `spl : tag12Packs47 exec token` replaces `transferPacks45 exec token`, and the receipt
premise "decodes as a transfer" becomes "first data byte 12". `keep47` and `class_facts47` follow.

## Part 2. Withdrawal at the two-leaf lane

| Item | Class | Note |
|---|---|---|
| `late_encode_gen47 row n m succ before after liveValid afterValid` | `row`: ADOPTED (Option-U64 equality, owner decision 19 November item 14); `succ : U64.checked_add n 1 = some m`: DOMAIN; `before`, `after`: DOMAIN (the indices of the statement); `liveValid`, `afterValid`: DOMAIN (plain validation) | `late_encode_one4` is the case n = 1, m = 2 |
| `withdrawal_result_validation47 n m succ nPos mPos mBound row ..` | `row` ADOPTED; `succ`, `nPos`, `mPos`, `mBound`: DOMAIN; nonzero keys, canonical root and frontier, `routed`, `emptyOk`, `emptyCanonical`: DOMAIN (as `withdrawal_result_validation4`) | the result value is `ResultValue47 m ..`, next index `m` |
| `withdrawal_result_validation_two47` | same at n = 2, m = 3; `oldIndex : old.tree.next_leaf_index = 2#u64` | `checked_two_three47` by `decide` on two literals |
| `layout_from_page47` | `fixed`: STRUCTURE (Fixed10, unchanged); `thenSome : ObsThen20` (core `Bool.then_some` observation): OCCURRENCE, as in `layout_from_page20`; `page` (the current-page validation equation): the join obligation of `layout_from_page20`, unchanged; `indexTwo`, `nextZero`, `unique`: DOMAIN | `layout_from_page20` is the case index 1 |

Not part of this round: the registry, master, checkpoint and page images for index 2, the loader chain from the lane tree
(`initial_tree19` replaced by a given tree), the observation joins of rounds 19 to 25 at index 2, the agreement of the deposit's
post-state with the withdrawal's pre-state.

## Part 3. System-created kinds, create_account branch

`tx_class47_genesisSystem` (AspisGenesisSysClass47.lean:40) and `tx_class47_rolloverSystem` (AspisRolloverSysClass47.lean:38): the
hypotheses are those of `tx_witness42_genesisSystem` and `tx_witness42_rolloverSystem`, unchanged and in the same order; no hypothesis is
added or dropped. Their classes are as recorded for rounds 40 and 42: `poolSystemTokenDistinct` ADOPTED; `poolCreateAccount` builder row
ADOPTED; `systemMetas33`, `systemMetasExist33` builder projections (as round 40); `chunks` (`poolChunksM31_12`) ADOPTED; `separation`
ADOPTED (owner decision 19 November item 13); `distinct`, `tokenKey`, `systemKey`, `nonzeroKeys`, `nonzeroBindings`, `zeroLamports`,
`builderEq`, `programsDifferent`, `poolNotSystem`: DOMAIN / OCCURRENCE at the tuple's own arguments. Row S enters through the witness's
own conclusion `SystemBodies26 system root` as before (still the pending owner item).

Facts derived in this round and not assumed: the System call's atom keeps every owner except the page's, and the page's change
from System to Pool is `RuntimeOwnerChange8 system system true []` (`own0`): the page is System-owned (`Accounts38`/`Accounts30` set the owner of the
page index), with empty entry data (`EntryImages38`/`EntryImages30` at the page index and
`cells_at28`/`cells_at30` from the adopted data separation). `OwnerRow44` existentially quantifies the writable flag, so the proof supplies `true`; the page's `is_writable` field in the entry
infos (true in `Accounts28`/`Accounts30`) is not consulted by that projection. The packing of the Token call from the state after the System call
(`copies_pack46` with `before = b'`): the two token accounts differ from the page and the payer (`distinct`). `sys_shape47`'s premises
`own0`, `own1`, `own2`, `pack` are DERIVED in both theorems; `systemNotToken` is DERIVED from `poolSystemTokenDistinct`.

The pre-funded branches (transfer, allocate, assign and allocate, assign) are not covered in the kind class.
