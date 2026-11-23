# Round 39 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## `genesis_prefunded_unsat38` (AspisPrefundedGenesis39.lean) and `rollover_prefunded_unsat33` (AspisPrefundedRollover39.lean)

| Premise | Class |
|---|---|
| `systemMetas33` | projection of the adopted `SdkInstructionBuilders` row (account lists of `create_account`, `transfer`, `allocate`, `assign`) |
| `Antecedent38 ...` (resp. `Antecedent33 ...`) | the antecedent of `deposit_layer1_38` (resp. `deposit_layer1_33`): `Antecedent26` conjuncts (adopted rows and source-supplied occurrences), `pool ≠ system`, the System-owned page, `HelperLink38` (resp. `HelperLink31`, identification 4(c), not an adopted row), `LastSystemCopyRow38` (resp. `LastSystemCopyRow33`, projection of an adopted row at the occurrence's own arguments) |
| `(root.pre (a 2).key).copied_lamports ≠ 0#u64` (resp. `(a 3)`) | domain condition: the page address holds lamports at the entry state (the pre-funded branches) |

The conclusion is `False`.

## `helperLink_prefix_false38`, `helperLink_prefix_false31`

Structural premises on the root (a decomposition with two or more leading System calls satisfying `PrefixShape26`) and the existence of a helper instruction list `is` (`HelperInstrs31`). No row.

## `helperInstrs_len39`, `amounts_lamports39`

`helperInstrs_len39`: the nonzero-amount condition as a premise on every successful amounts pair. `amounts_lamports39`: the emitted definition only.

## Round 39 helper-side modules (AspisGenesisSysPrepare39, World39, Sites39, Antecedent39)

Premises of `prepare_genesis_system39t` and `prepare_genesis_system39a`: `Fixed10`, `poolAccountInfoClone`, the System-program and native-loader constants, the payer and System-program account flags of the tuple, the nonzero page balance together with `L < max m 1` (resp. `max m 1 ≤ L`), and the observation lists `ObsCreateT39`, `ObsCreateA39` (observations at the tuple's own arguments). `legFacts_of_steps39`, `sites39`, `genesis_cpi_frames39`, `genesis_bodies39`: stated for an arbitrary leg of one to three System calls; their premises are the per-call facts `StepGood39` (program id, emitted builder, metas bound, frame) and the adopted copy-two row at the Token call.
