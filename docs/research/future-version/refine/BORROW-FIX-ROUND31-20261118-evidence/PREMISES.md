# Round 31 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## Hypotheses of `deposit_layer1_31` (`Statement31`)

`Antecedent31` = `Antecedent26 .rollover` (22 conjuncts, unchanged) plus four named conjuncts (`pool ≠ system`, `PageSystemOwned30`, `HelperLink31`, `LastSystemCopyRow31`); further hypotheses `SystemBuilderAccounts31`, `CpiFrames26 root`, `SystemBodies26 system root`, `poolSystemTokenDistinct`.

| Premise | Class | Change against round 30 |
|---|---|---|
| `Fixed10`, `PoolBorrowCarried`, `poolAccountInfoClone`, `ReadMetadata10`, `EntryData`, `EntryLamports`, `EntryOwner`, SPL-LEGACY copy-two and amount-effect rows inside `AtSuccessfulSites26`, `ReachedInvocation`, `stackHeightAt`, `AllCallsSucceeded` | adopted rows / runtime rows, as in `Antecedent26` | none |
| `AtSuccessfulSites26`, handler equation, `ModeEntry26`, `NonNative3`, key distinctness, depth equations | source-supplied occurrence and argument-determined facts, as in `Antecedent26` | none |
| `CpiFrames26 root` | adopted RuntimeCpi METAS-form unpassed-account clause at the System call and the Token call | none |
| `poolSystemTokenDistinct` | adopted SdkConstant row | none |
| `LastSystemCopyRow31 a root` | instance of the adopted RuntimeCpi + S2TrustedSdkBorrow copy-out row (`copyOneStateAt`), taken once at the last System call of the entry body, with the execution function equal to the emitted `account_write.invoke_signed_copy_v1` (the adopted row `invokeSignedCopyOne`) | NEW; replaces the physical content of `ReadBack30` |
| **`HelperLink31 pool system a root`** | **candidate, not adopted**: source-supplied occurrence fact: the instructions of the System calls of the entry body, in order, are the instructions `create_or_allocate_pda_copy_v1` builds from its arguments (the rent sysvar value, the two amounts of `fresh_account_creation_amounts_v1` and the unseeded builders `create_account`, `transfer`, `allocate`, `assign`). The System analogue of the Token site, where `AtSuccessfulSites26` identifies the call with `plan.instruction` | NEW |
| **`SystemBuilderAccounts31`** | **candidate SDK row, not adopted**: the account lists of the four unseeded System builders (solana-system-interface 1.0.0): `create_account payer target ..` and `transfer payer target ..` list exactly payer and target; `allocate target ..` and `assign target ..` list exactly target | NEW; replaces `SysMetas30` and the witness premise `SystemMetas30` |
| **`SystemBodies26 system root` (row S)** | **candidate, not adopted** (owner decision pending) | unchanged |
| `pool ≠ system` | domain condition | unchanged |
| `PageSystemOwned30` | restriction of the statement (System-created page) | unchanged |

Removed as hypotheses: `ReadBack30` (now `readback_of31`), `SysMetas30` (now `sysmetas_of31`), and the witness premise `SystemMetas30` on the builder instruction (now `systemMetas_of_builder31`).

## What each removed premise became

| Round 30 candidate | Result | Theorem | Needs |
|---|---|---|---|
| `ReadBack30` | derivable only with a named extra fact | `readback_of31` (with `helper_shape31` computing the helper's final call from its emitted definition) | `HelperLink31`, the copy-row instance `LastSystemCopyRow31`, the adopted clone row |
| `SysMetas30` | derivable only with named extra facts | `sysmetas_of31`, `instr_metas31` | `HelperLink31`, `SystemBuilderAccounts31`, a helper run from the handler success (`helper_run31`) |
| `SystemMetas30` on the witness builder instruction | derivable only with a named extra fact | `systemMetas_of_builder31` | `SystemBuilderAccounts31` |

Not derivable from the emitted definitions: the four System builders are opaque external declarations of the pinned emission (`solana_system_interface.instruction.create_account`, `transfer`, `allocate`, `assign`), so no instruction list can be computed from them. Not derivable from the adopted builder rows: `adopted_rows_leave_metas_open31` (an instruction with one extra read-only meta satisfies the system program id and the writable bound and violates the metas bound).

## Finding, compiled (`readback_finding31`)

The round 30 statement "without a link between the System call's physical post-state and the helper's copy the page-write guard is not derivable" is now compiled. The trace `RolloverRoot31 c` (round 30 witness trace; the page left by the System call is empty, the final state empties the vault data) satisfies `Antecedent26 .rollover`, `CpiFrames26`, candidate row S, `PageSystemOwned30` and `SysMetas30`; `ReadBack30` fails on it and `Frames4 pool token vault [] root` fails. Hypotheses: those of the round 30 satisfier `rollover_antecedent30` (the observation-level facts of the witness) and the four helper-run observations of `extras30`.

## Witness

`helper_link_witness31`: on the round 30 witness trace (single `create_account` call) `HelperLink31` holds from the same observations. `copy_row_consequent31`: the consequent of the copy-row instance at the observed occurrence holds (the page after the System call is `CreatedPage30`). Not built: one theorem `Whole31` showing `Antecedent31` and `SystemBuilderAccounts31` together on the tuple. The round 30 theorem `rollover_whole_and_consistent30` takes the metas premise before the observation list, while `SystemBuilderAccounts31` gives it from an observation, so `Whole31` needs the round 30 proof restated. `LastSystemCopyRow31` quantifies over every seed list and index of the opaque `invoke_signed_copy_v1`; its truth on the witness is not proved from the observations, only its consequent at the observed occurrence.
