# Round 28 premises

Every hypothesis of `genesis_whole_and_consistent28` (AspisGenesisWhole28.lean:19) with its class. No hypothesis carries a conclusion. No new axiom, no `sorry`, no `native_decide`. The four load computation targets of round 12 are not premises: they are instantiated by the POOL-HASH theorems (`master_codec3`, `note_commitment_success`, `deposit_lane_success`, `single_output_success`), and the genesis lane and first-leaf append by `genesis_lane_targets27`.

## Adopted rows and owner decisions

| Premise | Class |
|---|---|
| `fixed : Fixed10` (eleven rows) | adopted, unchanged |
| `chunks : poolChunksM31_12` | adopted, owner decision of 18 November item 11 (note commitment) |
| `keyReturnTotality : PubkeyBytesTotality14` | adopted, owner decision of 19 November item 12 |
| `separation : poolAccountsAt28` | item 13 of 19 November in occurrence form for the ten entry infos of this one invocation (new file `contracts/EntryAccountSeparation_poolAccountsAt28.lean`; the eight-entry form is `poolAccountsAt23`); it asserts nothing about an address listed twice |
| `systemTokenRow : poolSystemTokenDistinct` | adopted (round 26) |
| `PoolBorrowCarried cells`, `poolAccountInfoClone` | adopted rows; antecedents of the last implication of the theorem |

## Stated domain conditions

`pool ≠ token` (a conjunct of Antecedent26); `pool ≠ system` (NOT a conjunct of Antecedent26: the emitted selection tests the page owner against the System id first, so this satisfier needs it; it restricts the witness only); `Distinct28`: the ten keys are pairwise distinct (the Antecedent26 clause, which the emitted `require_unique_accounts` enforces); role keys `(raw 7).key = token` and `(raw 9).key = system` (the precheck of `require_payer_and_system_program` forces the second); `NonzeroKeyDomain28` (master, mint and Token keys differ from the zero key); the four policy and binding byte arrays are not all-zero.

## Primitive observations, `Obs28` (AspisGenesisWitness28.lean:61)

Each item is one instance of one row.

| Items | Row |
|---|---|
| `try_borrow_data` and `Ref.deref` of master, lane (three sites), page (four sites), mint, source, vault; carried cell equations | S2TrustedSdkBorrow (borrow, deref, `PoolBorrowCarried`) |
| `Pubkey.to_bytes` of master, lane, Token, mint, source authority, vault authority; `new_from_array` of mint, source and vault authorities and of the zero key; `as_ref` | SdkTypeModels (`poolPubkeyBytes`, `poolAsRef10`); every distinct key has a byte representation by item 12 |
| `create_program_address` of master and lane; `find_program_address` of the page, the vault and the vault authority | SdkAddressDerivation (`poolFind10`, `poolFindCreate`) |
| `data_len`, `data_is_empty`, `lamports` for each of the ten accounts | S2 metadata (`ReadMetadata10`) |
| five `AccountInfo.clone` of the settlement window (source, mint, vault, authority, Token program) | `poolAccountInfoClone` |
| `invoke_copy_two_v1` at the settlement slice | RuntimeCpi copy-two occurrence (`copyTwoDataAt`) |
| `write_account_data_v1` of the lane (768 bytes) and of the page prefix (128 bytes) | write rows (`WriteAt10` occurrence) |
| `solana_sdk_ids.system_program.id`, `native_loader.id`, `bpf_loader.id`, `LEGACY_SPL_TOKEN_PROGRAM_ID` | SdkConstant |
| `Rent.is_exempt` of the page lamports at 8256 bytes | Rent exemption read, as in the round 21 marker preparation |
| `runtime_stack_height_v1`, `TRANSACTION_LEVEL_STACK_HEIGHT` | RuntimeStackHeight |

## Consistency of Obs28

`ObsConsistent28` (AspisGenesisConsistency28.lean:103), proved by `obs_consistent28` (:115) independently of Obs28: for the borrow, key, PDA, metadata, write, constant and Rent tables of the ten-account observation list, equal arguments are assigned equal results. This is the finite functionality check of rounds 13 and 14, not a model of the opaque externals. It uses the item 12 byte totality and the item 13 separation.

## Not assumed

No source-handler success, no physical admission, no System call, no candidate row. Candidate row S is not a premise: `genesis_system_bodies28` derives `SystemBodies26` from `system ≠ token` because the body has no System call.
