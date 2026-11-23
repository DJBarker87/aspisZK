# Round 38 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## Hypotheses of `deposit_layer1_38` (`Statement38`, AspisGenesisSysStatement38.lean:30)

| Premise | Class |
|---|---|
| `poolSystemTokenDistinct` | adopted row (SDK constant: the System program id is not the Token program id) |
| `systemMetas33` | projection of the adopted `SdkInstructionBuilders` row (account lists of `create_account`, `transfer`, `allocate`, `assign`; contract file of round 33, pinned source quoted) |
| `Antecedent26 .genesis` conjuncts (`Fixed10`, `EntryData`, `EntryLamports`, `EntryOwner`, `PoolBorrowCarried`, `poolAccountInfoClone`, key separation, non-native vault, `ReadMetadata10`, stack heights, `AllCallsSucceeded`, `pool ≠ token`, System and Token identifiers) | adopted rows, runtime rows, SDK constants, domain conditions |
| `ModeEntry26 pool system .genesis` | guard on the entry image (pure branch condition; the handler equation also implies it) |
| `AtSuccessfulSites26 .genesis` | source-supplied occurrence of this execution's successful snapshots (identification 4(c): the Token call rows `copyTwoDataAt`, `amountEffectAt`, the two write sites). The System calls are not part of it |
| handler equation `process_pair_forest_deposit_with_runtime_v1 ... = .ok (.Ok (), runtimeOut)` | the success of the emitted entry code on the supplied tuple |
| `pool ≠ system` | domain condition |
| `PageSystemOwned38` (Shape38:31) | restriction of the statement: the entry owner of the page (index 2) is the System program (the `CreateOrAllocateSystemOwned` case of `PageFresh26`) |
| `HelperLink38` (Link38:37) | identification 4(c), the System analogue of the Token site: the System calls of the entry body, in order, carry the instructions the helper `create_or_allocate_pda_copy_v1` builds from its arguments. Not an adopted row; not computable from the emission (the emission carries no call trace) |
| `LastSystemCopyRow38` (Link38:50) | instance of the adopted copy-out row `copyOneStateAt` at the last System call, at that call's own seeds and index (`SignerSeeds30 (PageSeeds30 s 0 bump)`, `1`), where `s` and `bump` are the values the emitted entry code computes. The weakening of the all-arguments form shown in round 33 |
| `CpiFrames26 root` | adopted RuntimeCpi METAS-form unpassed-account clause at each child call (the System calls and the one Token call) |
| `SystemBodies26 system root` | candidate row S (not adopted, with the owner): a System call changes only the accounts named in it and makes no further calls |

Derived inside `deposit_layer1_38`, not premises: `ReadBack38` (`readback_of38`) and `SysMetas38` (`sysmetas_of38`), from `HelperLink38`, `LastSystemCopyRow38`, `poolAccountInfoClone` and `systemMetas33`; `AntecedentB38` (`antecedentB38_of38`).

Dropped against `Statement33` (rollover, System-created page): nothing; added: nothing beyond the layout (ten accounts, page at index 2, payer 8, System program 9, page number zero, 128-byte prefix). Against `Statement29` (genesis, program-owned page): the added premises are exactly those above that mention the System calls (`systemMetas33`, `poolSystemTokenDistinct`, `pool ≠ system`, `PageSystemOwned38` in place of `PageProgramOwned29`, `HelperLink38`, `LastSystemCopyRow38`, `SystemBodies26`).

## Hypotheses of `genesis_system_witness38` (AspisGenesisSysJoint38.lean:143)

| Hypothesis | Class |
|---|---|
| `fixed : Fixed10`, `keyReturnTotality` (`PubkeyBytesTotality14`), `chunks` (`poolChunksM31_12`), `separation` (`poolAccountsAt28` at the ten infos, the occurrence of owner decision item 13), `systemTokenRow` (`poolSystemTokenDistinct`), `builderRow` (`poolCreateAccount`: the program id of the `create_account` instruction is the System program) | adopted rows |
| `PoolBorrowCarried cells`, `poolAccountInfoClone` (premises of the final implication) | adopted rows |
| `boundRow` (`systemMetas33`), `existRow` (`systemMetasExist33`) | projections of the adopted `SdkInstructionBuilders` row (`existRow` is used only to give the witness the payer and page among the metas of the call; no Layer 1 theorem uses it) |
| `programsDifferent : pool ≠ token`, `poolNotSystem : pool ≠ system`, `distinct` (ten distinct keys), `tokenKey`, `systemKey`, `nonzeroKeys`, `nonzeroBindings`, `zeroLamports` (the fresh page holds no lamports at entry) | domain conditions and key choices of the tuple (real deployment keys supplied as hypotheses). `zeroLamports` is needed for the observation list to be jointly satisfiable: the metadata table and the `create_account` leg both observe the page's lamports |
| `builderEq` (`create_account (raw 8).key (raw 2).key (max m 1) 8256 pool = .ok ix`) | observation of the builder at the tuple's own arguments |
| `Obs38` (premise of the final implication): load, selection (system id, lane key bytes, address derivation at page zero, emptiness of the page), plan, settlement, the System leg (Rent.get, emptiness, minimum balance, zero lamports, three clones, the builder, the signed copy invocation and its result `CreatedPage30 pool lam`), the exemption check at `lam`, the lane borrow and the two write observations, the per-account length, emptiness and balance tables, stack heights, System and native-loader identifiers | observations: results of the calls the execution makes, at their own arguments (the tuple). No statement about any other argument of any opaque function |

Not hypotheses of the witness (proved on the tuple): `HelperLink38` (`helper_link_witness38`), `LastSystemCopyRow38` (`last_copy_row_witness38`), `SystemBodies26 system root` (`genesis_sys_bodies38`), `CpiFrames26 root`, `PageSystemOwned38`, `ReadBack38`, `SysMetas38` (`extras38`), the handler equation (`handler_genesis_system38`), `Antecedent26 .genesis` (`genesis_sys_antecedent38`).

The page of the tuple is owned by the System program (`Accounts38`), writable, not a signer, not executable, with empty data (`EntryImages38`) and zero lamports. The preparation realised is the zero-lamport branch of the helper (one `create_account` call); the one-to-three call shapes of `Statement38` are not all realised by the witness (the `transfer` + `allocate` + `assign` and `allocate` + `assign` branches have no witness; their instruction lists are covered by `HelperInstrs31` in the Layer 1 derivation).

The witness is relative to `Obs38` and these hypotheses; it is not a model of the opaque externals. Every opaque function is observed only at the arguments the execution passes to it; `ObsConsistent38` is the finite check that equal arguments in the lists get equal results.
