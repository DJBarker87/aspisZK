# Round 42 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit. Classes as
in rounds 40 and 41: ADOPTED row, PROJECTION of an adopted row, CANDIDATE (not adopted), OCCURRENCE (observation at
the tuple's own arguments), DOMAIN, DERIVED. "Witness hypotheses" means the hypotheses of the cited earlier witness,
unchanged and with their earlier classes (see that round's PREMISES or record); only the additions are listed here.

## Added by round 42, all kinds

| Hypothesis | Where | Class |
|---|---|---|
| `fp`, `prior`, `nonce` | the universally quantified fee payer, its pre-fee balance and the optional durable-nonce account with its prior data | free variables, no assumption |
| `nonceSystem : nonce = some (nk, d) -> (root.pre nk).copied_owner = system` | after the observation hypotheses | DOMAIN: a durable-nonce account is System-owned in the entry state; it is exactly the clause under which `preprocess13` lets the validator change that account's data |
| `systemId : system_program.id = .ok system` | ExistingSamePage and withdrawal theorems; read from the antecedent in the four fresh-page kinds | OCCURRENCE (SDK constant at the tuple's own argument) |
| `systemTokenRow : poolSystemTokenDistinct` | ExistingSamePage and withdrawal theorems; already a hypothesis of the genesis witnesses; added to the rollover program-owned theorem | ADOPTED |

## Per kind

| Theorem | Witness hypotheses of | Additional premises | Constructor inhabited |
|---|---|---|---|
| `tx_witness42_existing` | `relative_whole_and_consistent23` | `systemId`, `systemTokenRow` | `existingSamePage` (`Antecedent16`, `TokenFrame17m`, `TxFacts41`) |
| `tx_witness42_genesisOwned` | `genesis_witness29` | none | `genesisProgramOwned` |
| `tx_witness42_rolloverOwned` | `rollover_owned_witness34` | `systemTokenRow` | `rolloverProgramOwned` |
| `tx_witness42_genesisSystem` (create_account branch) | `genesis_system_witness40c` (includes `poolNotSystem`, `builderRow`, `boundRow`, `existRow`, `systemTokenRow`, `builderEq`) | none | `genesisSystemCreated`; `AdoptedRows41 = (systemTokenRow, boundRow)`; row S is the witness's own conclusion `SystemBodies26 system root` |
| `tx_witness42_rolloverSystem` (create_account branch) | `rollover_system_witness40rc` | none | `rolloverSystemCreated`; same |
| `tx_witness42_withdrawalV1` | `relative_whole_and_consistent25` (`thenRow` is row E) | `systemId`, `systemTokenRow` | `withdrawal` |
| `tx_witness42_withdrawalV2` | `withdraw_v2_witness35` (`thenRow` is row E) | `systemId`, `systemTokenRow` | `withdrawal` |

Row S enters only the two System-created kinds, as in `Tx41`; there it is not a hypothesis of the witness but the
witness's conclusion (`SystemBodies26 system root` holds on the witnessed tree). Row E (`poolThenSomeUsize24`,
CANDIDATE) is a hypothesis of both withdrawal theorems, as in the round 25 and 37 witnesses.

## `TxFacts41` fields on the constructed transaction

`TxOf42 root before = (<[root], before, root.pre, root.post, before, true>, [(root, [])])` and
`Rss42 token root = [scopedReceipts16 token [] root]`.

| `TxFacts41` field | How it holds | Class |
|---|---|---|
| `systemDifferent` | `systemTokenRow system token systemId tokenId` | ADOPTED row applied to `systemId` and the antecedent's `tokenId` |
| `preprocess` | `preprocess42`: entry is `root.pre`; before is `Preimage42 root.pre fp prior nonce` (owners unchanged, fee payer balance `prior`, nonce data `d`); the System id is `systemId`, owners agree, data agree except at a System-owned nonce account | DERIVED from `systemId`, `nonceSystem` |
| `committed` | `rfl` (committed flag is `true`) | construction |
| `rootEnumeration`, `soleRoot` | `rfl` | construction |
| `threading` | `Thread21.cons root [] _ _ rfl (Thread21.nil _)` | construction |
| `receiptAssembly` | `rfl` | construction |
| `onlyPool` | `poolCalls_*42`: the entry call is addressed to the Pool; every other call node of the witness tree is addressed to the Token program, the System program (`builderRow`, `systemId`, `poolNotSystem`) or the selected verifier (`(a 9).key`, from `WithdrawAntecedent18` and the verifier conclusion); no other call node exists | DERIVED |
