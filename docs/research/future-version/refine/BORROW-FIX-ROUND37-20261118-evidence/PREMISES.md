# Round 37 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## AspisV2Load37.lean and AspisV2Prefix37.lean (item 1)

| Theorem | Hypothesis | Class |
|---|---|---|
| `request_accounts37`, `load_relative37` | `Fixed10`; `ClosedLoad19` (`load_relative37` only); the nonzero list of the load (now without a registry authority); the byte observations of the pool, master, checkpoint keys and the lane address | adopted rows; the four closed groups proved in round 25 (`closed_groups25`); domain conditions; observations at the tuple's own arguments |
| `token_plan37` | `Fixed10`; key injectivity of `raw`; `(raw 15).key = token`; `to_bytes` of every key of the tuple; `ObsTokenPlan21` | adopted rows; tuple construction; observations at the tuple's own arguments |
| `relative_prefix37` | `Fixed10`; `ClosedLoad19`; `ClosedMarker21`; key injectivity; system and Token keys; `to_bytes` of every key; nonzero list; `hints.next_page = 0` | adopted rows; closed groups (proved in round 25); tuple construction; observations; domain condition; the emitted layout requires a zero next-page hint for a withdrawal, as in round 22 |

Reused unchanged because they do not read account 9's owner: `load_local20`, `load_fields20`, `split_wire20`, `page_boundary20`, `layout_from_page20`, `marker_address21`, `marker_plan21`, `prepare_from_plan21`, `payer_corrected20` (accounts 5 and 6 equal their `Accounts20` values).

## AspisV2Consistency37.lean and AspisV2ObsConsistent37.lean (item 2)

| Theorem | Hypothesis | Class |
|---|---|---|
| `pd_seeds_equal37`, `v2_create_seeds37` | none | |
| `tail_consistent_v2_37`, `obs_consistent_v2_37` | `Fixed10`; injectivity of the account keys, of the borrow guards and of the data handles; `to_bytes` of the key list, of the registry key, of the upgradeable loader key and of the two programdata keys; `new_from_array` of the zero key | adopted rows; observation-model parameters (distinct accounts have distinct keys, guards and data handles); observations at the tuple's own arguments |
| | `hpd : registryBytes = bytes 9 → pdR = pdE` | determinism of the derivation: when the two programdata seed lists are equal (same program bytes and same stored bump) the two outputs coincide. It is not a deployment fact and it asserts no distinctness. In the witness it holds because the registry programdata address is chosen as the registry program bytes and the entry programdata address as the verifier program bytes |

Key-distinctness conditions used by the tables: none. The ten `create_program_address` inputs are pairwise distinct by their seed lists (distinct first seed constant, or distinct length: the programdata lists have length 2, no other list does), except the two programdata lists, which agree only if registry program bytes equal verifier program bytes and the two stored bumps agree; then `hpd` gives equal outputs. No fact about the registry program, the Pool, the loaders or the verifier is assumed in the tables. The V2 tables carry no `find_program_address` entry for the registry or the entry (the V2 branch uses stored bumps); the vault-authority `find` and its relation to the authority `create` are kept.

## AspisV2Complete37.lean (item 3, completion)

| Theorem | Hypothesis | Class |
|---|---|---|
| `verifier_invoke_v2_37` | `Fixed10`; key injectivity; account 9 owner the upgradeable loader, executable, not signer, not writable; accounts 10 and 16 metadata; the ids `bpf_loader.id` and `bpf_loader_upgradeable.id`; the decode of the result image; `ObsVerifierClones22`, `ObsVerifierCall22`; the allocation observation | adopted rows; tuple construction; observations at the tuple's own arguments |
| `complete_observed_v2_37` | `Fixed10`; key and data-handle injectivity; `pool ≠ token`; `(raw 9).key ≠ pool` and `≠ token`; `(raw 15).key = token`; `new_from_array` and `to_bytes` of the registry key and of the upgradeable loader key; `to_bytes` of every key; one nonzero list (pool, verifier, registry program, binding, profile, release, loader bytes, the two programdata addresses and two hashes); `activation ≤ slot`; `delay ≠ 0`; the request, master and checkpoint equalities; the lane counter shape; the request encoding and its tag; the result-statement, next-lane and result codec facts; `prepared` (the output of `relative_prefix37`); the borrow and clone rows; `ObsV2_37` | adopted rows; deployment conditions (the Pool, the legacy Token program and the verifier program are three different programs); tuple construction; domain conditions (encoders, decoders, V2 registry delay and activation); local precursors discharged at the joint application; the S2 trusted SDK rows as in round 25; observations at the tuple's own arguments |

## AspisV2Witness37.lean (item 3, witness)

`relative_coherent_v2_37` has the hypotheses of `relative_coherent25` with these changes: the legacy loader `loader` and the upgradeable loader `upgradeable` are both arguments; no registry authority; `hslot : activation ≤ slot` added; the stored programdata bumps `rpb`, `epb` and the registry generation are free arguments. `withdraw_v2_witness35` adds the named premise `thenRow` (row E) and applies `withdraw_layer1_25` to the antecedent of `CompletedV2_37`.

| Hypothesis of `withdraw_v2_witness35` | Class |
|---|---|
| `thenRow` (`poolThenSomeUsize24`, row E) | named candidate premise of `Statement25`; used only to apply `withdraw_layer1_25`; not covered by an owner decision |
| `fixed : Fixed10`; `total : PubkeyBytesTotality14` | adopted rows (`total` is the key-totality row) |
| `candidateC : poolOptionU64Eq18` | the Option-U64 equality row (owner decision of 19 November, row C of the group A to D) |
| `different : pool ≠ token`; `verifierPool`, `verifierToken` | deployment facts: the Pool program, the legacy Token program and the verifier program are three different programs, so their keys differ |
| `unique`; `systemKey`; `tokenKey` | tuple construction: the seventeen accounts have distinct keys; account 6 is the System program account and account 15 the Token program account |
| `guards`; `handles` | observation-model parameters: distinct accounts have distinct borrow guards and distinct data handles |
| `hdelay : delay ≠ 0`; `hslot : activation ≤ slot` | domain and deployment conditions of the emitted V2 registry decoder and V2 authentication (nonzero activation delay; entry active at the current slot) |
| the nonzero list in the conclusion (twelve keys and values as in round 25, the registry program and policy binding, and the upgradeable loader id) | domain conditions of the emitted encoders and decoders; the upgradeable loader id is a nonzero 32-byte key |
| `hints.next_page = 0` | the emitted layout for a withdrawal, as in round 22 |
| `PoolBorrowCarried`, `poolAccountInfoClone`, `ObsV2_37` (in the final implication) | S2 trusted SDK rows (as in round 25) and the finite SDK/runtime observations of the V2 execution at the tuple's own arguments; `ObsConsistentV2_37` for the same set is proved before it is assumed |

Key-distinctness hypotheses of the witness: exactly `different`, `verifierPool`, `verifierToken` and `unique`, all as in round 25. No distinctness of the registry program key, the upgradeable loader key, the legacy loader key or the verifier key is assumed anywhere.

Witness-chosen values (not hypotheses): registry programdata address = registry program bytes; entry programdata address = verifier program bytes; both hash fields repeat those bytes; the programdata keys are the registry key and the verifier key. They are placeholder outputs of the observed derivations that satisfy the premises; they are not claims about the real programdata derivation, and the premises remain satisfiable for any other outputs the same table checks accept.
