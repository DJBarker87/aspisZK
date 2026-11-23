# Round 36 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## AspisV2Master36.lean (item 1)

| Theorem | Hypothesis | Class |
|---|---|---|
| `policy_v2_encode36` | `NonzeroBytes18` of registry program and policy binding | domain conditions (the emitted policy validator rejects a zero required binding) |
| `policy_v2_decode36` | the same two; `AspisContracts.CoreArraySliceOps.poolSliceArrayNe` | domain conditions; adopted row |
| `master_v2_valid36`, `master_v2_encode36` | `NonzeroBytes18` of pool, mint, token program, deployment domain, registry program, binding | domain conditions (the emitted master validator) |
| `master_v2_decode36`, `master_codec_v2_36` | the same; `poolSliceArrayNe`; asset id below 2147483647 | domain conditions; adopted row; canonical asset id as in `master_codec3` |

No authority argument: the V2 policy fixes the registry authority to the all-zero key.

## AspisV2Accounts36.lean (item 2)

No hypothesis beyond the builder's parameters; the theorems are equalities and projections of its definition.

## AspisV2Dispatch36.lean (item 3)

| Theorem | Hypothesis | Class |
|---|---|---|
| `obs_registry_auth_v2_36` | `Fixed10` | adopted rows |
| | `ObsRegistryV2_36` (loader id, borrow and deref of accounts 7 and 8, `Option.as_ref` at the two decoded values, four `create_program_address` values) | observations at the tuple's own arguments; `Option.as_ref` has no adopted row (as in round 35) |
| | `to_bytes` of the pool key, registry program key, verifier key, loader key; `new_from_array` of the registry program and the verifier program | observations at the tuple's own arguments (in the witness, from the adopted key-totality row) |
| | nonzero lists, `delay ≠ 0`, `activation ≤ slot`, readonly metadata of accounts 7 and 8 | domain and deployment conditions, as in round 35 |
| `authenticate_v1_v2_36` | nonzero registry program and policy binding | domain conditions |
| `matches_owner_v2_36`, `matches_v2_36` | `to_bytes owner = ok loader` (first only) | observation at the owner key |
| `verifier_program_v2_36` | `Fixed10`; account 9 metadata (owner the upgradeable loader, executable, not signer, not writable); `bpf_loader.id` and `bpf_loader_upgradeable.id` values | adopted rows; tuple construction; observations of two constants |
| `dispatch_v2_36` | `Fixed10`; key injectivity; nonzero registry program and binding; byte observations of the pool, master and verifier keys and of the loader key; accounts 9, 10, 16 and 0 to 2 metadata; the two loader ids; the request encoding; the emitted V2 authentication returning `AuthSelectionV2_35` | adopted rows; deployment conditions; observations at the call's own arguments; local precursors (the authentication is discharged by `obs_registry_auth_v2_36` at the joint application, as `dispatch22` took its authentication) |

No distinctness of the two loader ids is assumed: the emitted `supported_loader` returns true for either id, so the proof does not use it.
