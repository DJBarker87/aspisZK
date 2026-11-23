# Round 35 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit.

## `registry_v2_decode35`, `entry_v2_decode35`

| Hypothesis | Class |
|---|---|
| `AspisContracts.CoreArraySliceOps.poolSliceArrayNe` | adopted row |
| `NonzeroBytes18` of the 32-byte fields (registry: pool, binding, registry program, loader, programdata address, executable hash; entry: pool, verifier, profile, release, loader, programdata address, executable hash, policy binding) | domain conditions (the emitted validators reject a zero required binding) |
| `delay ≠ 0` (registry only) | domain condition (the emitted validator rejects a zero activation delay) |

## `policy_v2_valid35`, `policy_flag2_rejected35`

Nonzero registry program and policy binding (domain conditions). No row.

## `registry_auth_v2_35` (AspisV2Auth35.lean)

| Hypothesis | Class |
|---|---|
| `Fixed10` (used components: `poolPubkeyEq`, `poolAsRef10`, `poolSliceArrayNe`, `poolIsOkAnd`, `poolResultOk`) | adopted rows |
| `ri`, `ei` equal the two images of AspisV2Codec35 / AspisV2EntryDecode35; the nonzero lists and `delay ≠ 0` | construction of the tuple; domain conditions |
| `activation ≤ slot` | deployment condition (the entry is active at the current slot) |
| readonly metadata of accounts 7 and 8 (owner the registry program, not signer, not writable, not executable) | domain condition of the withdrawal antecedent, as in round 25 |
| `to_bytes (a 0).key`, `to_bytes registryKey`, `to_bytes verifierKey`, `to_bytes loaderKey` | observations of the opaque `Pubkey.to_bytes` at this tuple's own arguments |
| `new_from_array` for the registry program and the verifier program; `bpf_loader_upgradeable.id = ok loaderKey` | observations at this tuple's own arguments |
| `try_borrow_data` and `deref` of accounts 7 and 8 | observations at this tuple's own arguments (the ObsRegistry22 form) |
| `Option.as_ref (some v) = ok (some v)` at the decoded registry value and at the decoded entry value | observations at this tuple's own arguments. `Option.as_ref` has no adopted row; a std row for it is a candidate and is not proposed here |
| four `create_program_address` observations: registry address, entry address, registry programdata address, verifier programdata address (each at its own seed list) | observations at this tuple's own arguments (as the round 25 `find_program_address` observations) |

Not taken: any universally quantified statement about an opaque function beyond the adopted rows.
