# Round 51 hypotheses, by theorem and class

Classes: ROW-F, ROW-G, ROW-H (adopted SPL Token rows, projection form); ADOPTED (an adopted row or runtime class already carried by the
round 44 to 50 classes); DOMAIN (a condition on an image, a state or a transaction, no trust content); CASE (a case split inside a proof,
not a premise); PER-CALL (a fact about the one call an execution relation of a witness admits, proved in the witness, not assumed).

| Theorem | Hypothesis | Class |
|---|---|---|
| `initial_shape51`, `initial_state_one51`, `initial_nonNative51` | `Initial11 token mint pda initial` | DOMAIN (the named initial domain: the pinned parser accepts the image, owner is the Token program, mint and authority match, `Clean`) |
| `shape_of_custody51` | `initial.owner = token`, `initial` width 165, `initial` is_native tag bytes zero, `custodyConfigurationBytes a = custodyConfigurationBytes initial` | DOMAIN (the first three are the conclusions of `initial_shape51`; the last is the invariant `Inv44` of rounds 44 to 50) |
| `shape_of_inv51` | `Initial11`, the custody equality | DOMAIN |
| `tree51`, `token_step51` | `amountEffect3 exec token` | ADOPTED SPL-LEGACY-EXEC21; applied only after the vault is shown not frozen, as in `tree50` |
| | `frozenRefuses49`, `freezeThawState49`, `frozenOnlyThawClose50` | ROW-F (item 21 restated), ROW-G (item 25), ROW-H (item 27) |
| | `Raw6 writes exec e`, `RawRules16 ...`, `Canonical11`, `Initial11`, `NoPool44`, `AllCallsSucceeded` | ADOPTED, as `tree50` |
| | custody bytes of the vault equal the initial image's, `Live11` at the root's pre-state | DOMAIN (`Inv44`) |
| `class_facts51`, `physical_seq51` | `Initial11`, `Inv44` of the transaction's before state, `TxClass51` | as `class_facts50`, `physical_seq50` |
| `sequence_solvency51` | `Initial11`, `before key = initial`, `Transactions13`, `Forall₂ TxClass51` | as `sequence_solvency50`; REMOVED: `AmountDomain50` in the `token` class, and the premise `initial` width 165 |
| `TxClass51.token` | the fields of `TxClass50.token` without `domain` | ROW-F, ROW-G, ROW-H, ADOPTED |
| `withState_*51`, `decode_freeze51`, `decode_thaw51`, `metaKey_toggle51`, `head_toggle51` | image width 165 where an image is edited | DOMAIN |
| `token_one_class51` | `Canonical11`, `Initial11`, initial width 165 | DOMAIN |
| | `token ≠ pool`, `system ≠ token`, `system_program.id = ok system` | DOMAIN / the adopted System-constant row, as in the round 45 witness |
| | `OrdinaryAuthority16 token pda s` | DOMAIN (the Pool authority address is not a 355-byte Token-owned multisig image) |
| | `hdec`, `heff`, `hno`, `hFt`, `hFb`, `hG`, `hH`, `hcust` | PER-CALL (the instance of the adopted rows at the one admitted call; each is proved in `freeze_class51`, `thaw_class51`, `transfer_in_class51`) |
| `freeze_class51` | `NonNative3 token (s key)` | DOMAIN (the vault is Initialized, not frozen, before the freeze) |
| `thaw_class51` | `FrozenNonNative50 token (s key)` | DOMAIN (the vault is frozen, non-native, before the thaw) |
| `transfer_in_class51` | `NonNative3 token (s key)`, `src ≠ key`, `¬ NonNative3 token (s src)`, `¬ FrozenAccount48 token (s src)`, `x = amount + 1` | DOMAIN (the source's own balance change is not modelled) |
| `refused_while_frozen51` | `frozenRefuses49 exec token`, the vault image before is frozen | ROW-F |
| `failed_class51` | `system_program.id = ok system`, `system ≠ token`, payer System-owned, `bal ≤ payer lamports` | DOMAIN / adopted failed-transaction row |
| `foreign_class51` | `system_program.id = ok system`, `system ≠ token`, `foreign ≠ pool`, `foreign ≠ token` | DOMAIN |
| `history_freeze_thaw51` | `Initial11`, `Canonical11`, `s0 key = initial`, `OrdinaryAuthority16 token pda s0`, `src ≠ key`, `¬ NonNative3 token (s0 src)`, `¬ FrozenAccount48 token (s0 src)`, `x = amount + 1`, payer System-owned with `bal ≤ lamports`, `system ≠ token`, `token ≠ pool` | DOMAIN (no `NonNative3 token initial` premise: derived by `initial_nonNative51`; no width premise: derived by `initial_shape51`) |
| `owned_shape51` | `OwnerRow44` of the two atoms, `pack`, the decoded transfer or burn does not touch a frozen image of `b` | ADOPTED (`OwnerRow44`), PER-CALL (`pack`, `hFt`, `hFb`: proved in `tx_class51_genesisOwned`) |
| `tx_class51_genesisOwned` | the hypotheses of `tx_class46_genesisOwned` (AspisGenesisClass46.lean:24), unchanged | as round 46 (named domain facts, the adopted SDK, std and System-constant rows listed there) |

Removed in this round: `AmountDomain50` (derived), the premise `initial.copied_data.deref.val.length = 165` of `sequence_solvency50`
(derived), `NonNative3 token initial` as a witness premise (derived).
Added: none in the theorem `sequence_solvency51`.
