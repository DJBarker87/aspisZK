# Round 50 hypotheses, by theorem and class

Classes: ROW-F, ROW-G, ROW-H (adopted SPL Token rows, projection form); ADOPTED (an adopted row or runtime class already carried by the
round 44 to 49 classes); DOMAIN (a condition on the vault image or the transaction, no trust content); CASE (a case split inside a
proof, not a premise).

| Theorem | Hypothesis | Class |
|---|---|---|
| `frozenOnlyThawClose50` (definition) | none (it is the contract) | ROW-H (item 27), stated for a frozen, non-native image |
| `frozen_amount50` | `freezeThawState49 exec token` | ROW-G (item 25) |
| | `frozenOnlyThawClose50 exec token` | ROW-H (item 27) |
| | the call is a successful Token instruction (`exec r.1 b = some a`, `r.1.program_id = token`) | the claim's own case |
| | vault image before: `FrozenNonNative50` (owner, width 165, state byte 2, `is_native` tag zero) | DOMAIN |
| | vault image after has width 165 | DOMAIN; supplied in `tree50` by the packed alternative of `rawCustody16` |
| `frozenNonNative_of_shape50` | `NonNativeShape48`, `FrozenAccount48` | DOMAIN |
| `tokenEffects50_of4`, `physical50_of` | `TokenEffects4` / `PhysicalTransaction` | none new (monotone map) |
| `contrib_nopool50` | `pool ∉ r.2` | DOMAIN |
| `tree_accounting50` ... `layer2_sequence50` | `Endpoints4`, `Frames4`, `Nested4`, `TokenEffects50`, `Scope4`, vault width 165, initial width 165 | as `layer2_proved7`, with `TokenEffects50` for `TokenEffects4` |
| `tree50`, `token_step50` | `amountEffect3 exec token` | ADOPTED SPL-LEGACY-EXEC21; applied only after the vault is shown not frozen, so its `NonNative3` domain is a case, not a premise |
| | `frozenRefuses49 exec token` | ROW-F (item 21 restated) |
| | `freezeThawState49 exec token` | ROW-G (item 25) |
| | `frozenOnlyThawClose50 exec token` | ROW-H (item 27) |
| | `Raw6 writes exec e` | ADOPTED RUNTIME-CUSTODY21 trace relation, as `tree44` |
| | `RawRules16 pool token pda initial cur anc e` (contains `rawCustody16`, `rawAuthority16`, `rawForeignWrite16`, owner change, origin, nested outcome) | ADOPTED rows, as `tree44`; `rawAuthority16`'s `NonNative3` antecedent is supplied in the not-frozen case only |
| | `AmountDomain50 token key e` (`NonNativeShape48 token (b key)` at every successful Token call node) | DOMAIN; replaces `AmountDomain6` (`NonNative3`) |
| | `Canonical11`, `Initial11`, `NoPool44`, `AllCallsSucceeded` | named initial domain, tree shape, adopted error-abort row, as `tree44` |
| | custody bytes of the vault equal the initial image's and `Live11` (state byte 1 or 2) at the root's pre-state | DOMAIN (the invariant `Inv44`) |
| `TxClass50.kind` | `Tx49` (weak antecedents), `frozenRefuses49`, `Raw6`, `PoolRules45`, `tag12Packs47` | as `TxClass49.kind` |
| `TxClass50.failed`, `.foreign` | the fields of `TxClass49.failed`, `.foreign` | unchanged |
| `TxClass50.token` | the fields of `TxClass49.token` with `AmountDomain6` replaced by `AmountDomain50`, plus `frozenRefuses49`, `freezeThawState49`, `frozenOnlyThawClose50` | ROW-F, ROW-G, ROW-H, DOMAIN |
| `sequence_solvency50` | `Initial11`, initial width 165, `before key = initial`, `Transactions13`, `Forall₂ TxClass50` | as `sequence_solvency49` |

Removed: the premise that the vault's state byte is 1 before every third-party Token call (`AmountDomain6`).
Added: ROW-H in the token class; ROW-F and ROW-G in the token class (they were already in the kind class, row F only).
No premise of `sequence_solvency50`, in any class, mentions the vault's state byte except `Live11`, which admits 1 and 2.
