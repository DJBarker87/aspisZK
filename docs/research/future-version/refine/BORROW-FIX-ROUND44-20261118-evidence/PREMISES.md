# Round 44 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit. Classes as in rounds
40 to 43: ADOPTED row, PROJECTION of an adopted row, CANDIDATE (not adopted), OCCURRENCE, DOMAIN, STRUCTURE, DERIVED.

## `sequence_solvency44` (AspisSequence44.lean)

| Hypothesis | Class |
|---|---|
| `init : Initial11 token mint pda initial` | DOMAIN (named initial domain of the vault image; supplies the Token owner, the clean configuration and, through `initial_live13`, the live state byte). NEW in this round; it replaces the per-transaction `vaultOwner` premises of round 43 |
| `width : initial.copied_data.deref.val.length = 165` | DOMAIN (as in `Layer2Statement`) |
| `start : before key = initial` | DOMAIN |
| `thread : Transactions13 ts before after` | the sequence relation |
| `classes : List.Forall₂ (TxClass44 pool token key initial) ts observations` | the classification below |

## `TxClass44`, constructor `kind` (a)

`x : Tx41 pool token t rss`, `x.vault = key`: as round 43. NEW field `keep : Inv44 initial key t.1.before → Inv44 initial key t.1.after`:
NOT DERIVED. The six kinds' antecedents state data frames and amounts for the vault, not that its custody configuration bytes and
live byte survive the transaction. This is the remaining owner/configuration obligation for Pool kinds.

## constructor `failed` (b)

`committed`, `receipts`, `row` (ADOPTED owner item 10), `preprocess` (ADOPTED contract hypothesis `preprocess13`),
`systemDifferent` (DOMAIN). The round 43 premise `vaultOwner` is REMOVED: the vault's owner is `token` by `Inv44` and
`initialOwner` (DERIVED along the sequence by `class_facts44`).

## constructor `foreign` (c)

| Hypothesis | Class |
|---|---|
| `committed`, `rootEnumeration`, `threading`, `receiptAssembly`, `preprocess`, `systemDifferent`, `roots` | as round 43 |
| `aborts` | ADOPTED (owner item 9) |
| `foreignOnly` | the class (no Pool call, no Token call) |
| `trace : ∀ r ∈ t.2, Raw6 writes exec r.1` | ADOPTED RUNTIME-CUSTODY21 complete-trace relation (instance, with `writes` and `exec` as data). Replaces the round 43 premise `wiring : Endpoints4`, which is DERIVED from it (`endpoints_of_raw6`) |
| `rules : ForeignRules44 token ix.program_id body` | PROJECTION of two adopted rows at each atom: the owner-only data frame `rawForeignWrite16` and RuntimeOwnerChange8 (OWNER-DECISIONS-20261118 item 3.4, corrected form). The round 43 conjunct "the vault is Token-owned at every atom's before state" is REMOVED (DERIVED in `frames_owner44`) |

## constructor `token` (d), NEW

| Hypothesis | Class |
|---|---|
| `canonical : Canonical11 pool pda`, `initialization : ∃ mint, Initial11 token mint pda initial` | DOMAIN (named canonical-address and initial image preconditions of the rows below) |
| `committed`, `rootEnumeration`, `threading`, `receiptAssembly`, `preprocess`, `systemDifferent`, `roots`, `aborts` | as `foreign` |
| `noPool : NoPool44 pool r.1` | the class (no call addressed to the Pool; Token calls allowed) |
| `trace : Raw6 writes exec r.1` | ADOPTED complete-trace relation; gives the wiring and, for a successful Token call, `exec ix before = some after` |
| `spl : amountEffect3 exec token` | ADOPTED SPL-LEGACY-EXEC21 successful-instruction amount row (contract hypothesis of round 3) |
| `domain : AmountDomain6 token key r.1` | DOMAIN: every committed Token call on the vault is made on an Initialized non-native image. Not derived; the adopted freeze-authority-None row would give "not frozen" but is not applied here |
| `rules : RawRules16 pool token pda initial ix.program_id [] r.1` | PROJECTION of the adopted rows at every node: `rawForeignWrite16`, RuntimeOwnerChange8, `rawCustody16`, `rawAuthority16`, `rawOrigin16`, OrdinaryAuthority16 (the PDA is not a Token multisig). The Pool-nested clause is vacuous because no call is addressed to the Pool |

What `tree44` derives from these: the PDA never signs (`rawOrigin16` with no Pool ancestor), so each Token call is the packed
alternative of `rawCustody16` (amount and state byte only; owner, mint, authority, delegate, delegated amount and close authority
unchanged, 165 bytes kept) and has zero debit by `rawAuthority16`. Delegates and close authority are covered by the clean initial
configuration (`Clean`: no delegate, delegated amount 0, no close authority, not native) being compared byte for byte at every
call (`custodyConfigurationBytes`); a delegate or close authority can only be installed by a call whose authority is the PDA.
That content sits inside the two projections `rawCustody16` and `rawAuthority16`; it is not re-derived from SPL source here.
