# Round 45 premises

No premise carries a conclusion clause. No new axiom, no `sorry`, no `native_decide`, no raised limit. Classes as in rounds
40 to 44: ADOPTED row, PROJECTION of an adopted row, CANDIDATE (not adopted), OCCURRENCE, DOMAIN, STRUCTURE, DERIVED.

## `keep45` (AspisKeep45.lean) and constructor `kind` of `TxClass45` (AspisTxClass45.lean)

Round 44 had the field `keep : Inv44 initial key t.1.before -> Inv44 initial key t.1.after` (a conclusion, not derived). It is
removed. The constructor now carries the following, and `keep45` derives `keep` from them and from `x : Tx41`:

| Hypothesis | Class |
|---|---|
| `x : Tx41 pool token t rss`, `x.vault = key` | STRUCTURE (the six kinds, unchanged from round 41) |
| `trace : Raw6 writes exec (kindRoot45 x)` | ADOPTED RUNTIME-CUSTODY21 complete-trace relation, instance at the kind's root (`writes`, `exec` are data). Same field as in classes `foreign` and `token`. It supplies `exec ix b = some a` at every successful call node, which is how `transferPacks45` is applied |
| `rules : PoolRules45 token pool (kindRoot45 x)` | PROJECTION of the adopted RuntimeOwnerChange8 (owner decisions 18 Nov 2026, item 3.4, corrected form) at every write atom of the root tree, with the program of the enclosing non-Token call as `current` (`OwnerRow44`, the atom clause of `RawRules16`). The Token call's body is not examined. Same kind of field as `ForeignRules44` in class `foreign` |
| `spl : transferPacks45 exec token` | CANDIDATE, not adopted in this form. The physical-tree (Raw6/`exec`) form of the ADOPTED round 12 row `SPL_LEGACY_EXEC21.poolAmount12`: a successful Token instruction that decodes as a transfer (tags 3 and 12), applied to an account that is live (`Live11`) and whose custody configuration bytes equal those of an `Initial11` image, packs only the eight amount bytes (`transferBytes4`, `72 <= length`). See "Why a new row" below |

Inputs that are DERIVED, not assumed: the root's `Endpoints4`, `Frames4`, `Nested4` and `AllCallsSucceeded` (from
`layer2_all_kinds41`, i.e. from each kind's own Layer 1 statement and plug); that the only Token receipt of the root decodes as a
transfer (`receipts_transfer45`, from `TransferChecked10 ... = .ok plan.instruction` and `scopedReceipts16 token [] root =
[(plan.instruction,[pool])]` in the conclusions of `deposit_layer1_17m`, `deposit_layer1_29`, `deposit_layer1_34`,
`deposit_layer1_40_genesis`, `deposit_layer1_40_rollover`, and, for the withdrawal, `instructionOp3 (plan.instruction,[pool]) =
some (.transfer ..)` in `withdraw_layer1_25`); entry preprocessing keeps `Inv44` (`inv_entry44`).

`keep45` (statement): for `x : Tx41 pool token t rss`, `x.vault = key`, `init : Initial11 token mint pda initial`, `trace`, `spl`,
`rules` as above: `Inv44 initial key t.1.before -> Inv44 initial key t.1.after`.

## Why a new row

The six Layer 1 conclusions and `PhysicalTransaction` state, for the Pool's Token call, the amount effect (`RawEffect3`) and that
its decoded operation is a transfer or `unchanged` (`Scope4`). Neither mentions the delegate, authority, close authority or
state bytes. The adopted round 16 projection `rawCustody16` gives the packed alternative only when the Pool PDA did not sign;
the withdrawal's Token call is signed by the PDA, and for the deposits the signer list of the call is an unconstrained
existential in `Body10`. The round 12 row `poolAmount12` states what is needed but over the post-state functions `u`, `s` of the
handler fold; no theorem here identifies the physical call node's `exec` with those functions (`RuntimeFaithfulPool6` is not in
the antecedents of the kinds). `transferPacks45` is therefore the row in the vocabulary of the node, and it is the one new
trust-bearing fact of this round.

Truth of the row for the real Token program (not proved here; reading of the SPL processor): Transfer and TransferChecked change
the amount bytes of source and destination, and `delegated_amount` and delegate only when the authority is a delegate; the
initial configuration has no delegate (`Clean`), is not native, and the state byte is untouched; instructions that fail are not
in the domain (`exec ix b = some a`). A frozen account makes the instruction fail, so `Live11` with state byte 2 is vacuous.

## `sequence_solvency45` (AspisSequence45.lean)

| Hypothesis | Class |
|---|---|
| `init : Initial11 token mint pda initial` | DOMAIN (as round 44) |
| `width : initial.copied_data.deref.val.length = 165` | DOMAIN |
| `start : before key = initial` | DOMAIN |
| `thread : Transactions13 ts before after` | the sequence relation |
| `classes : List.Forall₂ (TxClass45 pool token key initial) ts observations` | the classification: constructors `kind` (above), `failed`, `foreign`, `token` as in `TxClass44` field for field |

## `token_in_class45`, `history_in_witness45` (AspisWitness45.lean): domain facts of the witness

`Initial11`, `Canonical11`, width 165, `s key = initial`, `NonNative3 token initial`, `OrdinaryAuthority16 token pda s` (named
domain facts of the vault image, as in round 44); `src /= key` and `not NonNative3 token (s src)` (the source is another account
and not an Initialized non-native Token image, e.g. a wrapped-SOL account: its own balance change is not modelled); `x.val =
amount + 1` (the new eight amount bytes of the vault). For the history: `payerSystem`, `le` as round 44.

## `tx_class45_existing`, `history_deposit_witness45` (AspisDepositClass45.lean, AspisDepositHistory45.lean)

The hypotheses of `tx_witness42_existing` (round 42), unchanged: adopted rows, stated domain conditions, the accepted depth observation
and the primitive observation boundary. For the history in addition: `init : Initial11 token mint pda initial` (DOMAIN), `width`
(DOMAIN), `start : Preimage42 root.pre fp prior nonce (a 6).key = initial` (DOMAIN), `payerSystem` and `le` for the failed transaction
(DOMAIN, as in round 44). `deposit_shape45` and `cpi_pack45` have no hypothesis beyond the structural ones named in their statements
(program ids, distinct keys, the two entry images of the vault and the source).
