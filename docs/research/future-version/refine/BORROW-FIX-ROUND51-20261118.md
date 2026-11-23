# Round 51 -- AmountDomain50 derived; witnesses for the four classes of TxClass51; a threaded freeze, refused deposit, thaw and transfer-in history

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND51-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND51-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND51-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND51-20261118-evidence/AXIOMS.md).

## Result

(1) Done. `AmountDomain50` is derived, not assumed. `sequence_solvency51` (AspisTxClass51.lean:270) has no amount-domain premise and no
premise on the initial image's width. Nothing is added.
(2) Done for the classes `token`, `failed`, `foreign` and for one Pool kind (FreshGenesis with a program-owned page); the other five
Pool kinds are not witnessed at `TxClass51`. A threaded history in which a third party freezes the vault, a Pool-program transaction
whose Token transfer into the frozen vault is refused (failed transaction), a thaw, and a transfer into the vault that succeeds, is
threaded by `Transactions13` and put through `sequence_solvency51`, with the vault amounts evaluated.
(3) Not reached: the parametrised lane tower (round 47 item 2) and the deposit, failed transaction, withdrawal tuple.

Nine modules, each compiled once in its final form (earlier attempts that stopped on elaboration errors, and two probes whose content
is in the final modules, are not receipts). No old file is edited. `origin/future-version` merged first.

## (1) AmountDomain50 derived

Before (round 50): the `token` constructor of `TxClass50` took `domain : ∀ r ∈ t.2, AmountDomain50 token key r.1`, i.e.
`NonNativeShape48 token (b key)` (owner, width 165, `is_native` tag bytes zero) at the pre-state of every successful Token call node
of every root, and `sequence_solvency50` took in addition `initial.copied_data.deref.val.length = 165`.
After: `TxClass51.token` has neither (AspisTxClass51.lean:166); `sequence_solvency51` has the premises `Initial11`, `before key = initial`,
`Transactions13`, `Forall₂ (TxClass51 ..)`. The conclusion `SolvencyConclusion4`, the carriers and the quantifiers are those of
`sequence_solvency50`.

How. `initial_shape51` (AspisInitialShape51.lean:123) reads two facts off the pinned parser `vault.parse_legacy_token_account_v1` in
its accepted case (`Initial11`): the width is `LEGACY_SPL_TOKEN_ACCOUNT_BYTES = 165`, and the `is_native` tag bytes (offsets 109 to
112) are zero. The second needs `coption_u64_none_tag51` (line 64): `parse_coption_u64` returns `none` only through the `0` branch of
`u32::from_le_bytes` of the first four bytes, and `fromLEBytes_zero51` (line 18) shows that the little-endian decoding of four bytes
is zero only if each is zero (induction on the byte list through `BitVec.fromLEBytes`; no `bv_decide`). `Clean` supplies
`is_native = false`. `shape_of_custody51` (line 168): `custodyConfigurationBytes` contains the owner, bytes [0,64), [72,108) and
[109,165); equality with the initial image's therefore gives owner, width 165 (length count of the three segments) and the tag bytes
(`List.append_inj`). `tree51` (AspisTxClass51.lean:33) is `tree50` with the premise `dom` deleted and, at a successful Token call node,
`NonNativeShape48 token (b key)` obtained from the invariant the induction already carries
(`custodyConfigurationBytes (b key) = custodyConfigurationBytes initial`) by `shape_of_inv51`. Nothing else in `tree50` changes.
`token_step51`, `class_facts51`, `physical_seq51`, `sequence_solvency51` are the corresponding assemblies; `committed_assembly50`
and `RootFacts50` are used unchanged. Bonus: `initial_state_one51` and `initial_nonNative51` (AspisInitialState51.lean) give
`NonNative3 token initial` from `Initial11` (state byte 1), so the witnesses no longer take it as a premise.

Not derived by this: the rows themselves. `NonNative3` still appears as the antecedent of the adopted `amountEffect3` and
`rawAuthority16`; as in round 50 it is supplied after the vault is shown not frozen.

## (2) Witnesses

A witness in this record proves joint satisfiability of the premises of one class on a constructed transaction: the execution
relation `exec` admits exactly the transaction's own call(s), and the adopted rows (`amountEffect3`, `frozenRefuses49`,
`freezeThawState49`, `frozenOnlyThawClose50`, `RawRules16`, `tag12Packs47`) are proved for the calls it admits. They are not claims
about the deployed Token program.

* `token`: `token_one_class51` (AspisTokenWitness51.lean:48), generic in a one-root Token call, from per-call facts; instances
  `freeze_class51` (AspisTokenKinds51.lean:61: FreezeAccount on a vault that is non-native Initialized; state byte 1 to 2, amount
  unchanged), `thaw_class51` (:109: ThawAccount on a frozen non-native vault; state byte 2 to 1; the instance of row H is its
  alternative (i)), `transfer_in_class51` (:156: TransferChecked-shaped transfer of 1 into the vault from another account that is not a
  non-native Initialized image and not frozen; the source's own balance is not modelled). The image edit is `withState51`
  (AspisToggleImage51.lean), with `withState_packed51`, `withState_config51`, `withState_amount51`, `withState_frozen51`.
* `failed`: `failed_class51` (AspisClassWitnesses51.lean:25), a fee-paying failed transaction; also used in the history.
* `foreign`: `foreign_class51` (:37), a one-root call to a program that is neither the Pool nor the Token program.
* `kind`: `tx_class51_genesisOwned` (AspisKindWitness51.lean:111) with `owned_shape51` (:56): the round 42 FreshGenesis transaction
  (program-owned page) in `TxClass51.kind`, with the weak antecedent (`weak_of_full26`), row F for its constructed `exec` (the
  Token call is the `Plan14` transfer between the entry images of source and vault, both with state byte 1, hence not frozen:
  `entry_notFrozen51`), `Raw6`, `PoolRules45` and `tag12Packs47`. The hypotheses are those of `tx_class46_genesisOwned`, unchanged. NOT
  witnessed at `TxClass51.kind`: the other five Pool kinds (ExistingSamePage deposit, FreshRollover with a program-owned page, the two
  System-created kinds, the withdrawal). The same recipe applies (`Tx49` with the weak antecedent and one `owned_shape`-style lemma per
  kind); it was not done.

### The history

`history_freeze_thaw51` (AspisHistory51.lean:137), for a before-state `s0` with `s0 key = initial`:

1. `freeze_class51`: a third party freezes the vault (`hist1_51`: the vault image becomes `withState51 (s0 key) 2`);
2. `failed_class51`-shaped transaction `failedDeposit51`: a Pool-program root whose Token transfer into the vault is refused, fee paid,
   nothing else changed (`hist2_51`);
3. `thaw_class51`: the third party thaws it (`hist3_51`, state byte 1);
4. `transfer_in_class51`: a transfer of 1 into the vault succeeds (`hist4_51`).

They are threaded by `Transactions13 (histTxs51 ..) s0 (hist4_51 ..)` and put through `sequence_solvency51`. The theorem's
conclusion also states, with `A = littleEndian1 ((initial data drop 64) take 8)` and `initial` the vault image of `s0`:

* vault amounts at `s0, h1, h2, h3, h4`: `A, A, A, A, A + 1` (`vaultAmount1`);
* vault state bytes at the same five states: `1, 2, 2, 1, 1`;
* `sequenceSum17 deposits16 = 0` and `sequenceSum17 debits16 = 0` over the history (the freeze and thaw decode as `unchanged`; the
  transfer into the vault has no Pool ancestor, so it is a credit that no Pool deposit matches);
* `SolvencyConclusion4`: `A + 0 ≤ (A + 1) + 0` with `aBase = A`, `aEnd = A + 1`.

"Evaluated" means evaluated as expressions in the initial image's amount `A`; no numeral instance of `Initial11` was built (a concrete
image would need the pinned token constant and a parse of a concrete image; not done).

`refused_while_frozen51` (:90): for ANY execution relation satisfying row F, the Token transfer into the vault of transaction 2
cannot succeed from a state where the vault image is frozen; so the failure of that transaction is forced by row F, not decorative.
The failed class itself does not look inside the instruction tree, and the Pool instruction of transaction 2 is a plain Pool-program call, not the
emitted deposit handler.

## What is not claimed

* Only one of the six Pool kinds is witnessed at `TxClass51.kind`.
* The history is not the deposit, failed transaction, withdrawal tuple. The deposit-and-withdrawal tuple needs the parametrised lane
  tower (the witnesses of rounds 19 to 25 are fixed at next_leaf_index 1; the withdrawal witness must be re-proved over a given two-leaf
  tree): not started this round.
* The rows F, G, H, `amountEffect3`, `RawRules16` hold in the witnesses only for the calls the constructed `exec` admits; refinement
  of the deployed Token program to the rows, and the identification `execLink46`, are as in earlier rounds.
* The transfer-in source is an account whose own balance change is not modelled.

## Hypotheses

See [premises](BORROW-FIX-ROUND51-20261118-evidence/PREMISES.md). Removed: `AmountDomain50` (derived), the initial-width premise of
`sequence_solvency` (derived), `NonNative3 token initial` as a witness premise (derived). Added to `sequence_solvency51`: none.
New DOMAIN premises appear only in witnesses (freeze: vault non-native Initialized; thaw: vault frozen non-native; transfer-in:
the source's status; `OrdinaryAuthority16` at the before-state).

## Validation

Nine modules compiled once each in their final form on the build host (X21, pin 25693841f3e; eight GiB cgroup, no swap, peak RSS
about 4.9 GB per module, at most seven seconds). The unchanged round 10 to 50 objects were reused as imports. No raised limits, no
`sorry`, no `native_decide`, no `bv_decide`.

Status: target not yet established.
