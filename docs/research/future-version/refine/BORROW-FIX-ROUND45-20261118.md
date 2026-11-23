# Round 45 -- `keep` derived for the six Pool kinds, a transfer into the vault, the not-frozen assumption

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND45-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND45-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND45-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND45-20261118-evidence/AXIOMS.md).

## Result

Deliverables (1), (2) and (4) are done as stated below; (3) is built for the deposit and a failed transaction and is not built
for the withdrawal. Eleven new modules, each compiled once in its final
form (earlier attempts of `AspisKeepKinds45` and `AspisWitness45` that stopped on elaboration errors are not committed
receipts). `origin/future-version` fetched; already contained in the branch. No old file is edited.

## (1) `keep` derived for each of the six Pool kinds

No kind fails to preserve `Inv44`; there is no counterexample. What the round found is that `keep` cannot be derived from the
six Layer 1 conclusions and `PhysicalTransaction` alone, and why (PREMISES.md, "Why a new row"): for the Pool's Token call those
statements give the amount effect and that the decoded operation is a transfer; they say nothing about the delegate, authority,
close authority and state bytes, and the adopted `rawCustody16` gives the packed alternative only when the PDA did not sign (the
withdrawal's call is PDA-signed). So the derivation takes one row about the Token call in the vocabulary of the call node.

* `transferPacks45 exec token` (AspisKeepTree45.lean:39), CANDIDATE: the Raw6/`exec` form of the adopted round 12 row
  `poolAmount12`. A successful Token instruction decoded as a transfer, on a live vault whose custody configuration bytes equal
  an `Initial11` image's, packs only the eight amount bytes (`transferBytes4`, `72 <= length`).
* `PoolRules45 token cur e` (AspisKeepTree45.lean:60): the adopted RuntimeOwnerChange8 projected at each write atom (`OwnerRow44`),
  `cur` the program of the enclosing non-Token call. PROJECTION; the same kind of field as `ForeignRules44` of class (c).
* `tree45` (AspisKeepTree45.lean:65): for a tree whose calls all succeeded, under `Raw6 writes exec`, `Endpoints4`, `Frames4`,
  `Nested4`, `PoolRules45`, `transferPacks45`, with every Token receipt of the tree a decoded transfer, the vault's custody
  configuration bytes and live state byte at the exit equal those at the entry. Pool and foreign calls are traversed; Token calls
  are leaves. It does not exclude a nested Pool call: `Nested4` with `AllCallsSucceeded` does.
* `receipts_transfer45` (AspisKeepKinds45.lean:80): for every `x : Tx41` of the six kinds, every receipt in
  `scopedReceipts16 token [] (kindRoot45 x)` decodes as a transfer. It is read off each kind's Layer 1 conclusion
  (`deposit_layer1_17m`, `_29`, `_34`, `_40_genesis`, `_40_rollover`, `withdraw_layer1_25`); `kindFacts45` returns the transaction
  facts of the kind. This is the formal content of "the Pool never sets a delegate, never changes the authority or close
  authority, never freezes or closes the vault": its only Token instruction is a TransferChecked.
* `keep45` (AspisKeep45.lean:28): for `x : Tx41 pool token t rss`, `x.vault = key`, `Initial11 token mint pda initial`, `trace`,
  `rules`, `spl` as above: `Inv44 initial key t.1.before -> Inv44 initial key t.1.after`. Proof: `inv_entry44` for the entry
  preprocessing, `thread_roots44` for the single root, `tree45` on it, with `layer2_all_kinds41` supplying the physical facts.
* `TxClass45` (AspisTxClass45.lean:33): `TxClass44` without the field `keep`; the kind constructor carries `writes`, `exec`,
  `trace`, `rules`, `spl` instead. `failed`, `foreign`, `token` are unchanged field for field. `class_facts45` (line 77) handles
  those three through `class_facts44`.
* `sequence_solvency45` (AspisSequence45.lean:38): the statement of `sequence_solvency44` over `TxClass45`; premises `init`,
  `width`, `start`, `thread`, `classes`.

The premise `keep` (a conclusion that the honest program preserves an invariant) is replaced by three fields of the same kinds
as classes (c) and (d): an adopted trace instance, an adopted owner row projected at atoms, and one candidate row about the Token
program. The first two are ADOPTED/PROJECTION; the third needs a ruling (adopt `transferPacks45`, or derive it by identifying the
node's `exec` with the handler fold's post-state functions, which needs `RuntimeFaithful31` in the kinds' antecedents). No claim
is made that the real Token program satisfies it beyond the reading in PREMISES.md.

Joint satisfiability of the three new kind fields on a real-shaped root (AspisDepositShape45.lean, AspisDepositPack45.lean,
AspisDepositClass45.lean): `deposit_shape45` shows, for a root of the shape of the ExistingSamePage deposit (a Pool call whose body is
a Token call followed by three write atoms, `Body10`), that `Raw6`, `PoolRules45` and `transferPacks45` hold for a suitable `exec`
once each atom keeps every owner (`splice_owner_row45`: the three atoms are `Splice10` writes) and the Token call is the amount-only
packing `transferBytes4` at every key. `cpi_pack45` proves that last fact for the deposit witness (source image amount 1 and vault
image amount 0 before, 0 and 1 after, `token_image_swap45`, every other key unchanged). `tx_class45_existing` takes the hypotheses of
round 42's `tx_witness42_existing` and concludes `TxClass45.kind` for its deposit transaction, for every `initial`: so the kind class's
three fields are jointly satisfiable on the ExistingSamePage deposit of the round 23 witness. Not done: the same for the other five
kinds, in particular the withdrawal (PDA-signed Token call).

## (2) A transfer into the vault, class (d)

AspisWitnessLemmas45.lean: `withAmount45 img amt` (the image with bytes [64,72) replaced), `replace_amount45`, `replace_packed45`
(a `PackedEffect11`), `replace_config45`, `replace_state45`, `replace_live45`, `le_amount45` (a `U64` with a given value below
2^64 and its eight little-endian bytes). AspisWitness45.lean: `token_in_class45` puts the committed one-root transaction whose
root is `transferOne2 token src imint key auth` (a TransferChecked-shaped transfer of one unit from `src` to the vault, no PDA
signer, no Pool instruction) into class `token` of `TxClass45`, from the vault state `s` to the state with the vault's amount
incremented by one; every premise of the class is proved from named domain facts (PREMISES.md). `history_in_witness45` threads a
fee-paying failed transaction (class `failed`) and then this transfer through `Transactions13` as one tuple and applies
`sequence_solvency45`.

Scope: the source account is another key that is not an Initialized non-native Token image (`not NonNative3 token (s src)`, for
instance a wrapped-SOL account), so the source's own balance change is not modelled. The witness shows that the class (d) premises
are jointly satisfiable when the vault's amount actually changes (amount effect `credit = 1`, packed alternative of `rawCustody16`
with different amounts, zero debit); it is not a model of the Token program.

## (3) Deposit, failed transaction, withdrawal as one tuple

Built: deposit and failed transaction (AspisDepositHistory45.lean). `history_deposit_witness45` takes the hypotheses of
`tx_class45_existing` and, for the vault image `initial` (`Initial11`, width 165, `start`: the vault's image in the deposit
transaction's `before` state) and a fee payer `fp2` that is System-owned in the deposit's post state, threads the deposit
(`TxClass45.kind`, with the fields of `tx_class45_existing`) and a fee-paying failed transaction (`TxClass45.failed`, the corrected
failed-transaction row) through `Transactions13` and applies `sequence_solvency45`: `SolvencyConclusion4` for `[deposit, failed]` between the
deposit's `before` state and the rolled-back state. `Initial11` of the witness's concrete vault image is a hypothesis (the emitted
parser applied to a symbolic head is not evaluated).

Not built: the withdrawal in the tuple. The obstruction is the one recorded in round 44: the conclusion of `tx_witness42_existing`
quantifies the deposit's master, lane, page and root images and `inputs.next_lane_image` existentially, and that of the withdrawal
witnesses quantifies the withdrawal's input images (`m`, `c`, `l`, `inputs`, `nextImage`) and the verifier result existentially.
Checked this round: the vault images agree by design (the deposit leaves the vault holding the image `TokenImage10 base token (Head14
mint authority) 1` and the withdrawal starts from exactly that image, `Antecedent22 vaultImage`), so the obstruction is not at the
vault but at the lane, page, master and checkpoint images and the Merkle and verifier data, which the withdrawal's input images must
equal the deposit's output images in. Parametrising the round 25 witness by those images means rebuilding both constructions over one
shared set of images; that was not attempted and is not shown impossible. A compiled statement of "why" would only restate the two
existential conclusions; none is added.

## (4) The not-frozen assumption

It cannot be dropped with the rows adopted today, and it is not dropped here. Where it is used:

* every kind's antecedent contains `NonNative3 token (root.pre vault)` (state byte 1), e.g. `Antecedent16` (the `nonnative` field),
  `Antecedent26`/`29`/`34`/`40` and `WithdrawAntecedent18`; `TokenEffects4`, hence `PhysicalTransaction`, then states `NonNative3`
  of the vault at every successful Token call;
* class `token` carries `AmountDomain6 token key r.1`, which gives `NonNative3` at each Token call so that `amountEffect3` applies;
  `amountEffect3` (the SPL amount-effect row) has the premise `NonNative3`, so it says nothing for a frozen (state byte 2) vault;
* nowhere else in this round: `keep45`, `tree45` and `Inv44` use only `Live11` (state byte 1 or 2), which they preserve.

Why it matters formally: for a frozen vault the model has no amount row, and `rawCustody16` permits any packed effect, so a Token
call that changes a frozen vault's amount satisfies every class (d) premise except `AmountDomain6`, while `rawAuthority16` (whose
premise is again `NonNative3`) forces no PDA signature. So solvency for a frozen vault needs a new row, not a new proof: the SPL
processor rejects Transfer, TransferChecked, MintTo and Burn on a frozen source or destination (the account-frozen check in
`processor.rs`), i.e. a successful call of those opcodes on a frozen vault cannot occur. Adopting that row ("FROZEN-REJECTS")
would let `NonNative3`'s state-byte clause be derived in classes (a) and (d) from success instead of being assumed. This is a
recommendation to the owner; nothing here depends on it. Under the owner's decision that the freeze authority is availability
trust, a frozen vault stops movement, which is why the inequality is expected to hold there.

## Hypotheses of this round, with classes

PREMISES.md (full table). New: the three kind fields of `TxClass45.kind` (`trace` ADOPTED instance, `rules` PROJECTION,
`spl` CANDIDATE); the witness domain facts of `token_in_class45` (`srcNe`, `srcNotNN`, `hx`); the vault-image facts `Initial11`, width,
`start` and the fee payer's System ownership in `history_deposit_witness45` (DOMAIN, as in round 44). Removed: `keep`.

## Not covered

Multi-instruction Pool transactions and Pool roots other than the six one-instruction kinds; Pool and Token instructions in the
same transaction; the kind-class witness for the five kinds other than the ExistingSamePage deposit; the withdrawal in one tuple; the frozen-input row; rows S and E; the
proof verifier's soundness; release artifacts. The release linkage of `Raw6`, `exec`, `rawCustody16`, `rawAuthority16`,
`transferPacks45` to the validator and the deployed Token program image remains a release obligation.

## Validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). Eleven new Lean modules, each
compiled once in its final form on the build host in a capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0); receipts in
COMPILES.json; largest 2.0 s wall, 4.9 GB peak RSS. No old module was recompiled. `#print axioms`: AXIOMS.md. No raised limits.

## Handoff

Established: `tree45`, `receipts_transfer45`, `keep45`, `class_facts45`, `sequence_solvency45`, `replace_*45`, `le_amount45`,
`token_in_class45`, `history_in_witness45`, `deposit_shape45`, `cpi_pack45`, `tx_class45_existing`, `history_deposit_witness45`.
Assumptions: PREMISES.md. Remaining blockers: a ruling on `transferPacks45`; the kind class on the other five kinds' roots (in
particular the PDA-signed withdrawal); the deposit-failed-withdrawal tuple; a FROZEN-REJECTS ruling.

landing check exits 0.

Status: target not yet established.
