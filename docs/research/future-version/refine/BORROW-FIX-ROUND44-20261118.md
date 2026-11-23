# Round 44 -- the vault owner derived, third-party Token transactions in the sequence theorem

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND44-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND44-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND44-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND44-20261118-evidence/AXIOMS.md).

## Result

Deliverables (1) and (2) are complete. Deliverable (3) as stated (deposit, failed transaction, withdrawal) is not built; a
joint tuple for a failed transaction followed by a third-party Token transaction is built instead (see below). Six new modules,
each compiled once in its final form (two earlier attempts that stopped on elaboration errors are not committed receipts).
`origin/future-version` fetched; already contained in the branch. No old file is edited.

## (1) The vault stays Token-owned (AspisOwnerDerive44.lean)

RuntimeOwnerChange8 (OWNER-DECISIONS-20261118 item 3.4, corrected form: `program = oldOwner`, writable, data empty or all zero)
is used at each write atom through `OwnerRow44 current b a`, the atom clause of `RawRules16`.

* `owner_kept_foreign44` (line 49): at an atom executed by a program other than the Token program a Token-owned account keeps its
  owner (the first conjunct would force `current = token`).
* `owner_kept_nonzero44` (line 56), `live_nonzero44` (line 65), `owner_kept_live44`: an account whose data has a nonzero byte is
  never reassigned by any atom, whoever executes it; a live vault (state byte 1 or 2) has a nonzero byte. This is the use of the
  vault's nonzero 165-byte data.
* `frames_owner44` (line 86): in a tree with no Pool and no Token call, with `rawForeignWrite16` and `OwnerRow44` at each atom,
  `AllCallsSucceeded` and the wiring `Endpoints4`, the vault's data is unchanged by the whole tree, it stays Token-owned, and
  `Frames4` holds. The owner at every atom is derived from the owner at the tree's entry; class (c) no longer assumes it.
* Transaction boundary. The round 43 premise `vaultOwner` of classes (b) and (c) is replaced by the sequence invariant `Inv44`
  (configuration bytes equal to the initial image's, live state byte), established from `Initial11` and carried by
  `class_facts44` (AspisTxClass44.lean). For (b) it is kept by the failed-transaction row, for (c) and (d) by the tree lemmas.
  For (a) it is the field `keep`, which is a premise, not derived (the six kinds do not state it).
* Classification of the tree-wiring premise of (c): `endpoints_of_raw6` (line 123) proves `Endpoints4` from
  `Raw6 writes exec e`, the adopted RUNTIME-CUSTODY21 complete-trace relation (`Execution21.Valid`: a call body starts at the
  call's before state and ends at its after state, siblings thread). So the wiring is an instance of an adopted row, not a
  free premise; the instance (`Raw6 writes exec r.1` for each root) remains a release linkage obligation. Classes (c) and (d)
  now take `trace : Raw6 ...` instead of `wiring`.

## (2) Class (d) and `sequence_solvency44`

`tree44` (AspisTokenTree44.lean:58): for a call tree with no Pool call that may contain Token calls, under `Raw6`,
`amountEffect3 exec token`, `AllCallsSucceeded`, `AmountDomain6`, `RawRules16`, `Canonical11`, `Initial11`, the facts `Endpoints4`,
`Frames4`, `Nested4`, `TokenEffects4`, `Scope4` hold for the vault, and the configuration bytes and live byte are preserved from
entry to exit. Mechanism: no Pool ancestor, so the PDA never signs (`rawOrigin16`); every Token call on the vault is then the
packed alternative of `rawCustody16` (owner, mint, authority, delegate, delegated amount, close authority unchanged; width 165
kept), with zero debit by `rawAuthority16`; foreign programs are handled by `rawForeignWrite16` and RuntimeOwnerChange8.

Delegates and close authority. The adopted rows give the result without a separate delegate hypothesis: the clean initial
configuration has no delegate and no close authority, `custodyConfigurationBytes` compares delegate, delegated amount and close
authority at every Token call, and an Approve or SetAuthority that would install one is a mutation outside the packed
alternative, which `rawCustody16` allows only with the PDA's signature. That content is inside the projections `rawCustody16` and
`rawAuthority16` (round 16), which are taken as given; it is not re-derived from the SPL source. Not proved: that the vault is
not frozen at a Token call (`AmountDomain6` supplies `NonNative3`, state byte 1, as a DOMAIN premise); the adopted
freeze-authority-None row is not applied.

`TxClass44` (AspisTxClass44.lean:141) has four constructors: `kind`, `failed`, `foreign`, `token`. `class_facts44` (line 225):
each class, from `Inv44` of its `before` state and `initial.copied_owner = token`, gives `PhysicalTransaction` and `Inv44` of its
`after` state.

`sequence_solvency44` (AspisSequence44.lean:42): for `ts` threaded by `Transactions13`, each in `TxClass44`, from `init :
Initial11 token mint pda initial` with 165-byte initial data and `before key = initial`, `SolvencyConclusion4 pool token key
observations before after`. Proof: `class_facts44` along the list (`physical_seq44`) then `layer2_proved7`.
Premise changes against `sequence_solvency43`: new `init`; per-transaction `vaultOwner` removed from (b) and (c); (c)'s wiring
and atom-owner premises replaced by `trace` and `ForeignRules44`; new class (d); new field `keep` of (a). Full table in PREMISES.md.

## (3) Joint witness

Not built for deposit, failed transaction, withdrawal. Reason, from the statements of rounds 42 and 25: the conclusion of
`tx_witness42_existing` existentially quantifies the deposit's images (`masterImage`, `laneImage`, `inputs.next_lane_image`,
`rootBytes`, `pageImage`), and that of `tx_witness42_withdrawalV1` quantifies the withdrawal's input images (`m`, `c`, `l`,
`inputs`, `nextImage`) and its verifier result. `thread_obligation43` shows what threading forces (root1.post and root3.pre agree
except on fee payers and nonce data). A joint tuple needs a version of the withdrawal witness in which the lane, master,
checkpoint, vault and page images, the Merkle membership data and the verifier outcome are inputs equal to the deposit's outputs;
that is a new construction over the deposit's commitment and the verifier statement. It was not attempted and is not shown
impossible.

What is built (AspisWitnessLemmas44.lean, AspisWitness44.lean): `token_class_witness44` puts a committed one-root transaction
whose root is a Token call (tag 21, no amount change) into class `token`; every premise of the class is proved from the named
domain facts (`Initial11`, `Canonical11`, `NonNative3`, width 165, the PDA not a multisig) and the witness `exec`, which succeeds
exactly at this instruction and state. `history_witness44` threads a fee-paying failed transaction (class `failed`) and then this
Token transaction through `Transactions13` as one tuple and applies `sequence_solvency44`. Scope: the Token transaction leaves the
vault unchanged; a third-party transfer into the vault is not witnessed. It shows the class (d) premises are jointly satisfiable;
it is not the requested witness.

## Not covered

Multi-instruction Pool transactions and Pool roots other than the six one-instruction kinds; Pool and Token instructions in the
same transaction; `keep` for the six kinds; the not-frozen fact; the fee amount and nonce advance; the proof verifier's soundness;
rows S and E; release artifacts. The release linkage of `Raw6`, `exec`, `rawCustody16`, `rawAuthority16` to the validator and the
deployed Token program image remains a release obligation.

## Validation

Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (LEAN-PATH.txt). Six new Lean modules, each
compiled once in its final form on the build host in a capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, swap 0); receipts in
COMPILES.json; largest 2.3 s wall, 4.9 GB peak RSS. No old module was recompiled. `#print axioms`: AXIOMS.md. No raised limits.

## Handoff

Established: `owner_kept_foreign44`, `owner_kept_nonzero44`, `frames_owner44`, `endpoints_of_raw6`, `tree44`, `class_facts44`,
`sequence_solvency44`, `token_class_witness44`, `history_witness44`. Assumptions: PREMISES.md. Remaining blockers: the joint
deposit and withdrawal witness; `keep` for the Pool kinds; the not-frozen fact; a transfer-into-vault witness of class (d).

landing check exits 0.

Status: target not yet established.
