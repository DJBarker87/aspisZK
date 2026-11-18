# Round 9 — compiled full-tree counterexample; deposit work stopped

18 November 2026. Status: target not yet established.

**The requested deliverable is not established. Part (a), read literally as
every Pool scope in the complete call tree, is false of the specified
PhysicalTransaction premises.** The counterexample and its nonvacuity check
compile. This invokes the brief's rule to stop on a false obligation and
report its counterexample. No old physical definition is changed, and the
weaker valid traversal result below is not substituted silently.

This is the **Round 9 new-file addendum to BORROW-FIX-20261118.md**. The
instruction “New files only; no old file is edited” is followed: the old
record is unchanged, including its lead reviews. Parts (b) and (c) are not
delivered. No Layer 1 theorem is proved, and no suspension is lifted.

## Exact finding

Source: [AspisVaultPoolScope9.lean](../lean/refine/AspisVaultPoolScope9.lean).
All six exact theorem declarations are retained in
[STATEMENTS.md](BORROW-FIX-ROUND9-20261118-evidence/STATEMENTS.md).
The two predicates at lines 17 and 27 distinguish the quantifiers:

```lean
AllPoolScopesTop9 pool anc (.call ix infos signers b a success body) :=
  (ix.program_id = pool → anc = []) ∧
  AllPoolScopesTop9 pool (anc ++ [ix.program_id]) body

GuardedPoolScopesTop9 pool token anc (.call ix infos signers b a success body) :=
  (ix.program_id = pool → anc = []) ∧
  (ix.program_id ≠ token →
    GuardedPoolScopesTop9 pool token (anc ++ [ix.program_id]) body)
```

Both predicates use True for atoms and conjunction for sequences. The first
visits the complete Execution21 tree. The second treats Token calls as leaves,
matching the traversal of Endpoints4, Frames4, TokenEffects4 and Scope4 after
item 9 makes every success guard true. Those existing definitions and Nested4
do not inspect a Token body's descendants. AllCallsSucceeded does inspect them.

`token_body_counterexample9`, line 70, constructs this exact tree:

```text
committed Pool root, ancestors []
  successful Token TransferChecked source -> selected key, amount 1
    successful Pool child, ancestors [Pool, Token]
      atom
```

The selected initialized non-native 165-byte image changes from amount 1 to
amount 2. The RawEffect3 transfer, decoder, widths, root threading, effective
receipt list, direct-write frame, Nested4, endpoint clauses, Token effects,
scope classification, failed-data implication and recursive all-success
clause are all PROVED together. The Pool child is inside the Token body, so
the five summarized-tree predicates do not constrain it. The all-success
clause holds even there. Its ancestor list has length 2 and cannot equal [].
The three AccountInfo slices are universally supplied and unconstrained, as
permitted by PhysicalTransaction; their widths are irrelevant to this
mathematical counterexample.

`full_tree_claim_fails9`, line 135, proves the literal negation:

```lean
AspisContracts.SdkTypeModels.poolPubkeyBytes →
¬ (∀ pool token key t rss,
    PhysicalTransaction pool token key t rss → t.1.committed = true →
    ∀ e ∈ t.1.instructions, AllPoolScopesTop9 pool [] e)
```

The adopted argument-determined byte contract supplies distinct keys via the
existing key-array bridge. Thus the domain distinctions of the parametric
counterexample are not a hidden inhabitation assumption. This is a
counterexample to an implication between mathematical predicates. It does
not assert that the deployed legacy Token program invokes Pool, that the
displayed tree is a real deposit execution, or that a solvency theorem is
false. The round-7 arithmetic proof intentionally summarizes each Token call
once and is not refuted by this tree.

## Valid narrower result, and both premise-removal trees

`guarded_top9`, line 36, proves exactly:

```lean
∀ pool token e anc,
  AllCallsSucceeded e → Nested4 pool token anc e →
  GuardedPoolScopesTop9 pool token anc e
```

It uses precisely the requested two local premises. AllCallsSucceeded gives
success=true. Nested4's first clause would give success=false if a visited
Pool scope had nonempty ancestors. Its second clause permits descent through
a successful non-Token scope. No other physical clause or emitted rejection
fact is used. `committed_guarded_top9`, line 52, projects those two premises
from corrected PhysicalTransaction for each instruction in a committed
transaction; root-list identity locates the corresponding Nested4 fact.

`without_nested9`, line 158, is a successful foreign root with a successful
Pool child, both physically unchanged. It proves transactionExcept7 .nested
and failure of GuardedPoolScopesTop9, retaining every other transaction
clause, including AllCallsSucceeded. `without_all_success9`, line 186, is a
successful foreign root with a FAILED Pool child, also unchanged. It proves
transactionExcept7 .allSuccess and failure of GuardedPoolScopesTop9, retaining
Nested4 and every other transaction clause. Both quantify over supplied
outer/inner slices. These are premise-removal model trees, not real committed
executions; the latter would violate item 9. The old tooth_nested7 and all
other old Lean sources are reused unchanged.

## Every hypothesis, its class and authority

| Binders or hypothesis | Class, exact content and justification |
|---|---|
| pool, token, foreign, key, src, mint, authority; anc, e, t, rss; supplied slices | P mathematical parameters, with no source-success, runtime-validity, key-distinctness or account-width assertion from their types |
| succeeded in guarded_top9 | P physical premise AllCallsSucceeded e. Adopted runtime class, OWNER-DECISIONS-20261118 item 9: “if an invoked program ends in an error, the transaction fails; control does not return to the calling program.” No second emitted execution is interpreted |
| nested in guarded_top9 | P physical premise Nested4 pool token anc e, already in corrected PhysicalTransaction. Its exact Pool clause is `(ix.program_id = pool → anc ≠ [] → success = false)`; descent is `(success = true → ix.program_id ≠ token → Nested4 pool token (anc ++ [ix.program_id]) body)`. This is a supplied physical clause, not an additional adopted external row or an emission rejection theorem |
| physical, committed in committed_guarded_top9 | P physical transaction and committed=true, precisely the brief's antecedents. Root-list identity and the Nested4 clause are projected from physical. Item 9 is projected from physical. No source conclusion is hidden in a new carrier |
| pt, sk in token_body_counterexample9 | P routing/domain distinctions pool≠token and src≠key. Every physical/effect conclusion is constructed, not hypothesized |
| pt, fp, ft in both removal tests | P routing distinctions pool≠token, foreign≠pool, foreign≠token. The retained transaction clauses are proved from the displayed tree |
| sdk in full_tree_claim_fails9 | L adopted argument-determined SdkTypeModels.poolPubkeyBytes, absent from the narrower lemma. The contract source quotes “Pubkey is a 32-byte value; new_from_array constructs that value and to_bytes returns it”. Its full clauses are `(∀ key bytes, to_bytes key = .ok bytes → new_from_array bytes = .ok key) ∧ (∀ bytes, ∃ key, new_from_array bytes = .ok key ∧ to_bytes key = .ok bytes)`. Only the existing keys_of_arrays6 bridge is applied |
| proof-local membership/equality/reductio assumptions | Derived logical facts or negation-introduction binders, not operational premises or further SDK successes |

No PoolBorrowCarried, EntryData, EntryLamports, copy, write, amountEffectAt,
stack observation, handler success, RuntimeAtomic6, poolArithmetic16 or
superseded all-state contract is an operational hypothesis of these results.
There is no conclusion-bearing structure or new axiom.

Final executed axiom outputs are in
[COMPILES.json](BORROW-FIX-ROUND9-20261118-evidence/COMPILES.json).
All six final results use only propext/Classical.choice/Quot.sound and pinned
emission types solana_pubkey.Pubkey (SdkTypeModels), alloc.rc.Rc and
core.cell.RefCell (S2TrustedSdkBorrow). The nonvacuity theorem additionally uses
Pubkey.new_from_array and Pubkey.to_bytes, both the quoted SdkTypeModels row.
No opaque environment-dependent FUNCTION appears in the final axiom outputs.

## Deposit statement and satisfier status

Part (b): no compiled deposit Layer 1 proposition is supplied. Part (c): no
joint satisfier is supplied, either complete or with only handler success
remaining. No contradiction between adopted deposit hypotheses has been
found. The stopping condition is the false full-tree obligation in part (a),
not a missing row, an unproved computation or a counterexample on a real
deposit execution. No PhysicalTransaction clause is newly discharged for an
emitted execution. The narrower lemma only projects existing physical facts.

The next deliverable requires resolving the full-tree versus Token-summary
scope of (a), then the original ExistingSamePage proposition and its supplied
eight-account/five-info joint satisfier. If the full-tree claim is retained,
the present premises need additional full-tree coverage: neither item 9 nor
Nested4 currently constrains Pool nodes below a Token boundary. No such
premise is silently added, and no model definition is revised to fit the lemma.

Read the repository AGENTS.md, the round-7 record and lead review, the round-8
record and lead note, the complete join statement and round-7 LAYER1.md,
round-1 and round-3 contracts and the round-2 EMITTED-SITES.md. Round-8 deposit
readings are reused, not repeated or upgraded to proofs. The join's sections
3–7 remain binding; no two Emitted...At occurrences are linked here.

## Validation and resources

Merged origin/future-version first: merge bcb9ae613e02670c6991b7d2dead4a43a458415f.
Only the new round-9 Lean module was compiled, using the unchanged lane runner
and reference links, overlay first and the same read-only X21 roots. Every
launch checked HOLD absent and ran in its own 8 GiB/no-swap capped slot, one
lane scope at a time. No package replay, rebuild, Rust gate or unchanged
compile ran. The installed pin-25693841f3e Pool sources were rechecked:
Funs SHA256 610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc;
Types SHA256 1733ebb3014bf2fbf883548db78903fb600d62d829e7c59c1db1a884475868e8.

Final attempt BFIX9-scope-03: exit 0, wall 0:08.49, peak RSS 4,682,172 KiB,
swap 0, MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0. Source revision
eca3782f69764513b19f636fb166afd4e924ce58; source SHA256
34c8ea5d7037ae83e12341833f8950a735bf68409d7c7adf1bc344f0477efffa.
The ordered relative search path is committed as
[LEAN-PATH.txt](BORROW-FIX-ROUND9-20261118-evidence/LEAN-PATH.txt), SHA256
26f0d6f2022baef1619f0c09da222aacf8c1e73b2b7d0fa125a113e07b22dd1b.
The short receipt entries keep `exit`, `source_sha256`, exact revision and
ordered `LEAN_PATH`. Raw logs remain on the build host at
`receipts/BFIX9-scope-01`, `receipts/BFIX9-scope-02` and
`receipts/BFIX9-scope-03`, relative to the lane directory.

Attempt 01 failed at the explicit plainIx6 program-id simplification. Attempt
02 fixed that and added the two removal trees but missed the import exporting
single_premises7. Attempt 03 added that import and the nonvacuity theorem and
passed. Failed axiom outputs are historical failed evidence, not accepted
proofs. The final raw runner revision label was mistyped; the receipt's actual
git_revision above is verified by equality of the compiled source hash with
the committed source at that revision. Metrics and raw logs are unchanged;
no compile is repeated to fix a metadata label. One unused-simp warning remains.

Mac free space was checked before the merge and every commit, over 162 GiB;
lane host footprint was 7.6 MiB before the small receipt copies. No key,
wallet, transaction, deployment, index.lock, external source or other-lane
process was changed. Landing evidence follows in a new file after this record
commit. No old file is edited.

Out of scope: proving the Layer 1 statement later clause by clause; other
execution kinds and deposit branches; the verifier's Layer 1 theorem;
STATE-RAW, VAULT-CONFIG and P1-ACC consumers; installing the corrected
failed-transaction relation; deployment observations. This round lifts no
suspension. Status: target not yet established.
