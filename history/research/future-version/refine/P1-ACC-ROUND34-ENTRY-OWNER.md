# P1-ACC Round 34 — entry owner contract audit

17 November 2026. Status: target not yet established.

Read the round-33 lead review (P1-ACC-20261116.md:7326), then fetched and
fast-forward merged origin/future-version to 37f9352edd9 before this audit.
The ONE deliverable follows the brief's no-covering-row branch: an exact
proposed runtime entry-owner clause. No Lean source or premise is added.
MARKER-SIZE's OWNER part remains open.

## Existing adopted coverage, audited by statement

Historical map references below are at research commit
3dbb6b35d880f5124de55a9e48595aa34515a849, under
`docs/research/100bit-spend-path-20261013/evidence/pin2-replay-20261111/`.
P1-ACC-ROUND34-AUDIT.json records their SHA-256 values and entry-related
matches. The full maps were read, including SDK type and runtime rows;
absence of a keyword alone is not the coverage argument.

- **S2-ENTRY**, ASPIS-TRUST-ROWS-20261112.md:140-143, says exactly:
  "each non-duplicate AccountInfo has its own freshly created Rc<RefCell<..>>
  for lamports and data, with no borrow outstanding"; a duplicate is an Rc
  clone sharing both cells. It concludes absence of entry borrows and cell
  aliasing exactly for the same account. It cites solana-program-entrypoint
  2.3.0 lib.rs:413-426,470-480 and Pool entrypoint!(process_instruction).
  Those citations do not expand the stated contract into an equality between
  serialized field values and the physical root pre-state.
- **S2-ENTRY Lean instance**, contracts/S2TrustedSdkBorrow_entryDomain.lean:15,
  defines S2Entry.domain a as existence of a successful shared data borrow
  guard/release. There is no root or PhysicalAccountState parameter, nor an
  owner equality. This instance is in the AspisX1 namespace; importing it
  cannot create an AspisX2 physical owner observation.
- **S2TrustedSdkBorrow** accessors/read side, trust inventory:103-114 and
  :123-134, concerns borrow behaviour, Rc clones, and CPI read-back values.
  The byte-read instance contracts/S2TrustedSdkBorrow_poolTryBorrowDataBytes.lean
  relates borrowed data to the supplied byte interpretation. The clone
  instance preserves AccountInfo fields. Neither links the original owner
  field to root.pre. Successful copying after a CPI does not establish the
  original input value in the no-creation branch.
- **ASPIS-VERIFIER-TRUST-MAP-d634ff96a62.tsv**: rows 6,22-23,40-41,44 map
  deref/try_lamports/try_borrow_data and RefCell/Ref/Rc to S2TrustedSdkBorrow.
  SDK type operations and runtime log/address/hash/clock/return-data rows
  specify their named items. No row maps input serialization or entrypoint
  deserialization, and no mapped item states physical entry owner agreement.
- **ASPIS-POOL-EXTERNALS-TRUST-MAP-d634ff96a62.tsv**: rows 9,22-26,67-68,72
  map deref/clone/accessors/try_borrow_data and cell types to the same class;
  rows 31-32 and 60-65 cover invoke and the CPI read-back/return-data
  boundaries. The other runtime rows concern sysvars, stack height, logging
  of return data, hashing and address derivation; SDK builders/types concern
  instruction construction and named value operations. No entrypoint or
  input serialization/deserialization row is present. The RuntimeCpi refresh
  clause (trust inventory:103) is about callee post-state, not root entry.
- **RuntimeFaithful31**, contracts/RuntimeFaithful31.lean:52-77, is ADOPTED
  by OWNER-DECISIONS-20261117 item 7, despite stale proposal comments in the
  original Lean file. Endpoint is exactly
  `root.post = fold unsigned signed verifier writePost root.pre log`.
  It quantifies over successful computed combined logs. Its starting state is
  root.pre; it does not reconstruct input AccountInfo values from that state.
  Item 7's wording "over its entry state" does not supply that separate equality.
- **RuntimeFaithfulPool6**, AspisStateRuntime6.lean:18-36, uses FaithfulLogs6
  with the processor's computed successful logs and that same Endpoint.
  Generalizing the source dispatcher does not strengthen the entry relation.
  SourceCall21 (AspisTransactionRealisation21.lean:70-80) identifies the root's
  input slice and source outcome, but also leaves its physical pre-state
  unrelated to the values in that slice. RootSuccess only records success.

Result: none of the specified adopted statements supplies the missing owner
link. No new interpretation of their contract text is adopted in this round.

## Exact proposed clause — OWNER ONLY, not adopted or assumed

For each actual selected Pool root occurrence, let `accounts` be exactly the
AccountInfo slice delivered to that root's `process_instruction` entry, and
let `root.pre` be that same occurrence's physical pre-state, after runtime
preprocessing and immediately before program execution. Runtime input
serialization followed by SDK entrypoint deserialization must satisfy, for
**every input account position**, including duplicate entries:

```lean
∀ (i : Aeneas.Std.Usize) (a : AspisX2.solana_account_info.AccountInfo),
  Aeneas.Std.Slice.index_usize accounts i = .ok a →
    (root.pre a.key).copied_owner = a.owner
```

This is the owner-field projection of "entry AccountInfo fields equal the
root physical pre-state, per account". It is not restricted to the marker,
Pool-owned accounts, or successful source branches. Each owner value is the
physical owner's value at entry; it need not equal the Pool program id.
Duplicates observe the same physical account by key. The clause makes no
post-state or preservation assertion. It does not identify transaction.before
with root.pre. Other entry fields are not proposed by this owner-only round.

The displayed formula is proposed wording for the owner/lead to settle. It is
not a new Prop definition, axiom, theorem hypothesis, hidden structure field,
or an installed trust row. No conditional wrapper is added. Work stops at
this clause as instructed; no request to assume it is made here.

## Existing STATE interface and reused validation

AspisRefine.State.MarkerFold33.root_marker_size,
AspisMarkerFullFold33.lean:153-216, remains the existing refinement. Its full
statement and every retained hypothesis are in P1-ACC-ROUND33-STATEMENTS.md.
It proves length 208 before the final marker WRITE and at root exit,
excluding 209, over the full combined log under adopted RuntimeFaithful31.
Its remaining explicit implication is:

```lean
(root.pre account.key).copied_owner = account.owner →
  (root.post account.key).copied_owner = program ∧
  (root.post account.key).copied_data.deref.val.length = 208
```

The conclusion is the complete MARKER-SIZE form STATE needs. It is **not**
asserted unconditionally in round 34. If the proposed per-account clause is
settled, instantiate it with this theorem's existing marker-index equality
and discharge the implication. Until then the marker's physical exit owner
has not been established for the no-creation branch.

No new theorem, changed hypothesis, compile, or axioms audit is claimed.
P1-ACC-ROUND34-AUDIT.json freshly hash-checks 1,033 unchanged sources and
cites their historical receipts. In particular the four final round-33 X20
receipts are P1-ACC-r33-cpi-3, prepare-4, write-12 and full-3, retained in
P1-ACC-ROUND33-COMPILES.json with exact targets, commands, revisions, hashes,
LEAN_PATH, exit, wall time, peak RSS, swap and axioms output. Their final
external audit is P1-ACC-ROUND33-EXTERNALS.json; no unmapped external or
unaccepted final axiom. These are reused evidence, not a new replay. All Lean
sources, Rust, emitted Lean, model and libraries remain unchanged. No host
compile is launched and no build reservation or wallet operation is needed.

Validation run this round: local statement inspection, source/receipt hash
checks, and review_landing.py (P1-ACC-ROUND34-LANDING.json). The first attempted
`--help` invocation revealed that the script treats its first argument as a
revision; it exited 1 without a valid revision or changes. The actual review
uses HEAD and origin/future-version explicitly.

Explicitly out of scope: **other STATE invariants; vault conservation; the
bound revision**. Next deliverable: settle the precise entry-owner clause,
then prove the unconditional STATE owner/208 conjunction from it and the
existing full-log theorem. Status: target not yet established.
