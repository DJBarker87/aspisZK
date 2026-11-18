# Round 94 — client instance-assignment attachment STOP

Status: target not yet established.

The requested unmatched-root theorem is **not established**. Source reading
supports a fresh-generation policy under a shared durable wallet ledger. It
does **not** supply an assignment to the existing model's `instanceId`. Neither
requested clause has been established as a property of those model ids from
the pinned client. This is the source-assignment STOP, not a counterexample to
the conditional unmatched-root theorem or to a wallet satisfying
W-INSTANCE-OWNERSHIP. No new honest-code premise is installed and no
satisfiability or partition credit is claimed.

First merged origin/future-version, fast-forward exit 0, from 0e20c8768c7 to
8d332da5e7ac5539d6061a80f6d04e614da295c0. Client pin:
aee17fea8c4c1a015fe04de70cef1a283be2519e. Read the complete parent and worktree
AGENTS.md, round55's thirteen obligations, the full round93 lead ruling at
RR-LEAN-ROUND21.md:7351-7365, and the joint satisfiability standard added by
fec78811891766dad0ecc84fcce758f148b656b0. Exact source hashes, numbered source
excerpts, the identifier census, and reused evidence hashes are in
**RR-LEAN-ROUND94-SOURCE-AUDIT.json**. All Rust line citations below are at the
client pin, not the working checkout.

## What the source actually identifies

1. **Deployment attempt identity is a public proof-account address.**
   `crates/aspis-pool-wallet-v1/src/tx_v1_ciphertext_carrier_v2.rs:143-147`
   explicitly sets `attempt_id: proof_account`. This is a 32-byte address,
   not the model's `Nat` attempt coordinate and not a commitment-tree id.
2. **The prover uses that public address as mask_nonce.**
   `crates/aspis-r1-cost-probe/src/RealR1_client.rs:85-96` asks the caller's
   callback for the key at the entered retry number and passes it to
   `generate_for_mask_nonce_with_entropy`. `RealR1_publication.rs:31-45`
   does the same with `keys[k]`. The fixed-array client does it at
   `RealR1_client.rs:156-164`.
3. **Retry number is local, not global identity.**
   `prover.rs:916-926` starts `retry_attempt` at zero. Its `:949-967` obtains
   secrets for k and advances k only on Rejected. Each entry begins again at
   zero. Equating the model's attempt Nat with this k would therefore fail
   to identify generations across entries; the source does not do so.
4. **One entered attempt owns newly constructed proving material.**
   `prover.rs:293` reserves the attempt, `:296-299` constructs masked material,
   `:321-325` derives C1/C2 salts and creates a fresh Backend/semantics, and
   `:455-459` derives folded salts/leaves and constructs its binary tree.
   C1/C2/folded tree tags separate tree families within the attempt. No
   `CommitmentId` or `instanceId` is assigned at these sites.
5. **Salt derivation includes private attempt material, not just public identity.**
   `crates/aspis-prover/src/state_only_entropy.rs:383-403` draws two private
   seed blocks for a supplied nonce. Its `:791-808` derives a leaf salt from
   the attempt binding, nonce, tree tag, leaf index and private leaf-salt
   seed. Public nonce equality alone does not identify that private seed,
   the semantic input, or the completed tree. Thus it does not provide
   InstanceRootDeterminism.

The exact source-level object corresponding to the intended tree generation
is therefore **the tree built by one entered attempt of one prover entry,
with its C1/C2/folded kind, using that attempt's reserved nonce and private
material**. Its deployed public attempt identifier is the proof-account
address. The code has no persistent immutable object called a commitment
instance that is retrieved by the model's `(Nat, Fin 3)` key.

The exhaustive Rust identifier census in the audit JSON finds no literal
`CommitmentId`, `instanceId`, or `instance_id`. This corroborates the direct
site inspection; identifier absence by itself is not a semantic proof.

## Strongest supported freshness statement and its exact domain

`RealR1_client.rs:10-19` documents that the retained public keys' durable
ledger is shared across calls, with duplicates failing closed even after
rejection. The reservation body, `state_only_entropy.rs:610-620`, checks the
context and rejects a failed reservation before mask construction. The
reservation name at `:1183-1187` depends on nonce alone, including across
statement digests. `:1360-1399` creates the reservation exclusively, returns
false on AlreadyExists, and syncs the record and directory before success.
The OS implementation `:1449-1457` roots that exclusive creation at the
supplied ledger directory. `RealR1_publication.rs:139-145` accepts that
directory from the caller.

Consequently the **shared durable ledger path supports at most one successful
reservation/build generation for a given public nonce in that ledger**,
subject to the filesystem boundary. This is the source basis for an
InstancePerCall wallet requirement. It is not root injectivity and does not
require fresh random outputs to be deterministically distinct.

There are two distinct outstanding attachments; neither should be silently
folded into source reading:

- The selected pointer-free entry is generic in `S: StateOnlyMaskNonceStore`
  (`RealR1_client.rs:48-69`). The trait at
  `state_only_hiding.rs:59-63` states the caller's storage-lifetime duty; it
  has no type-level cross-call uniqueness guarantee. The helper at `:66-74`
  records `(statement_digest, mask_nonce)` in one in-memory set. The durable
  ledger's stronger nonce-only rule must not be attributed to every generic
  store implementation. Separate supplied directories likewise do not
  constitute a single ledger. These are source domains, not a claim that a
  compliant production wallet changes ledgers or resumes trees.
- The model `AspisRR23Carriers.lean:61-65` defines
  `CommitmentId := { attempt : Nat, tree : Fin 3 }`. No source site, observer
  attachment, or proved interpretation maps the source generation provenance
  or 32-byte nonce injectively into this Nat. In particular the source does
  not say whether repeated model honest-call occurrences are distinct tree
  generations or observations of one generation. Round42's open
  W-INSTANCE-OWNERSHIP requirement already identifies exactly that missing
  injective provenance attachment (RR-LEAN-ROUND21.md:5466-5506).

**Decision:** the source supports fresh generations on the documented shared
ledger path; it does not decide the requested clause on the current model ids
without the open W-INSTANCE-OWNERSHIP attachment. InstanceRootDeterminism is
not an alternative supplied by nonce equality. Selecting either as an
established source fact would add an interpretation not present in the pin.
No assertion is made that InstancePerCall is false once the wallet's intended
generation interpretation is attached. The initial working inference that
nonce freshness alone settled model InstancePerCall was narrowed after
reading the generic entry and the existing id/provenance obligation.

## Consequences for this round

No clause/violator/satisfier is committed: those would formalize a chosen
interpretation before the source-assignment question is resolved. In
particular the old joint code's fixed base.instanceId is not silently relabelled
by call number, and a singleton ownership test is not offered as discharge
of a cross-call source requirement. The round89 height-18 joint witness is
reused only with its existing full-conjunction scope. It has not been proved
to satisfy a new instance clause.

The round93 branch remains precisely open: off DuplicateHonestLeaf the prior
first-reader build has the same id/tree/position, but its root has not been
identified with the accepted root. Under a genuinely attached InstancePerCall
clause, distinct generation calls could be excluded. Under a genuinely
attached InstanceRootDeterminism clause, equality of completed roots would
suffice. Neither route is claimed here. No publication hypothesis, new event,
or replacement probability term is added to make the requested theorem pass.

The concrete next deliverable is the source-to-model generation interpretation:
map (prover entry, entered attempt, tree kind) injectively to CommitmentId,
state the scope of the shared durable ledger and the correspondence between
model honest calls and those generations, including rebroadcasts. The source
reading recommends **InstancePerCall for newly constructed generations**;
client conformance must retain original generation identity for observations
of an already constructed proof. With that interpretation fixed, define the
clause, compile one height-18 joint satisfier of the whole conjunction, and
then compose the unmatched-root route. No owner decision is fabricated here.

## Validation and limits

New validation is read-only pinned-source inspection and an exhaustive Rust
identifier census. No Rust test, source counterexample execution, emission
build, Lean compile, axiom audit, full replay or unchanged regression ran.
There is no new theorem statement, hypothesis list, compile target, wall/RSS/
swap receipt, or formal release result to report. Existing X20 compile receipts
are hashed in the audit JSON and reused only as evidence of their historical
statements. A read-only host HOLD probe returned absent; no host build was
launched, no scope was reserved, and no file was written on the host.

`RR-LEAN-ROUND94-LANDING.json` records review_landing.py. A record-only 0/0
Lean result is hygiene, not validation of the missing theorem. All new files
are records under refine; the only existing-file change is the explicitly
requested append to RR-LEAN-20261116.md. No source, emission, model definition,
historical proof, wallet, account or key was changed.

Obligation4 remains **DONE**, conditional authored operational model,
Round90/lead accepted. Obligation8 remains **OPEN**. Out of scope:
**obligations9-13; joins(2)/(3); the endpoint**.
Status: target not yet established.
