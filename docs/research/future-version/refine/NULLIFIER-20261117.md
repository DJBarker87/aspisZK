# NULLIFIER round 1 — model note reuse

Status: target not yet established.

Branch: `aspis/nullifier-20261117`; base `719c758b192`. Owner decision item 5
opens STATE; this deliverable supplies only the model cryptographic link.
The pinned implementation is aspis-next `3df10bfced17a0b4a4ef65c638c03291e0d46cc5`.
No Rust or emitted Lean was used or changed. No source-refinement claim follows.

## Definitions audited before proof

Read the complete `/Users/dominic/ZK/AGENTS.md`, including security sections 1–8.
Read `R0P/Semantics.lean:38–54`, `R1InputWitnessCore.lean:13–24`,
`R1SpendRelation.lean:17–61`, and the actual recorded-public extractor core,
public-equality and returned-valid definitions on the host.

The concrete field is `AspisV8R15.ExactTowerBase.M31Exact`.
`ownerKey sk` is the first eight lanes of a domain-separated Poseidon sponge
(domain `0x4153_0001`, length 8).
`nullifierHash sk salt` hashes the two eight-word chunks (domain `0x4153_0002`,
length 16). `noteCommitment pk value asset salt` hashes the tuple
`pk || value || asset || salt` (domain `0x4153_0003`, length 18), in three
chunks with the last chunk zero-filled. The input relation sets the selected
pair commitment to `noteCommitment (ownerKey sk) value pub.assetId salt` and
sets `pub.nullifier = nullifierHash sk salt`; it also checks occupied-pair
selection, sibling agreement, and membership. `Rspend` includes that relation,
canonical public shape, integer balance, outputs, and append binding.

Thus the secret is bound through its owner key. An unconditional injectivity
claim for the concrete hashes is neither assumed nor proved. Identical secret
and salt give identical nullifiers. Different nullifiers for the same note
commitment imply either (1) equal note commitments for unequal tuples of
owner key, field value, asset and salt, or (2) equal owner keys for unequal
secrets. There is no discovered dependency of the nullifier on an unbound
extra input. No unconditional same-commitment implication is advertised.

## Event and open row

`NoteReuse` quantifies distinct `Fin k` submission positions, actual accepted
verdicts, successful outputs of `RawRecordedPublicSpendExtractorBin.extract`
with the matching coordinate of the private coin vector, and publics parsed
from those exact extraction views. Their opened note commitments agree and
their public nullifiers differ. Positions may hold identical submission data;
position inequality, rather than data inequality, is required.

`eventProbability` uses exactly `AspisCampaign.run`, one shared `lazyMean`
oracle table, and the independent private-coin `mean` used by
`failureProbability`. No new oracle, adversary, query budget or coin law is
introduced. `extracted_relation` derives `Rspend` from the executable checked
extractor; witness validity is not a hypothesis in the campaign theorem.

**NULLIFIER-BIND-1 — OPEN:** `commitmentBindingFailureProbability D s k`
is the probability, under that same law, of two distinct accepted and
successfully extracted submissions exhibiting `NoteCommitmentCollision` or
`OwnerKeyCollision`. The definitions in the Lean source specify every input
and equality. This term has no assumed numerical upper bound. Estimating it
for the concrete Poseidon definitions remains open. In particular, the
existing random-oracle `BinCombinedMerkleCollision.kappa` is not silently
reused as a bound on these deterministic algebraic hash collisions. No new
trust hypothesis or axiom is introduced by naming the row.

The stronger containment bound is `Pr[NoteReuse] ≤ binding term`. The requested
extraction-failure summand is therefore conservative: this event already
requires both extractions to succeed. We prove its nonnegativity and add it,
then apply the existing round-7 candidate bound. Extraction failures themselves
remain exactly the existing campaign event; they are not redefined.

## Theorems and full statements

All declarations are in `AspisCampaign.Nullifier` in
`docs/research/future-version/lean/refine/AspisCampaignNullifier.lean`.
All are mathematical/model results, not local source helpers or refinements.
Their full `#check @...` output and `#print axioms` output are captured in the
JSON receipt accompanying this record.

`AspisCampaignNullifier.lean:32` — `same_secret_salt`:

```lean
theorem same_secret_salt (p q : Public) (w z : Wspend)
    (hp : Rspend p w) (hq : Rspend q z) (sk : w.sk = z.sk) (salt : w.salt = z.salt) :
    p.nullifier = q.nullifier
```

`AspisCampaignNullifier.lean:38` — `reuse_collision`:

```lean
theorem reuse_collision (p q : Public) (w z : Wspend)
    (hp : Rspend p w) (hq : Rspend q z) (same : note p w = note q z)
    (different : p.nullifier ≠ q.nullifier) :
    NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z
```

`AspisCampaignNullifier.lean:55` — `extracted_relation`:

```lean
theorem extracted_relation (D : LiteralByteProtocol.Decoder) (item : Submission)
    (coin : GSConcreteByteDecoderBank.RawCoins) (p : Public) (w : Wspend)
    (h : Extracted D item coin p w) : Rspend p w
```

`AspisCampaignNullifier.lean:94` — `noteReuse_containment`:

```lean
theorem noteReuse_containment (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) :
    NoteReuse D items coins → CommitmentBindingFailure D items coins
```

`AspisCampaignNullifier.lean:103` — `noteReuse_le_binding`:

```lean
theorem noteReuse_le_binding (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat) :
    noteReuseProbability D s k ≤ commitmentBindingFailureProbability D s k
```

`AspisCampaignNullifier.lean:111` — `noteReuse_le_failure_add_binding`:

```lean
theorem noteReuse_le_failure_add_binding (D : LiteralByteProtocol.Decoder)
    (s : Strategy) (k : Nat) :
    noteReuseProbability D s k ≤ failureProbability D s k +
      commitmentBindingFailureProbability D s k
```

`AspisCampaignNullifier.lean:127` — `noteReuse_campaign_bound`:

```lean
theorem noteReuse_campaign_bound (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    noteReuseProbability D s k ≤ Terminal.candidateRhs Q k +
      commitmentBindingFailureProbability D s k
```

Every hypothesis is visible above. `Rspend`, secret/salt equalities,
commitment equality and nullifier inequality in the local collision lemmas
are exactly the brief's opened-note conditions. `Extracted` is the actual
successful-extraction precondition. The containment and unbudgeted probability
bounds add no hypotheses. The top theorem's only proof premise is
`Budget D s Q k`, the brief's existing campaign resource precondition, bounding
attacker calls by Q and all submissions by k for every oracle. Decoder,
strategy and natural budgets are universally quantified. No collision
resistance, injectivity, source agreement, marker invariant or clean-run
premise is assumed.

## Validation

Final source SHA256: `8698ecbe03f1e08ccfb2dcfb0b2dc090ed81b3dc0c71b616aa47b84ed24607bd`; source revision `936d6fb0cda278637023b316623feab67b51ddcf`.
All seven new theorems have full `#check` and `#print axioms` in the same
successful compile. Every axiom set is a subset of propext, Classical.choice,
and Quot.sound. No emitted external axiom appears.

`NULLIFIER-model-7`: exit 0, wall 2.45 s, peak RSS 4,408,824 KiB,
swaps 0; cgroup memory peak 380,334,080 bytes. The RSS metric includes mapped
input object data; the separately recorded cgroup metric is not substituted
for RSS. One 8 GiB cap, 6 GiB high limit, `MemorySwapMax=0`, `-j1 -M7000
-DElab.async=false`. HOLD was absent immediately before every compile launch.
X20 path record SHA256: `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`.
Lane overlay precedes the exact recorded path, with no retired overlay.

The JSON records every target, command/argv, source hash/revision, environment,
exit, wall time, peak RSS, swaps, cgroup limits and full stdout/stderr.
23 required committed campaign dependency modules were compiled sequentially
into the fresh overlay because they are absent from the X20 reference roots.
All exited 0. Other X20 model/library objects were reused by reference.
No full package, frozen manifest, emission, Rust, runtime or adversarial
suite replay was run; none of their covered source/artifacts changed.

Failed attempts retained: model-1 could not import the missing campaign
module; model-2/3 had an incorrect namespace for `candidateRhs`; model-4/5
hit deterministic elaborator heartbeat limits while composing the capped
bound; model-6 diagnosed the opened helper `add_le_add_right` as adding on
the opposite side to the intended sum. The replacement keeps probability
observables opaque, uses the direct existing candidate bound, and applies
`add_le_add` with an explicit reflexive second summand. No limit was raised,
no process was memory-killed, and the failed sources are retained in the
lane quarantine (model-1/2 share a source). The committed theorem proves
the requested sum with `Terminal.candidateRhs`; it does not claim the capped
variant from the failed attempts.

Full successful audit output:

```text
AspisCampaign.Nullifier.same_secret_salt : ∀ (p q : AspisCampaign.Nullifier.Public)
  (w z : AspisR1.SpendRelation.Wspend),
  AspisR1.SpendRelation.Rspend p w →
    AspisR1.SpendRelation.Rspend q z → Eq.{1} w.sk z.sk → Eq.{1} w.salt z.salt → Eq.{1} p.nullifier q.nullifier
AspisCampaign.Nullifier.reuse_collision : ∀ (p q : AspisCampaign.Nullifier.Public) (w z : AspisR1.SpendRelation.Wspend),
  AspisR1.SpendRelation.Rspend p w →
    AspisR1.SpendRelation.Rspend q z →
      Eq.{1} (AspisCampaign.Nullifier.note p w) (AspisCampaign.Nullifier.note q z) →
        Ne.{1} p.nullifier q.nullifier →
          AspisCampaign.Nullifier.NoteCommitmentCollision p q w z ∨ AspisCampaign.Nullifier.OwnerKeyCollision w z
AspisCampaign.Nullifier.extracted_relation : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (item : AspisCampaign.Submission) (coin : AspisR1.GSConcreteByteDecoderBank.RawCoins)
  (p : AspisCampaign.Nullifier.Public) (w : AspisR1.SpendRelation.Wspend),
  AspisCampaign.Nullifier.Extracted D item coin p w → AspisR1.SpendRelation.Rspend p w
AspisCampaign.Nullifier.noteReuse_containment : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) {k : ℕ}
  (items : List.{0} AspisCampaign.Submission) (coins : AspisCampaign.PrivateCoins k),
  AspisCampaign.Nullifier.NoteReuse D items coins → AspisCampaign.Nullifier.CommitmentBindingFailure D items coins
AspisCampaign.Nullifier.noteReuse_le_binding : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisCampaign.Strategy)
  (k : ℕ),
  LE.le.{0} (AspisCampaign.Nullifier.noteReuseProbability D s k)
    (AspisCampaign.Nullifier.commitmentBindingFailureProbability D s k)
AspisCampaign.Nullifier.noteReuse_le_failure_add_binding : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (s : AspisCampaign.Strategy) (k : ℕ),
  LE.le.{0} (AspisCampaign.Nullifier.noteReuseProbability D s k)
    (HAdd.hAdd.{0, 0, 0} (AspisCampaign.failureProbability D s k)
      (AspisCampaign.Nullifier.commitmentBindingFailureProbability D s k))
AspisCampaign.Nullifier.noteReuse_campaign_bound : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (s : AspisCampaign.Strategy) (Q k : ℕ),
  AspisCampaign.Budget D s Q k →
    LE.le.{0} (AspisCampaign.Nullifier.noteReuseProbability D s k)
      (HAdd.hAdd.{0, 0, 0} (AspisCampaign.Terminal.candidateRhs Q k)
        (AspisCampaign.Nullifier.commitmentBindingFailureProbability D s k))
'AspisCampaign.Nullifier.same_secret_salt' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisCampaign.Nullifier.reuse_collision' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisCampaign.Nullifier.extracted_relation' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisCampaign.Nullifier.noteReuse_containment' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisCampaign.Nullifier.noteReuse_le_binding' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
'AspisCampaign.Nullifier.noteReuse_le_failure_add_binding' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u}]
'AspisCampaign.Nullifier.noteReuse_campaign_bound' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```

Landing review at `fb1e5e1c505`: `python3 /Users/dominic/aspis-lead-infra/review_landing.py HEAD future-version`, exit 0. Trial merge adds exactly three lane files; no conflicts, out-of-scope changes, unsound constructs, raised limits or attribution lines. The one new Lean source has matching hash, a clean exit-0 entry, and X20 environment evidence. No exit-0 entry for the committed source contains an admission. The historical failed model-6 attempt printed a generated `sorryAx` dependency after its elaboration error; that failed attempt is retained and is not validation. The retired bind-first diagnostic is zero; X20 is the applicable check. Full review stdout is in the JSON. Final lane footprint: 8.4 MiB (well below 3 GB).

## Scope and handoff

Out of scope: source/Pool link; STATE's marker invariant; vault conservation;
deposits. No key or wallet operations occurred. Next cryptographic deliverable:
a defensible bound on NULLIFIER-BIND-1 for the actual note and owner-key hash
inputs, followed separately by source/Pool composition with STATE.

Status: target not yet established.

## Lead review of round 1 (zk-11, 17 November 2026)

Accepted. 1/1 clean in X20; standard axioms. Proved:
- noteReuse_campaign_bound: Pr[NoteReuse] ≤ the round-7 campaign extraction bound + commitmentBindingFailureProbability, in the same shared-oracle campaign with the same coins and no new adversary or budget;
- reuse_collision: two extracted spends of one note with different nullifiers exhibit a note-commitment collision or an owner-key collision. Same secret and salt give the same nullifier.
Correctly, the random-oracle kappa is NOT reused to bound collisions of the concrete Poseidon hashes. Those are deterministic algebraic functions, outside the SHA-256 oracle model.
What NULLIFIER-BIND-1 is: double-spend prevention rests on COLLISION RESISTANCE of the concrete Poseidon sponge (the owner-key and note-commitment instances). That is a standard CRYPTOGRAPHIC ASSUMPTION, as in Zcash and other note systems. It is not provable in Lean, and it is not a trust row about software. It is a new assumption in the security contract, so it goes to the owner with its concrete parameters and claimed security level.
Next, round 2, ONE deliverable: restate the bound as an explicit REDUCTION. Build, from any campaign strategy s, a collision-finding procedure B(s) whose output is a Poseidon collision whenever NoteReuse holds with extraction success. Prove Pr[NoteReuse] ≤ campaign bound + Pr[B(s) outputs a collision], and state B's cost exactly (the campaign's cost plus the extractor's).
Status: target not yet established.


## Round 2 — explicit collision-finding reduction

17 November 2026. Read the complete parent AGENTS.md and the accepted round-1
lead review above. Merged `origin/future-version` first, merge `febaeb8cda6`.
This round supplies one model reduction, in the new source
`lean/refine/AspisCampaignNullifierReduction.lean`, namespace
`AspisCampaign.Nullifier.Reduction`. It does not alter round-1 definitions.

### The procedure and its collision output

For every decoder D, strategy s and budget k, `B D s coins` executes
`AspisCampaign.run D s []` once. The coins are the SAME independent private
vector `Fin k → RawCoins` averaged in the campaign theorem; they never enter
the strategy continuations. After the run, `openings` enumerates positions
0 through k−1 in order, ignores nonexistent or rejected items, invokes the
actual recorded-public extractor once on each remaining item with its own
coin coordinate, and parses the public from the same extraction view.
Successful public/witness pairs are materialized in one list. `findCollision`
enumerates ordered pairs of this list, including self-pairs, with two
candidates per pair (note first, owner second). `scan` returns the first
candidate satisfying `Valid`, or none if no candidate does. This is a finite
scan, with no existential witness oracle or Classical.choose construction.
The noncomputable section matches the existing model's use of classical
equality and probability; it is not a compiled executable or a runtime benchmark.

The output is a pair of full structured Poseidon sponge inputs; `words`
serializes them into field sequences and `domain` supplies their tag:

- Owner: domain `0x4153_0001`, length 8, words `sk[0..8)`.
- Note: domain `0x4153_0003`, length 18, words
  `ownerKey(sk)[0..8) || (inputValue.val : M31Exact) || assetId || salt[0..8)`.

These are field inputs, not an invented byte serialization. `hash` invokes
exactly the existing `R0P.ownerKey` or `R0P.noteCommitment`. Their sponge
initial state puts domain in lane 8, length in lane 9 and zero elsewhere.
Each rate-8 chunk is added to lanes 0–7 before the existing permutation;
the output is lanes 0–7. Owner has one chunk. Note has three: pk;
(value, asset, salt 0–5); (salt 6–7, six zeros). The six zeros in the final
chunk are not six additional input fields. These definitions are the audited
`R0P/Semantics.lean:24–54` used in round 1. No collision in the nullifier
domain `0x4153_0002` is needed or claimed.

`Valid c` requires DISTINCT full inputs, equal domains and equal eight-field
outputs. `words_injective` proves that the structured representation is
injective into the actual unpadded field sequence, and `valid_encoded`
therefore proves distinct encoded field inputs, not merely distinct wrapper
values. The note comparison uses the field value, not the integer's identity.
`collision_candidate` translates either of round 1's precise collision
cases into such an output candidate. `reuse_outputs_collision` uses the
actual successful extractions and their derived spend relations, then proves
that the finite scan finds a valid collision. `B_succeeds` states this for
the actual output of B on every oracle execution with NoteReuse.

### Probability law and bound

`successProbability D s k` is exactly Pr[B(D,s) outputs a valid collision]:
the pushforward of `lazyMean (run D s []) emptyTable` with the SAME independent
private-coin `mean`. `B_output` identifies B's output on every oracle with
the deterministic postprocessing used in this probability definition;
`B_trace` identifies its entire oracle trace. Thus this is an explicit
procedure output probability, replacing the bare existential binding event
in round 1. No independent hash oracle or new adversary is introduced.

`noteReuse_le_success` proves the stronger containment bound
Pr[NoteReuse] ≤ Pr[B outputs a valid collision], because the accepted
round-1 NoteReuse event already includes successful extraction of both
spends. Adding the nonnegative campaign extraction-failure probability and
applying the unchanged round-7 theorem gives `reduction_bound`:

```text
Pr[NoteReuse] ≤ Terminal.candidateRhs Q k + Pr[B(D,s) outputs a valid collision].
```

There is NO numerical estimate of the collision probability, NO adoption of
collision resistance as a premise, and NO reuse of the SHA-256 random-oracle
kappa for deterministic Poseidon. The owner may later adopt an explicit
collision-resistance assumption with parameters and a security estimate.

### Exact resource accounting

For a fixed campaign execution H, write (q,n) = `counts D H s`, T for its
full issued oracle trace, A for accepted existing coordinates among the
first k submissions, and m for successfully parsed/extracted openings.
The reduction's live campaign resource vector is EXACTLY (q,n,T), followed
by |A| offline extractor invocations, each on its recorded view and matching
private coin. `B_trace` proves exact trace equality, including duplicates,
rejected suffixes, ordering and answers. There is no extra live oracle query,
submission, rerun of s, conditioning, or campaign query-factor loss.
`B_query_budget` gives |T| ≤ Q+1111*k under the same `Budget D s Q k`;
`extractionCalls_le` gives |A| ≤ k. Submission count is n ≤ k by the reused
`AspisCampaign.submission_count` and `Budget`; B's body invokes exactly one
run and its postprocessing contains no submit/ask operation.

Thus in the campaign's charged units the cost is its q attacker queries and
n submissions, PLUS the existing extractor cost
Σ(i∈A) C_extract(extractionView D item_i, coins_i), as already represented
by the campaign's independent per-position extraction experiment. Offline
`extractionView` reconstruction reuses recorded answers through
`OracleProgramReplay.oracleOf`; it does not query the live oracle.
No new per-extraction campaign charge or numerical extractor-time bound is
claimed. This exact statement concerns the campaign resource accounting,
not an equality of CPU time to q+n. For total local work, the implementation
also enumerates k coordinates, parses successful extractor outputs, forms
2*m*m candidates and checks at most 2*m*m candidates (stopping at the first
valid one); these checks evaluate the fixed owner/note sponge instances
locally and add no live oracle calls. The extractor computation, replay,
parsing and finite comparison overhead must be included if the owner later
instantiates a CPU or field-operation metric. In particular the reduction
does not claim those computations are free or already covered by q+n.

### Statements, hypotheses and scope

All theorems below are mathematical/model statements. The local lemmas have
only their displayed data/equality/event hypotheses. `opening_mem` takes the
brief's actual acceptance and extraction-success conditions; it does not
assume witness validity. `reuse_outputs_collision` and `B_succeeds` take
exactly the requested NoteReuse condition. The sole proof premise of the top
probability theorem is the existing `Budget D s Q k`, bounding all strategy
branches. There is no additional cryptographic, source, STATE, or runtime
premise. Helper `valid_encoded` unpacks the defined output-validity predicate;
it is not a hypothesis of the reduction theorem.

`AspisCampaignNullifierReduction.lean:45` — `hash_noteInput`:

```lean
theorem hash_noteInput (p : Public) (w : Wspend) :
    hash (.note (noteInput p w)) = note p w
```

`AspisCampaignNullifierReduction.lean:51` — `words_injective`:

```lean
theorem words_injective : Function.Injective words
```

`AspisCampaignNullifierReduction.lean:80` — `valid_encoded`:

```lean
theorem valid_encoded (c : Collision) (h : Valid c) :
    words c.1 ≠ words c.2 ∧ domain c.1 = domain c.2 ∧ hash c.1 = hash c.2
```

`AspisCampaignNullifierReduction.lean:90` — `noteInput_ne`:

```lean
theorem noteInput_ne (p q : Public) (w z : Wspend)
    (h : ¬(R0P.ownerKey w.sk = R0P.ownerKey z.sk ∧
      (w.inputValue.val : M31Exact) = (z.inputValue.val : M31Exact) ∧
      p.assetId = q.assetId ∧ w.salt = z.salt)) : noteInput p w ≠ noteInput q z
```

`AspisCampaignNullifierReduction.lean:96` — `note_valid`:

```lean
theorem note_valid (x y : NoteInput) (hn : x ≠ y)
    (he : hash (.note x) = hash (.note y)) : Valid (.note x, .note y)
```

`AspisCampaignNullifierReduction.lean:100` — `owner_valid`:

```lean
theorem owner_valid (x y : Key) (hn : x ≠ y)
    (he : R0P.ownerKey x = R0P.ownerKey y) : Valid (.owner x, .owner y)
```

`AspisCampaignNullifierReduction.lean:104` — `collision_candidate`:

```lean
theorem collision_candidate (p q : Public) (w z : Wspend)
    (h : NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z) :
    ∃ c ∈ candidates (p,w) (q,z), Valid c
```

`AspisCampaignNullifierReduction.lean:130` — `opening_mem`:

```lean
theorem opening_mem (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) (i : Fin k)
    (a : Submission) (p : Public) (w : Wspend)
    (ha : items[i.val]? = some a) (aa : a.verdict = true)
    (ea : Extracted D a (coins i) p w) :
    (p,w) ∈ openings D items coins
```

`AspisCampaignNullifierReduction.lean:146` — `scan_complete`:

```lean
theorem scan_complete (cs : List Collision) (h : ∃ c ∈ cs, Valid c) :
    ∃ c, scan cs = some c ∧ Valid c
```

`AspisCampaignNullifierReduction.lean:169` — `reuse_outputs_collision`:

```lean
theorem reuse_outputs_collision (D : LiteralByteProtocol.Decoder) {k : Nat}
    (items : List Submission) (coins : PrivateCoins k) (h : NoteReuse D items coins) :
    ∃ c, finish D items coins = some c ∧ Valid c
```

`AspisCampaignNullifierReduction.lean:189` — `B_trace`:

```lean
theorem B_trace (D : LiteralByteProtocol.Decoder) (s : Strategy) {k : Nat}
    (coins : PrivateCoins k) (H : Bytes → State) :
    (eval H (B D s coins)).1 = (eval H (run D s [])).1
```

`AspisCampaignNullifierReduction.lean:194` — `B_output`:

```lean
theorem B_output (D : LiteralByteProtocol.Decoder) (s : Strategy) {k : Nat}
    (coins : PrivateCoins k) (H : Bytes → State) :
    (eval H (B D s coins)).2 = finish D (eval H (run D s [])).2.2 coins
```

`AspisCampaignNullifierReduction.lean:199` — `B_succeeds`:

```lean
theorem B_succeeds (D : LiteralByteProtocol.Decoder) (s : Strategy) {k : Nat}
    (coins : PrivateCoins k) (H : Bytes → State)
    (h : NoteReuse D (eval H (run D s [])).2.2 coins) :
    ∃ c, (eval H (B D s coins)).2 = some c ∧ Valid c
```

`AspisCampaignNullifierReduction.lean:207` — `B_query_budget`:

```lean
theorem B_query_budget (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) (coins : PrivateCoins k) (H : Bytes → State) :
    (eval H (B D s coins)).1.length ≤ Q + 1111 * k
```

`AspisCampaignNullifierReduction.lean:219` — `extractionCalls_le`:

```lean
theorem extractionCalls_le (k : Nat) (items : List Submission) :
    extractionCalls (k
```

`AspisCampaignNullifierReduction.lean:228` — `noteReuse_le_success`:

```lean
theorem noteReuse_le_success (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat) :
    noteReuseProbability D s k ≤ successProbability D s k
```

`AspisCampaignNullifierReduction.lean:236` — `failure_nonneg`:

```lean
theorem failure_nonneg (D : LiteralByteProtocol.Decoder) (s : Strategy) (k : Nat) :
    0 ≤ failureProbability D s k
```

`AspisCampaignNullifierReduction.lean:247` — `reduction_bound`:

```lean
theorem reduction_bound (D : LiteralByteProtocol.Decoder) (s : Strategy)
    (Q k : Nat) (budget : Budget D s Q k) :
    noteReuseProbability D s k ≤ Terminal.candidateRhs Q k + successProbability D s k
```

### Round 2 validation and handoff

Final source SHA256: `3a4e5cefdd362f690323b8472c99e84daea24006917ddca2c1044276303f2e8d`; source revision
`596cb4e28242e7eaf552f05c52c9537569d83af1`. Successful attempt `NULLIFIER-r2-reduction-5`:
exit 0, wall 2.59 s, peak RSS 4,427,928 KiB, swaps 0; cgroup memory peak
392,814,592 bytes. Exact argv/LEAN_PATH, source hash/revision,
wall/RSS/swap, admission/cap receipts and complete stdout/stderr for EVERY
round-2 attempt are in `NULLIFIER-ROUND2-20261117.json`. The successful
compile printed all 18 full statements and their `#print axioms` results;
every set is a subset of propext, Classical.choice and Quot.sound. No emitted
external axiom occurs. No source limit was raised. Per-module Lean flags:
`-j1 -M7000 -DElab.async=false`, Lean 4.36.0-rc2; `FV_CAP_G=8 bash
W/fv_slot.sh NULLIFIER-r2-reduction-5 240 ...` supplied MemoryHigh 6 GiB,
MemoryMax 8 GiB, MemorySwapMax 0. HOLD was checked absent before each launch.
The X20 path hash is
`f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`.
The overlay is the existing fresh-X20 `W/p0/nullifier/objs-x20` populated in
round 1, followed by the exact recorded X20 path, with no retired overlay.
The fourth attempt waited for the host's benchmark reservation before
running; queue time is not reported as Lean wall time.

Reused, with NO recompile: `NULLIFIER-model-7` for the unchanged round-1
source (SHA256 `8698ecbe03f1e08ccfb2dcfb0b2dc090ed81b3dc0c71b616aa47b84ed24607bd`),
and the 23 accepted `NULLIFIER-dep-*` X20 receipts in
`NULLIFIER-20261117.json`. The new JSON records the current source-hash audit:
24/24 match their successful existing receipts. Imported X20 library objects
are reused by reference. No package-wide, frozen-manifest, Rust, emission,
runtime, reproducible-build or adversarial replay was run: those covered
sources/artifacts are unchanged, and this is one focused model reduction.

Failed attempts are retained with actual source revisions/hashes and full
receipts; their sources are in the lane quarantine. Attempt 1 reached
elaborator heartbeat limits while comparing hash/probability definitions.
The replacement keeps hashes/probability observables opaque and proves
failure nonnegativity separately. Attempts 2–4 hit kernel recursion depth
in the large combined collision-candidate proof; attempt 3 also exposed a
missing `ne_eq` simplification. The final replacement factors tuple
inequality, owner validity and note validity into small symbolic helpers,
uses an explicit hash-input equality bridge and direct list membership.
No limit increase or memory-killed retry occurred. Failed diagnostic outputs
include generated placeholder/self dependencies and are NOT accepted proof
evidence; the final exit-0 attempt has only standard axioms.

Landing review at `9dd1ccaafc7`:
`python3 /Users/dominic/aspis-lead-infra/review_landing.py HEAD future-version`,
exit 0. Trial merge is conflict-free and adds exactly the one new Lean
module and the round-2 JSON receipt, plus this appended record. No changes
outside the permitted paths, no unsound constructs, no raised limits, no
attribution lines. 1/1 changed Lean source has its exact hash, clean exit-0
compile and X20 evidence; no exit-0 entry for the committed source contains
an admission. Historical failed attempts are reported separately by the
reviewer and are not accepted audits. Full review stdout/stderr is retained
in the new JSON. The retired bind-first counter is informational; X20 is the
applicable environment check.

Out of scope: the Poseidon parameters and security estimate; the source link;
the STATE marker invariant. The reduction is model-only. No Rust or emitted
Lean was changed, and no wallet/key operation occurred. Remaining blocker for
the security target: the owner's explicit collision-resistance assumption
and estimate, followed separately by source composition and STATE.
Next deliverable belongs to that owner assumption/estimate and composition;
this round does not assert them.

Status: target not yet established.

## Lead review of round 2 (zk-11, 17 November 2026)

Accepted. 1/1 clean in X20; standard axioms. The explicit reduction (AspisCampaignNullifierReduction.lean:247) proves:
  Pr[NoteReuse] ≤ round-7 campaign bound + Pr[B(s) outputs a valid Poseidon collision].
It gives exact distinct inputs, encodings and domains, and campaign-plus-extractor resource accounting (|A| ≤ k extraction calls).
Owner decision (17 November, direct): NULLIFIER-BIND-1, Poseidon2 collision resistance at the quoted level, is ADOPTED as a named cryptographic assumption.
The figure the other lead asked for. This is lead arithmetic, recorded here and NOT a Lean theorem.
- B(s) evaluates Poseidon2 only on the at most k extracted witnesses: a constant number of sponge permutations each (the owner key and the note commitment), plus whatever the attacker computed offline.
- An attacker with total running time t ≤ 2^100 can evaluate at most about t Poseidon2 permutations in all.
- At the generic collision level for a 248-bit output (about T²/2^248 for T evaluations; claimed security about 2^124), the collision term is at most about t²/2^248.
- In the adopted metric, that term alone gives t/ε ≥ 2^248/t ≥ 2^148 for every t ≤ 2^100. So it does not bind the 100-bit target; the campaign term dominates.
- If the owner claims a lower collision level L bits, then t/ε ≥ 2^(2L)/t, which still meets 100 bits for t ≤ 2^100 whenever L ≥ 100.
This figure assumes the generic birthday behaviour of Poseidon2 at the quoted parameters, which is exactly what the adopted assumption states.
The lane is now PAUSED: the deliverable is complete at model level. Remaining for later rounds: the source link (the client's derive_owner_key and derive_nullifier at pin dd3a383a63f, and the verifier's nullifier check), and the composition with the STATE marker invariant. Its slot goes to redirect resistance, per the owner's priority order.
Status: target not yet established.


## Round 3 — published verifier nullifier equals the model nullifier

17 November 2026. Resumed for the double-spend priority. Read the complete
`/Users/dominic/ZK/AGENTS.md`, including security sections 1–8. Fetched origin
and fast-forward merged `origin/future-version` first, to `4570c4b02e3`.
No model, Rust, emitted Lean, Aeneas library or external contract was changed.
This round has ONE deliverable: the verifier return-buffer nullifier link.
The two new modules factor its small source/codec proof from the campaign
interface. All new theorem statements are reproduced below.

### Exact claim and STATE citation

Cite `AspisRefine.PublishedNullifier.returned_nullifier_model` for the direct
source-to-model result, or `returned_nullifier_accepted_replay` for the same
result packaged with the accepted campaign replay and extraction equation.
On the accepted **return-buffer route** of the pinned AspisX1 instruction,
they derive the exact statement, native public, proof slice, whole-byte model
public and decoded `R0P.Public M31Exact`. They prove all of the following:

- The very accepted native verifier call uses that public and proof slice.
- `set_return_data_v1` receives the returned 792-byte buffer, which is the
  encoding of `statementResult` of the very checked statement.
- Bytes `[72,104)` are exactly `digestEncoderBytes result.nullifier`, not a
  separately supplied digest or a different statement's digest.
- `absDigest result.nullifier = decoded.nullifier`. `absDigest` maps the eight
  native U32/M31 limbs to the existing model field; this is representation
  equality, not an assumption of Poseidon injectivity or a hash collision.
- The model public parses successfully; this is a derived result of the
  accepted statement-validation call, not a new premise. Every
  `Stage2.InputImage` of these SAME native public/proof arguments has exactly
  that whole-byte model statement, so its parsed public is this `decoded`.
- For any actual successful round-1 `Nullifier.Extracted D item coin decoded w`,
  this same field equals `R0P.nullifierHash w.sk w.salt`, by the unchanged
  `Nullifier.extracted_relation` and the spend relation's nullifier equation.

The projection proof uses both native statement variants and the corrected
`BindPublicEmission` serializer equations. It preserves all public bytes and
uses the model's existing parser. The accepted outer run supplies statement
validation through `stage2_owned_checked_statement`; deterministic equality
of the successful `validate_asq8` results identifies that checked statement
with the statement in `returned_statement_result`. No helper carries the
requested equality as a field or hypothesis.

The companion theorem invokes the unchanged
`AspisCampaign.SemanticCode.accepted_verifier_replay_off_global_collision`
(`AspisCampaignAcceptedReplay.lean:47`), which in turn uses the caller/query
cuts and `reached_verifier_model_prefix_replay`
(`AspisCampaignReachedVerifierPrefix.lean:234`). Its replay clause retains
exactly that accepted-run domain, four external contracts, admitted caller,
InputImage, observed campaign membership/budget, accepted `dig H` run and
absence of the same global collision. It changes neither the model log nor
its completion. The nullifier equality itself holds before and independently
of that replay clause and needs none of those collision/contract premises.
This does not newly identify the concrete Solana hash runtime with every
abstract oracle H: the replay clause is explicitly about accepted `dig H`
runs on these same native public/proof arguments, as in the reused theorem.

### Hypotheses and boundaries

The two top return theorems have ONLY two proof premises: the actual adapter
process returned `some bytes`, and the actual outer instruction succeeded.
These are the brief's accepted emitted run on the result-buffer branch;
success alone on a different route is not asserted to produce such a buffer.
All other outer binders are values, not assumptions. Allocation, authentication,
statement validation, serializer success, model parsing success, native
verifier success and the source setter call are derived.

The universally quantified InputImage clause uses only the brief's existing
byte/public carrier relation, which contains no verdict or nullifier equality.
The extraction clause uses actual successful extraction with its parsed
public, exactly the definition used in rounds 1–2; it assumes no witness
validity and derives the spend relation with the unchanged theorem.
The replay clause retains the accepted replay's named preconditions without
claiming to discharge them. The four contracts are
`CoreArraySliceOps.sliceArrayNe`, `CoreArraySliceOps.arrayMap`,
`CoreIteratorAny.chunksExactU8`, and
`CoreOptionResultCombinators.unwrapOrElse`, in their existing contract files.
No new trust row, cryptographic assumption or PlatformWord64 premise is added.
The owner's adopted NULLIFIER-BIND-1 is unchanged and is not needed to prove
this deterministic publication link.

`statement_nullifier` is a local source-to-model projection helper: its
premises are the actual semantic projection, successful whole-byte public
abstraction and successful model parse. The top theorem derives all three.
`result_nullifier_bytes` is a local source codec lemma whose sole premise is
the actual successful emitted result encoder. The top theorem derives it.
Neither helper is reported as an independent end-to-end security theorem.

Out of scope: the Pool-side marker write (STATE and P1-ACC own it); the client
`derive_nullifier` link; composition with the STATE invariant. Form 5 in this
record means the exact source setter argument. Runtime return-cell visibility,
last-writer attribution, CPI settlement and marker writes are not inferred
from a pure Aeneas source-call equation. No wallet/key operation occurred.

### Complete statements and locations

`lean/refine/AspisPublishedNullifier.lean:20` — `statement_nullifier`:

```lean
theorem statement_nullifier (s : PoolV1PairForestTerminalStatementV1)
    (pub : EmittedPublic) (mpub : ModelPublic)
    (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (hs : PoolV1PairForestTerminalStatementV1.semantic_public s = .ok pub)
    (ha : absPublic pub = .ok (some mpub))
    (hd : SemanticPublicWire.parsePublic mpub.pubBytes = some decoded) :
    absDigest (statementResult s).nullifier = decoded.nullifier
```

`lean/refine/AspisPublishedNullifier.lean:76` — `result_nullifier_bytes`:

```lean
theorem result_nullifier_bytes (r : PoolV1PairForestTerminalResultV1)
    (bytes : Array U8 792#usize)
    (he : encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok bytes)) :
    (bytes.val.drop 72).take 32 = (Pool.digestEncoderBytes r.nullifier).val
```

`lean/refine/AspisPublishedNullifier.lean:99` — `returned_nullifier_model`:

```lean
theorem returned_nullifier_model
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    ∃ (s : PoolV1PairForestTerminalStatementV1) (pub : EmittedPublic)
      (proof : Slice U8) (mpub : ModelPublic)
      (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact),
      PoolV1PairForestTerminalStatementV1.semantic_public s = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proof () = .ok (.Ok ()) ∧
      encode_pool_v1_pair_forest_terminal_result_v1 (statementResult s) = .ok (.Ok bytes) ∧
      set_return_data_v1 (Array.to_slice bytes) = .ok () ∧
      absPublic pub = .ok (some mpub) ∧
      SemanticPublicWire.parsePublic mpub.pubBytes = some decoded ∧
      (bytes.val.drop 72).take 32 = (Pool.digestEncoderBytes (statementResult s).nullifier).val ∧
      absDigest (statementResult s).nullifier = decoded.nullifier ∧
      ∀ input, Stage2.InputImage pub proof input → input.statement = mpub
```

`lean/refine/AspisCampaignPublishedNullifier.lean:17` — `returned_nullifier_accepted_replay`:

```lean
theorem returned_nullifier_accepted_replay
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    ∃ (statement : PoolV1PairForestTerminalStatementV1) (pub : Semantic.EmittedPublic)
      (proof : Slice U8) (mpub : Semantic.ModelPublic)
      (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact),
      PoolV1PairForestTerminalStatementV1.semantic_public statement = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proof () = .ok (.Ok ()) ∧
      encode_pool_v1_pair_forest_terminal_result_v1 (Adapter.statementResult statement) = .ok (.Ok bytes) ∧
      set_return_data_v1 (Array.to_slice bytes) = .ok () ∧
      Semantic.absPublic pub = .ok (some mpub) ∧
      SemanticPublicWire.parsePublic mpub.pubBytes = some decoded ∧
      (bytes.val.drop 72).take 32 = (Pool.digestEncoderBytes (Adapter.statementResult statement).nullifier).val ∧
      Semantic.absDigest (Adapter.statementResult statement).nullifier = decoded.nullifier ∧
      (∀ input, Stage2.InputImage pub proof input →
        input.statement = mpub ∧ SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded) ∧
      (∀ (D : LiteralByteProtocol.Decoder) (item : Submission)
        (coin : GSConcreteByteDecoderBank.RawCoins) (w : SpendRelation.Wspend),
        Nullifier.Extracted D item coin decoded w →
        Semantic.absDigest (Adapter.statementResult statement).nullifier = R0P.nullifierHash w.sk w.salt) ∧
      (∀ (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
        (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
        (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
        (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
        (D : LiteralByteProtocol.Decoder) (s : Observed.Strategy) (Q k : Nat)
        (budget : Observed.Budget D s Q k) (H : Oracle) (item : Submission),
        item ∈ (eval H (Observed.run D s [])).2.2 →
        Parser.PackedCallerAdmitted proof → Stage2.InputImage pub proof item.input →
        aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ()) →
        ¬ BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+1111*k)
          (eval H (Observed.run D s [])) →
        aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked
          (dig (SemanticCode.replayOracle (SourceObservations.modelRun D item.input H).1)) pub proof () .NONE =
        aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE)
```

### X20 validation, receipts and reuse

Full per-attempt argv, LEAN_PATH, exact source revision/hash, exit, wall,
RSS, swaps, scope/admission/cap records and complete axiom output are retained
in `NULLIFIER-ROUND3-20261117.json`. Every compile used `FV_CAP_G=8 bash
W/fv_slot.sh <fresh-attempt> 240 env LEAN_PATH=... lean -j1 -M7000
-DElab.async=false -R W/p0/nullifier ...`, with MemoryHigh 6 GiB,
MemoryMax 8 GiB and MemorySwapMax 0. HOLD was absent at each launch; the
driver checks before every compile and would wait/recheck at three minutes
if present. Only one lane scope ran at a time. The host admission receipts
record concurrent reservations before each scope. The lane footprint is
38 MiB. No old `objs` overlay is on the path.

The path is `W/p0/nullifier/objs-x20` followed by the exact X20 environment
file; recorded path SHA256
`f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`.
This is the fresh X20 overlay created in round 1, reusing its valid committed
objects and adding only the missing committed dependency closure and the two
new modules. Objects from the X20 rebuild roots were referenced, never copied.
The four read-only pinned emission source hashes were checked on the host
and all match the brief; exact values are in the JSON.

Focused successful changed-module compiles:

| Module / attempt | Source SHA256 | Exit | Wall | Peak RSS KiB | Swap |
|---|---|---:|---:|---:|---:|
| AspisPublishedNullifier.lean / `NULLIFIER-r3-published-2` | `af107e5fbbb80f5e1d511af0962f7298eafd860a7679a3ca4f1943128758b00b` | 0 | 0:01.91 | 4528856 | 0 |
| AspisCampaignPublishedNullifier.lean / `NULLIFIER-r3-campaign-1` | `df9bf7891316781433eace6d320793eafde8816d94a56a3f5c60773a66e9d207` | 0 | 0:01.86 | 4629744 | 0 |

Smallest new source/codec module compiled before its new campaign consumer.
The final axiom audit is printed in each source and in its same successful
receipt; neither successful changed source depends on an admission or a
non-emission axiom. `statement_nullifier` and `result_nullifier_bytes` have
only propext, Classical.choice and Quot.sound. The two top theorems additionally
mention the 44 pinned emission externals listed individually below with
verified trust rows. No behaviour of an opaque external is invented here.

The first focused attempt (`NULLIFIER-r3-published-1`, revision `97aeb9ae25b`)
failed at the byte-layout helper: the simplifier left small fixed offset
subtractions and drops. Replacement: explicit symbolic drop/take lemmas for
the two 32-byte account arrays and digest, plus reductions of the small offset
numerals. No recurrence, large concrete reduction, memory failure or limit
increase was involved. Its failed source is retained in lane quarantine;
its placeholder axiom diagnostics are not accepted evidence. Attempt 2 and
the dependent campaign module both passed cleanly.

Unchanged-source evidence: the JSON audits **702/702 reused committed
refinement sources** by exact SHA256 against prior X20 or NULLIFIER receipts,
with a per-file record reference. In particular the adapter's
`AspisAdapterReturn`, `AspisAdapterDeploymentEntry`, `BindPublicEndpoint` and
`AspisSemanticPublicProjection` retain the X20 round-6 evidence in
`refine/rebuild-x20/round6/replay-receipts.json.gz`; round-1 NULLIFIER objects
retain their accepted `NULLIFIER-dep-*`/`NULLIFIER-model-7` receipts.
No reused file was changed to fit this proof.

The current overlay lacked 85 committed modules in the two new imports'
closure (including accepted replay and six result-wire dependencies). Those
were compiled in dependency order in separate 8 GiB scopes, all exit 0, with
per-source hashes and full receipts in the new JSON. These are focused
missing-object builds, not a package-wide/full manifest replay. The replay
sources themselves are unchanged. Their new receipts include
`NULLIFIER-r3-dep-AspisCampaignReachedVerifierPrefix-1` and
`NULLIFIER-r3-dep-AspisCampaignAcceptedReplay-1`; their original accepted
campaign evidence remains in `CAMPAIGN-ROUND18-COMPILES.json` and earlier
campaign records. No unchanged full regression was repeated. No Rust, SBF,
runtime, adversarial or reproducible-build gate was run: their covered source
and artifacts are unchanged by this deterministic Lean refinement.

### Pinned external axioms in the two top theorems

The following list is copied from the verified X20 round-6 external-to-trust
map. Full source citations, row text identifiers and verification metadata
are retained for each in the new JSON. These are declarations from the pinned
TypesExternal/FunsExternal boundary, not axioms introduced by this lane.

| Pinned external | Trust row |
|---|---|
| `AspisX1.set_return_data_v1` | RuntimeReturnData |
| `solana_hash.Hash` | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey` | SdkTypeModels (HM-A) |
| `solana_sha256_hasher.hashv` | RuntimeSha256Value |
| `AspisX1.r1_pool_adapter.write_lamports` | AccountWriteBoundary |
| `AspisX1.r1_pool_adapter.write_zero_data` | AccountWriteBoundary |
| `AspisX1.solana_msg.sol_log` | RuntimeLog |
| `solana_sdk_ids.bpf_loader_upgradeable.id` | SdkConstant |
| `AspisX1.alloc.collections.TryReserveError` | AllocatorABICompilerSourceToELF + TrustedStd |
| `AspisX1.alloc.rc.Rc` | S2TrustedSdkBorrow |
| `AspisX1.core.cell.Ref` | S2TrustedSdkBorrow |
| `AspisX1.core.cell.RefCell` | S2TrustedSdkBorrow |
| `AspisX1.core.hint.black_box` | TrustedStd |
| `AspisX1.solana_account_info.AccountInfo.try_borrow_data` | S2TrustedSdkBorrow |
| `AspisX1.solana_account_info.AccountInfo.try_lamports` | S2TrustedSdkBorrow |
| `AspisX1.solana_hash.Hash.to_bytes` | SdkTypeModels (HM-A) |
| `AspisX1.solana_pubkey.Pubkey.create_program_address` | SdkAddressDerivation |
| `AspisX1.solana_pubkey.Pubkey.create_with_seed` | SdkAddressDerivation |
| `AspisX1.solana_pubkey.Pubkey.new_from_array` | SdkTypeModels (HM-A) |
| `AspisX1.solana_pubkey.Pubkey.to_bytes` | SdkTypeModels (HM-A) |
| `AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` | AllocatorABICompilerSourceToELF + TrustedStd |
| `AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq` | CoreArraySliceOps (HM-D) |
| `AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq` | CoreArraySliceOps (HM-D) |
| `AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne` | CoreArraySliceOps (HM-D) |
| `AspisX1.alloc.vec.Vec.into_boxed_slice` | AllocatorABICompilerSourceToELF + TrustedStd |
| `AspisX1.alloc.vec.Vec.try_reserve_exact` | AllocatorABICompilerSourceToELF + TrustedStd |
| `AspisX1.core.array.Array.map` | CoreArraySliceOps (HM-D) |
| `AspisX1.core.option.OptionShared0T.copied` | CoreOptionResultCombinators (HM-C) |
| `AspisX1.core.result.Result.unwrap_or_else` | CoreOptionResultCombinators (HM-C) |
| `AspisX1.core.slice.Slice.first` | CoreArraySliceOps (HM-D) |
| `AspisX1.core.slice.Slice.starts_with` | CoreArraySliceOps (HM-D) |
| `AspisX1.core.str.Str.as_bytes` | TrustedStd |
| `AspisX1.core.str.converts.from_utf8` | TrustedStd |
| `AspisX1.core.str.error.Utf8Error` | TrustedStd |
| `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | SdkTypeModels (HM-A) |
| `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref` | SdkTypeModels (HM-A) |
| `AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get` | RuntimeClockSlotBinding |
| `AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone` | SdkTypeModels (HM-A) |
| `AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from` | SdkTypeModels (HM-A) |
| `AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref` | S2TrustedSdkBorrow |
| `AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq` | CoreOptionResultCombinators (HM-C) |
| `AspisX1.core.result.Result.Insts.CoreCloneClone.clone` | CoreOptionResultCombinators (HM-C) |
| `AspisX1.core.iter.traits.iterator.Iterator.any.default` | CoreIteratorAny |
| `AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone` | TrustedStd |

### Landing and handoff

Landing review at `ec9d91af9c2`: `python3
/Users/dominic/aspis-lead-infra/review_landing.py HEAD future-version`, exit 0.
The trial merge is conflict-free and brings exactly two new Lean sources,
one new receipt JSON and the appended Round 3 record. No files outside the
allowed paths, no unsound constructs, no raised limits, no attribution lines.
2/2 committed Lean sources have their exact hashes, clean exit-0 compile
entries and X20 evidence; no exit-0 entry on either committed source contains
an admission. The retired bind-first counter is informational. Full review
stdout is retained in the new JSON. This final record-only update changes
neither compiled source nor its assumptions.

Established: exact source return-buffer nullifier = parsed model public
nullifier, with the existing extraction nullifier equation and same accepted
campaign replay interface. Retained assumptions are the emitted success
branch, pinned external boundary and the explicit existing premises of the
conditional campaign replay clause. No new assumption is added to the
nullifier equality. Remaining blocker for the overall security target is
composition with the Pool marker/state invariant and the other owning-lane
obligations. The next deliverable belongs to STATE/P1-ACC's marker composition;
the client derivation link remains separate.

Status: target not yet established.

## Lead review of round 3 (zk-11, 17 November 2026)

Accepted. 2/2 clean in X20; 702 unchanged sources were matched to their receipts.
- returned_nullifier_model (AspisPublishedNullifier.lean:99): on the accepted return-buffer route, bytes [72,104) of the returned form-5 result encode the nullifier whose field abstraction equals the decoded model public's `nullifier`.
- returned_nullifier_accepted_replay (AspisCampaignPublishedNullifier.lean:17) adds the accepted replay and the successful-extraction equation to nullifierHash sk salt. It keeps those results' explicit premises.
This is the theorem the STATE lane can cite, linking the Pool's marker invariant (no two committed spends share a nullifier) to rounds 1-2 (one note, one nullifier, under the adopted Poseidon2 assumption).
The lane is PAUSED again; its deliverables are done. The composition into a "no double spend" statement belongs to the STATE lane. The client derive_nullifier link at dd3a383a63f remains for later.
Status: target not yet established.
