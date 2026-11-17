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
