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
