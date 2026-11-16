# R-BIND round 4 — 16 November 2026

Lane `aspis/r-bind-20261116`; parent `081e09b8df369bb510c9530e72a19cd9d33a4bb4`.
Landed-source snapshot: `origin/future-version` at
`df48af25d420360a6e512c9d1f7eb7c4d87b9fe8`.

## Structure and parser

Public, before:

```lean
structure Public (K : Type) where
  variant : Variant
  anchor : Digest K
  nullifier : Digest K
  assetId : K
  recipient : Option (Digest K)
  change : Digest K
  withdrawalAmount : Option K
  nextPairIndex : Nat
  snapshotFrontier : Fin 20 → Digest K
  nextRoot : Digest K
  nextFrontier : Fin 20 → Digest K
```

Public, after:

```lean
structure Public (K : Type) where
  variant : Variant
  anchor : Digest K
  nullifier : Digest K
  assetId : K
  recipient : Option (Digest K)
  change : Digest K
  withdrawalAmount : Option K
  nextPairIndex : Nat
  snapshotFrontier : Fin 20 → Digest K
  nextRoot : Digest K
  nextFrontier : Fin 20 → Digest K
  /-- PIN2 binding suffix of `public_bytes`: `statement.pool` (32 bytes). -/
  pool : List (Fin 256)
  /-- PIN2 binding suffix: the deployment domain (32 bytes). -/
  deploymentDomain : List (Fin 256)
  /-- PIN2 binding suffix: the withdrawal destination token account (32 bytes),
  present exactly for a withdrawal (`has_destination = 1`). -/
  destination : Option (List (Fin 256))
```

decodeAfter, before:

```lean
def decodeAfter (anchor nullifier : Digest) (assetId : M31) (change : Digest)
    (bytes : List Byte) : Option Common := do
  let (index, rest) ← readIndex bytes
  let (snapshot, rest) ← readFrontier rest
  let (root, rest) ← readDigest rest
  let (frontier, rest) ← readFrontier rest
  if rest.isEmpty then
    some ⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier⟩
  else none
```

decodeAfter, after:

```lean
def decodeAfter (anchor nullifier : Digest) (assetId : M31) (change : Digest)
    (bytes : List Byte) : Option Common := do
  let (index, rest) ← readIndex bytes
  let (snapshot, rest) ← readFrontier rest
  let (root, rest) ← readDigest rest
  let (frontier, rest) ← readFrontier rest
  let (pool, rest) ← readBytes32 rest
  let (domain, rest) ← readBytes32 rest
  let (destination, rest) ← readDestination rest
  if rest.isEmpty then
    some ⟨anchor, nullifier, assetId, change, index, snapshot, root, frontier,
      pool, domain, destination⟩
  else none
```


statement text identical; carrier R0P.Public extended by three fields; the experiment's public parse now accepts exactly the deployed layout; the theorem is the corrected one, not the old one.

## Validation record

The five authorised helper corrections are applied. The decode module imports
and re-exports `R1PublicSourceRawEncodingSuccess`. The
[correction ledger](r-bind/round4/helper-corrections.json) contains the exact
before/after helper statements, source hashes and file:line references.
The [caller scan](r-bind/round4/round4-caller-scan.json) and reverse import
closure identify only the three helper modules; there are no additional
constructor callers in that closure. The generic helpers forward the authorised
DestinationShape premise to PIN2's `PublicSourceRawMap.decode_of_serialize`.

[Full new/helper statements](r-bind/round4/statements.json) record every binder.
The generic source-boundary helpers retain `SourceSerializerRefines`, and the
validated helper retains `SourceValidationAmountGuard`. Their amount and new
destination premises are those in the authorised proposal. These are local
source-helper results; the generic source serializer proposition is still a
hypothesis.

`BindPublicEmission.public_transfer_decoded` and
`BindPublicEmission.public_withdrawal_decoded` compose the landed
`public_transfer_bytes` / `public_withdrawal_bytes` results with the parser.
The exact projection constructors and proofs are in
[BindPublicEmission.lean](../lean/refine/bind/BindPublicEmission.lean).
Their hypotheses are canonical emitted M31 coordinates (`hc`), canonical
transition coordinates (`ht`), and, for withdrawal, the model's nonzero-amount
condition (`hn : absM31 p.amount ≠ 0`). The two destination-shape helper
theorems are proved from the transfer and withdrawal constructors. No
serializer-equality, decoder-equality or DestinationShape hypothesis is added
to either decoded-emission theorem. These are refinements of `public_bytes`
on the displayed domain; this record adds no proof of caller validation.
All eight new Gate 3 theorems print only `propext`, `Classical.choice`,
`Quot.sound`; no external contract hypothesis is needed for them.

The two probability bounds and all 14 R33-NV theorems were audited by
[BindRound4TopAudit.lean](../lean/refine/bind/BindRound4TopAudit.lean).
Their [16 elaborated top statements](r-bind/round4/top-statement-identity.json)
compare byte-for-byte, and their source files hash-match the
[recorded complete statements](r-bind/round3-top-statements.json); all 18
recorded declarations, including the two auxiliary declarations, match.
The [audit output](r-bind/round4/top-audit.log) contains the full printed
statements, axioms and 53,157-constant walk. Only the three standard axioms
occur, and no new top hypothesis occurs.

The import graph selects **141** landed `lean/refine` modules.
[Every import witness](r-bind/round4/import-witnesses.json) ends at `R0P.Core`.
[The per-module result](r-bind/round4/landed-results.json) records the snapshot
path, SHA256, full-source identity and compile attempt: **138 pass with
statement text identical; three remain unsuccessful**:
`AspisRefineEnv`, `AspisSemanticPublicEquation`,
`AspisSemanticPublicFinding`. Those three sources were not changed.
The detailed stopped-item findings and symbolic counterexample source/evidence
are retained only in `W/p0/bind/HOST-ONLY.md` and the host lane directory.
Task 3 is therefore incomplete.

The [final ledger audit](r-bind/round4/ledger-audit.json) checks source/object
identity and predecessor ordering; [the ledger](r-bind/round4/ledger.tsv)
retains the successful attempts. The original 550-module affected closure
is fully validated; unchanged round-3 objects are reused by reference.
The environment check passed all four pinned emission hashes. The original
field-abstraction modules were not edited; no cold dependency build, package
replay, Rust/SBF build or frozen-manifest replay was launched.

[Every physical compile receipt](r-bind/round4/compiles.json) records target,
inner and wrapper commands, source SHA256/revision, LEAN_PATH, exit, wall,
peak RSS, cgroup limits, swap and `#print axioms` output (or explicit N/A).
Failed elaboration receipts are failure evidence; their compiler-generated
`sorryAx` output is never accepted as proof evidence or installed as an object.
The [external axiom table](r-bind/round4/external-axioms.json) maps all 44
pinned externals appearing in successful landed-module receipts to their exact
verifier trust-map rows. The helper and Gate 3 results use only standard axioms.
[Source identities](r-bind/round4/source-manifest.json) and the
[summary](r-bind/round4/summary.json) pin the final overlay.

Physical compiles: 155; successes: 147; unsuccessful: 8.
Compile wall sum (excluding admission/slot waiting): 362.81 seconds; successful wall sum:
341.80 seconds. Peak RSS: 4,488,232 KiB; swap: zero.
All compiles use one lane scope at a time, `FV_CAP_G=8 fv_slot.sh`,
`lean -j1 -M7000 -DElab.async=false`, with HOLD checked before each wrapper
launch. No memory-pressure kill or cap increase occurred. One duplicate
wrapper waiter was terminated before obtaining a slot; it launched no compile
and has no compile receipt. Final lane footprint: 221 MB, below 3 GB. No lane compile remains running.
The [104 additional object references](r-bind/round4/reference-objects.json)
have source identities checked against the landed snapshot.

Next deliverable: lead resolution of the three stopped landed modules,
followed by their focused replay and dependent ledger update.

Status: target not yet established.

## Lead review of round 4 (zk-11, 16 November 2026): ready to land

Accepted.
- The five decode helpers carry DestinationShape, and every caller discharges it from the constructors.
- failure_bound40P_model, failure_le_per_query_model and the 14 R33-NV statements: text identical; carrier R0P.Public extended by three fields; the experiment's public parse now accepts exactly the deployed layout; the theorem is the corrected one, not the old one. Standard axioms, a clean 53,157-constant walk, no new hypothesis.
- Gate 3: BindPublicEmission joins public_transfer_bytes / public_withdrawal_bytes with the corrected decoder, under canonical coordinates and transition and a nonzero withdrawal amount.
- The ledger has 706 valid entries and zero errors. 138 of 141 landed lean/refine modules recompile at df48af25d420.
Ruling on the three that do not:
- AspisRefineEnv imports both emitted programs. It is the deliberately failing joint-import reproducer and stays outside the verifier environment. Not part of the corrected closure.
- AspisSemanticPublicFinding states properties of the pre-correction parser (public_oversized_rejected), which are false on the corrected domain, as intended. SUPERSEDED, kept as history; not part of the corrected closure.
- AspisSemanticPublicEquation is built on the pre-correction Common. SUPERSEDED by BindPublicEmission, kept as history; not part of the corrected closure.
Environment after landing: the corrected objects W/p0/bind/objs come FIRST on every verifier-side lane's LEAN_PATH, ahead of W/p0/env/objs and W/x6/objs. A theorem compiled only against the pre-correction objects is not about the corrected model until it is recompiled.
Status: target not yet established.
