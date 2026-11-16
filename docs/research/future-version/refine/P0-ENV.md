# P0-ENV — R33 port succeeded; joint environment blocked

16 November 2026. Branch `aspis/p0-env-20261116`, source base
`a24aaaa46a29738a8bde562bfc7b971659b28a0b`; pinned Rust
`3df10bfced17a0b4a4ef65c638c03291e0d46cc5`. The enclosing commit pins the
new sources and this record. Host lane `/home/dombarker/project-offloads/future-version-20261111/p0/env`.

**G6 is not closed.** No working `AspisRefineEnv.olean` was produced. The requested
joint import is rejected because the two pinned native emissions independently
declare global external constants with the same names. A second requested
obligation is false: the R33 import closure contains 21 modules classified
class iii (two-transaction) by the existing classifier. Compilation stopped
when these findings were established; no emitted file, library, or model was
edited to evade either failure.

Established: all 49 R33 modules compile under Lean 4.36.0-rc2 against X6;
48 compile byte-for-byte unchanged, and the measurement-only ConstantWalk has
one output-path relocation. Every theorem statement and every proof is
byte-identical to the source base. Both bound theorems and all 14 R33-NV
correspondence theorems report exactly `[propext, Classical.choice, Quot.sound]`.
These are model results, not source-helper or source-to-model refinements.
No new mathematical theorem, hypothesis, axiom, or security assumption was added.

## Dependency compatibility and exact path

Both drivers use the same physical Aeneas and Mathlib object directories:
`W/x6/bin/fv_x6_compile.sh` and `W/x6/run/env.txt` select
`W/x3/aeneas-src/backends/lean/.lake/build/lib/lean` followed by the package
object directories under that same backend; `W/x7/bin/fv_emit_native.sh` uses
exactly that backend and its packages. Both native `lean-version.txt` files
and X6's environment record report Lean 4.36.0-rc2, Linux x86_64,
commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`. Mathlib checkout reports
`9d581dfff2e41de989072ea63abf3daf69311520`. The Aeneas pin is
`0d21a9ec7bbbb110110cacc14464a47fd71c8705` per the pin/build records (its host
source directory has no `.git`; no new git-revision claim is made for it).

The sets refer to the same dependency files, so their resolved dependency
hashes are identical by reference, not independently copied versions. Current
hashes of representative shared dependencies:

| Module | Resolved object | SHA-256 |
|---|---|---|
| Aeneas | `/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean/Aeneas.olean` | `1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608` |
| Mathlib | `/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean` | `a93c7c912ebd2e31fde134fb5d0b1222edb5b8febd954230768c305c4c906fcb` |
| Init | `/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/lib/lean/Init.olean` | `dba3252a05f3fdf148c88f9775ff5a32175adbf7815e62da728c8d36d187699b` |
| Lean | `/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/lib/lean/Lean.olean` | `4a3663c730dac88f0e4138e66221e388826a23a608441459b2dc59f09c362872` |

This is a compatibility check of the supplied cached sets and their recorded
build paths, not a fresh rebuild or historical whole-library hash attestation.
No library rebuild or fix was needed. The joint-import failure names duplicate
external declarations, not a toolchain or dependency-version mismatch.

The **candidate** LEAN_PATH used by every compile in this lane, in exact order
(including explicit ASCII package ordering), is:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/env/objs:/home/dombarker/project-offloads/future-version-20261111/x6/objs:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/out:/home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/pool/native/out:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Cli/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/LeanSearchClient/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/Qq/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/aesop/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/batteries/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/importGraph/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/plausible/.lake/build/lib/lean:/home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/proofwidgets/.lake/build/lib/lean
```

It is stored as `W/p0/env/lean_path.txt`. X6 and the two native output sets
are read only and referenced in place. No old 4.32 object set is on this path.
The supplied build drivers' package glob order differs from this explicit
ordering; all package directories and resolved Aeneas/Mathlib roots are the
same. This does not remedy the duplicate external declarations.

Object manifests below cover every `.olean*` file, including sidecars;
counts are files, not module counts (X6 has 1,392 `.olean` modules).

| Set | Files | Manifest in lane | Manifest SHA-256 |
|---|---:|---|---|
| x6 | 1564 | `x6-objects.sha256` | `8d08e725a642bf8fab7b516fe15e573b0c36c66b55d2c2578a1a39484af70796` |
| verifier | 12 | `verifier-objects.sha256` | `587a10a8a2b351715a2624d2dc9597ebd2d5a6c38262841ccfa0bf4f3ad8d025` |
| pool | 12 | `pool-objects.sha256` | `5e7facc3045d35f9df3d8afe6b0a7c24ed37cc36c4ba9bd974e0084ef361b89a` |
| lane overlay (49 R33 + standalone audit; no joint smoke object) | 50 | `overlay-objects.sha256` | `25c3046ce94adbf32f09eebe2b7af796515731da19f9fe370b168df90852c020` |

Original source/input manifests and tooling hashes:

```text
02c661450ab9983d1d46aa1417a451e8cd76b8914a13a4a9f6ff5c3446929946  /home/dombarker/project-offloads/future-version-20261111/x6/MANIFEST.sha256
730486c79c6519805bde8951954bd9e333853f2209bee2410e9c5962de5ac523  /home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/native/inputs.sha256
c2d60ab64f91ca256dfe0013c5f32ca63ce861e7a4175efe26417e02e0e18cd1  /home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/pool/native/inputs.sha256
12fb593d2fe949112f0db995ea6648dd0a8521ed1951005839942ab084eb3364  /home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/lake-manifest.json
db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00  /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608  /home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/build/lib/lean/Aeneas.olean
a93c7c912ebd2e31fde134fb5d0b1222edb5b8febd954230768c305c4c906fcb  /home/dombarker/project-offloads/future-version-20261111/x3/aeneas-src/backends/lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean

```

## Pinned-source check

The four pinned hashes were checked before compilation and checked again at
the end; all match. `W/p0/env/check_env.sh` is executable and contains exactly
one line:

```sh
sha256sum --check /home/dombarker/project-offloads/future-version-20261111/p0/env/pinned.sha256
```

Its pinned manifest is:

```text
7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3  /home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/aeneas/raw/AspisX1/Funs.lean
83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40  /home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/verifier/aeneas/raw/AspisX1/Types.lean
af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13  /home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/pool/aeneas/raw/AspisX2/Funs.lean
dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35  /home/dombarker/project-offloads/future-version-20261111/x7/runs/cand-ad4956469732/pool/aeneas/raw/AspisX2/Types.lean

```

Run with `bash "$W/p0/env/check_env.sh"`. This checks raw source identity; it
does not assert that the joint environment exists or validate object freshness.

## Counterexample 1: duplicate global externals

`lean/refine/AspisRefineEnv.lean:1` imports AspisX1.Funs, AspisX2.Funs, both R33
tops, AspisV8R15.ExactTowerBase and WideTower, and contains fully qualified
`#check`s of representatives. Its one compile exits 1 before any `#check`:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/env/src/AspisRefineEnv.lean:1:0: error: import AspisX2.TypesExternal failed, environment already contains 'core.str.error.Utf8Error' from AspisX1.TypesExternal

```

The committed smoke differs from the attempted host source only in its module
comment, now explicitly marking this known failure; its final SHA-256 is
`bbdd3debb02187132cf5f07c9e4d39b880a1c95d123cc25d9d5749116015bd78`. Imports and checks are unchanged.
The receipt/table pins the attempted source, retained unchanged on the host.
No unchanged failed import was rerun for this comment correction.

This is a hard duplicate declaration, not ambiguous open-namespace lookup.
TypesExternal and FunsExternal have global declarations, despite the separate
AspisX1/AspisX2 namespaces of the principal generated modules. Textual inventory
finds 26 duplicate global `axiom` names: six external types and twenty external
functions. Only the first encountered import failure was kernel-loader tested;
the following complete overlap inventory is source inspection, not 26 separate
failed compilations. No new axioms were introduced by this lane.

Paths below abbreviate
`W/x7/runs/cand-ad4956469732/<program>/native/src/AspisX<1,2>/`;
`TypesExternal`/`FunsExternal` have suffix `.lean`. Native sources are byte
copies of raw templates according to the native input manifests.

| Global name | Verifier file:line | Pool file:line |
|---|---|---|
| `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` | FunsExternal:191 | FunsExternal:197 |
| `Shared0Slice.Insts.CoreCmpPartialEqArray.eq` | FunsExternal:50 | FunsExternal:50 |
| `Slice.Insts.CoreCmpPartialEqArray.eq` | FunsExternal:39 | FunsExternal:39 |
| `Slice.Insts.CoreCmpPartialEqArray.ne` | FunsExternal:29 | FunsExternal:29 |
| `alloc.rc.Rc` | TypesExternal:55 | TypesExternal:62 |
| `alloc.vec.Vec.into_boxed_slice` | FunsExternal:210 | FunsExternal:206 |
| `core.array.Array.map` | FunsExternal:60 | FunsExternal:71 |
| `core.cell.Ref` | TypesExternal:34 | TypesExternal:34 |
| `core.cell.Ref.Insts.CoreOpsDerefDeref.deref` | FunsExternal:71 | FunsExternal:97 |
| `core.cell.RefCell` | TypesExternal:27 | TypesExternal:27 |
| `core.option.Option.Insts.CoreCmpPartialEqOption.eq` | FunsExternal:118 | FunsExternal:122 |
| `core.str.converts.from_utf8` | FunsExternal:175 | FunsExternal:188 |
| `core.str.error.Utf8Error` | TypesExternal:41 | TypesExternal:55 |
| `solana_account_info.AccountInfo.try_borrow_data` | FunsExternal:230 | FunsExternal:253 |
| `solana_clock.Clock.Insts.Solana_sysvarSysvar.get` | FunsExternal:347 | FunsExternal:530 |
| `solana_hash.Hash` | TypesExternal:69 | TypesExternal:76 |
| `solana_hash.Hash.to_bytes` | FunsExternal:242 | FunsExternal:265 |
| `solana_pubkey.Pubkey` | TypesExternal:62 | TypesExternal:69 |
| `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | FunsExternal:278 | FunsExternal:331 |
| `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref` | FunsExternal:323 | FunsExternal:393 |
| `solana_pubkey.Pubkey.create_program_address` | FunsExternal:304 | FunsExternal:374 |
| `solana_pubkey.Pubkey.create_with_seed` | FunsExternal:294 | FunsExternal:354 |
| `solana_pubkey.Pubkey.new_from_array` | FunsExternal:286 | FunsExternal:339 |
| `solana_pubkey.Pubkey.to_bytes` | FunsExternal:314 | FunsExternal:384 |
| `solana_sdk_ids.bpf_loader_upgradeable.id` | FunsExternal:331 | FunsExternal:424 |
| `solana_sha256_hasher.hashv` | FunsExternal:338 | FunsExternal:452 |

Proposed resolution, **not implemented or validated**: a reviewed joint
extraction/packaging scheme that declares genuinely shared external types once
and gives program-specific external functions distinct full names, followed by
native object rebuilds and an audit of their correspondence to the pinned
emission. This needs a scope decision because the current task forbids editing
emitted Lean and patching Aeneas/library code. Merely moving directories,
changing import order, opening namespaces, or adding aliases cannot merge two
existing global declarations. No object-loader, shadowing, or trust workaround
was attempted. Neither a working one-program-plus-model import nor any field
refinement is claimed from the failed smoke.

## Counterexample 2: import closure is not class-iii free

The standalone `lean/refine/P0EnvAudit.lean` loads both R33 top modules and records the actual
object import graph in `r33-import-graph.tsv` (7,457 modules, 35,562 edges).
Intersection with the existing `W/lean-src/headline-iii.txt` classifier,
SHA-256 `8bc8c737f706ffaef2164dd9e25c01adab0bb341da4853264d5c4f9d79830616`,
is the following 21-module counterexample:

```text
OraclePortAcceptedContextC6
OraclePortCheckpoint
OraclePortCheckpointAbiC5
OraclePortCheckpointOracleC5
OraclePortCheckpointPreparedC5
OraclePortCheckpointResumeC5
OraclePortCheckpointSlicesC5
OraclePortCheckpointStateC3
OraclePortFrozen2Checkpoint
OraclePortSixSlotBudgetC3
QvStage1Count
QvStage2Count
R16DecisionCheckpoint
R16DecisionQueryModel
R19BudgetOriginalReads
R1FinalSoundnessNumeric
R1VerifierCallBudget
R9PoolCheckpointCodec
R9PoolSavedTenModel
SharedBinaryRecordGrammar
WireBindingRecordCodec
```

The earlier R33-PHASE2D.md, lines 680 onward, expressly recorded these 21
**imports** while its independent constant walk reached zero class-iii proof
dependencies. The new 4.36 run reproduces that distinction; its complete output:

```text
model_bound: 1035 project modules, 12327 project constants, 4062 library constants at the boundary, class iii modules reached: 0 []
model_bound: uses AspisFuture.StageD.perKind_margin: false
model_per_query: 1039 project modules, 12461 project constants, 4072 library constants at the boundary, class iii modules reached: 0 []
model_per_query: uses AspisFuture.StageD.perKind_margin: false
final_decoding40: 438 project modules, 3701 project constants, 1208 library constants at the boundary, class iii modules reached: 0 []
final_decoding40: uses AspisFuture.StageD.perKind_margin: false
both: 1039 project modules, 12462 project constants, 4072 library constants at the boundary, class iii modules reached: 0 []
both: uses AspisFuture.StageD.perKind_margin: false
import closure: 7456 modules, 1695 project modules, class iii imported: 21 [QvStage1Count, QvStage2Count, R1FinalSoundnessNumeric, WireBindingRecordCodec, SharedBinaryRecordGrammar, R1VerifierCallBudget, R19BudgetOriginalReads, R16DecisionCheckpoint, R16DecisionQueryModel, OraclePortSixSlotBudgetC3, R9PoolCheckpointCodec, R9PoolSavedTenModel, OraclePortCheckpoint, OraclePortCheckpointStateC3, OraclePortCheckpointAbiC5, OraclePortCheckpointSlicesC5, OraclePortCheckpointResumeC5, OraclePortCheckpointPreparedC5, OraclePortCheckpointOracleC5, OraclePortAcceptedContextC6, OraclePortFrozen2Checkpoint]

```

Thus the literal task-3 assertion about imports is false; it has not been
silently replaced by the weaker constant-dependency result. No imported module
was rewritten to alter the classifier or hide a dependency. A next deliverable
would identify and review import-only pruning in a separate overlay, preserving
all declarations/statements, then rerun the affected closure. It is not completed
here. The constant walk above audits the two bound proofs and final_decoding40;
it does not claim a class-iii constant audit of every R33-NV theorem.

## Port and exact diff

All 49 requested modules compiled once, smallest dependency first. There were
no proof or import port patches. The sole copied diagnostic change prevents
its `#eval` writing outside this lane; it contains no theorem declaration and
changes neither a theorem statement nor proof. Its original is retained in
`W/p0/env/quarantine/AspisR33ConstantWalk.original.lean`. Exact diff:

```diff
--- lean/AspisR33ConstantWalk.lean
+++ lean/refine/r33-436/AspisR33ConstantWalk.lean
@@ -15,7 +15,7 @@

 #eval show CommandElabM Unit from do
   let env ← getEnv
-  let dir := "/home/dombarker/project-offloads/future-version-20261111/r33/"
+  let dir := "/home/dombarker/project-offloads/future-version-20261111/p0/env/"
   let txt ← IO.FS.readFile "/home/dombarker/project-offloads/future-version-20261111/lean-src/headline-iii.txt"
   let iii : Std.HashSet String := txt.splitOn "\n" |>.filter (· ≠ "") |>.foldl (·.insert ·) {}
   let libs : List String := ["Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
```

Every other host R33 source hash was compared with the worktree source at the
recorded base; all 48 match byte for byte. Consequently all theorem statements
and proofs, not just printed pretty forms, match. The measurement relocation
was compiled on 4.36 only; no old-toolchain replay was needed or run for this
path-only change. The historical 4.32 proofs are reused evidence, not a new run.

## Audited theorem statements and assumptions

The following full statements are the existing model statements, reproduced
verbatim through the `:=` boundary. Source references are relative to
`docs/research/future-version/lean/`. The original files' opens and namespaces
supply notation (including EW, Bytes, State, Rounds, eval and the probability
operators). No new theorem is asserted by this record or the smoke module.
The general decoder, prover, stored bytes, oracle, public statement and proof
are universally quantified model parameters, not evidence of Rust refinement.

For failure_bound40P_model the only premise is the displayed global prover-query
bound hq; failure_le_per_query_model additionally has Q ≤ 2^150. These are
existing budget preconditions, unchanged. No canonical-field invariant,
external runtime contract, decoder correctness, PlatformWord64, accepted-run
witness, or source-refinement premise has been introduced or discharged.
The model interfaces and their nested definitions are those of the pinned
source-base R33 records, unchanged.

The correspondence claims below are pointwise model equalities and conditional
acceptance implications. Their hypotheses are exactly the displayed shape,
decoding, or acceptance premises. In particular the honest-shape premises do
not follow from this port; they are preconditions of the existing model lemmas.
An H-dependent effective proof is not an executable query-free prover reduction.
No probability-law transport, model non-vacuity, campaign accounting, emitted
execution refinement or composed security result is established here.

`AspisR33FailureBoundModel.lean:23` — `failure_bound40P_model`. Model probability bound; no implementation connection.

```lean
theorem failure_bound40P_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q : ℚ) * capMax + verifierCharge40) + 1/(2:ℚ)^126 + 1/(2:ℚ)^454
```

`AspisR33FailureBoundModel.lean:31` — `failure_le_per_query_model`. Model probability bound; no implementation connection.

```lean
theorem failure_le_per_query_model (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q) :
    lazyMean (AspisR33.exp D P) emptyTable failureMass +
        QueryScanModelFailure.failureProbability (2^18) ≤
      ((Q : ℚ) + 1) / 2^100
```

`AspisR33Correspondence.lean:19` — `effectiveProof_eq`. Local model correspondence; no emitted-source connection.

```lean
theorem effectiveProof_eq (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (h : pf 33 = derived33 stored (transcriptR33 (pr D) stored H pub pf 33)) :
    effectiveProof D stored H pub pf = pf
```

`AspisR33Correspondence.lean:52` — `claims_canonical`. Local model correspondence; no emitted-source connection.

```lean
theorem claims_canonical (a b x y : EW)
    (h : decodePairS (claimsMessage a b) = some (x, y)) :
    claimsMessage a b = claimsMessage x y
```

`AspisR33Correspondence.lean:152` — `run_agreement`. Local model correspondence; no emitted-source connection.

```lean
theorem run_agreement (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (shape : pf 33 = derived33 stored (transcriptR33 (pr D) stored H pub pf 33)) :
    eval H (Decision.verifier D stored (dV_aspisR33 stored) pub pf) =
      eval H (AspisRec40.Decision.verifier D (dV_aspis stored) pub pf)
```

`AspisR33Correspondence.lean:29` — `execution_agreement`. Local model correspondence; no emitted-source connection.

```lean
theorem execution_agreement (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (h : pf 33 = derived33 stored (transcriptR33 (pr D) stored H pub pf 33)) :
    (∀ n, transcriptR33 (pr D) stored H pub pf n =
      (AspisRows40.Protocol.protocol D).transcript H pub pf n) ∧
    (∀ i, chainR33 (pr D) stored H pub pf i =
      (AspisRows40.Protocol.protocol D).chain H pub pf i)
```

`AspisR33Correspondence.lean:41` — `verifier_effective`. Local model correspondence; no emitted-source connection.

```lean
theorem verifier_effective (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (d : OracleDecisionFeasibilityCore.Decision) :
    eval H (Decision.verifier D stored d pub pf) =
      eval H (AspisRec40.Decision.verifier D d pub (effectiveProof D stored H pub pf))
```

`AspisR33Correspondence.lean:60` — `derived_canonical`. Local model correspondence; no emitted-source connection.

```lean
theorem derived_canonical (stored : Bytes) (P : LiteralTranscript.Prefix) (x y : EW)
    (h : decodePairS (derived33 stored P) = some (x, y)) :
    derived33 stored P = claimsMessage x y
```

`AspisR33Correspondence.lean:75` — `finalPart_iff`. Local model correspondence; no emitted-source connection.

```lean
theorem finalPart_iff (rs : Rounds) (data : MatchingSupport.Data EW)
    (q : Fin 22 → Fin 262144) (rho : KQ)
    (shape : ∀ m c, rs[33]? = some (m, c) → ∃ a b, m = claimsMessage a b) :
    FinalPartR33 rs data q rho ↔ FinalPart rs data q rho
```

`AspisR33Correspondence.lean:88` — `verify_iff`. Local model correspondence; no emitted-source connection.

```lean
theorem verify_iff (rs : Rounds) (i : SourceInputs)
    (shape : ∀ m c, rs[33]? = some (m, c) → ∃ a b, m = claimsMessage a b) :
    verifySR33 rs i = verifyS rs i
```

`AspisR33Correspondence.lean:97` — `typed_row33`. Local model correspondence; no emitted-source connection.

```lean
theorem typed_row33 (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (p : Parsed) (q : Fin 22 → Fin 262144) :
    ∀ m c, (typedRows p q (LiteralTranscript.erasePrefix
      (transcriptR33 (pr D) stored H pub pf 40)))[33]? = some (m, c) →
      ∃ a b, m = claimsMessage a b
```

`AspisR33Correspondence.lean:117` — `decision_eq`. Local model correspondence; no emitted-source connection.

```lean
theorem decision_eq (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (m : RawCutTranscriptRun.ErasedMessage) :
    dV_aspisR33 stored (LiteralTranscript.erasePrefix
      (transcriptR33 (pr D) stored H pub pf 40)) m =
    dV_aspis stored (LiteralTranscript.erasePrefix
      (transcriptR33 (pr D) stored H pub pf 40)) m
```

`AspisR33Correspondence.lean:140` — `run_effective`. Local model correspondence; no emitted-source connection.

```lean
theorem run_effective (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    eval H (Decision.verifier D stored (dV_aspisR33 stored) pub pf) =
      eval H (AspisRec40.Decision.verifier D (dV_aspis stored) pub
        (effectiveProof D stored H pub pf))
```

`AspisR33Correspondence.lean:160` — `old_accepts_new`. Local model correspondence; no emitted-source connection.

```lean
theorem old_accepts_new (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (shape : pf 33 = derived33 stored (transcriptR33 (pr D) stored H pub pf 33))
    (accepted : (eval H (AspisRec40.Decision.verifier D (dV_aspis stored) pub pf)).2 = true) :
    (eval H (Decision.verifier D stored (dV_aspisR33 stored) pub pf)).2 = true
```

`AspisR33Correspondence.lean:169` — `new_accepts_old`. Local model correspondence; no emitted-source connection.

```lean
theorem new_accepts_old (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (accepted : (eval H (Decision.verifier D stored (dV_aspisR33 stored) pub pf)).2 = true) :
    (eval H (AspisRec40.Decision.verifier D (dV_aspis stored) pub
      (effectiveProof D stored H pub pf))).2 = true
```

`AspisR33Correspondence.lean:180` — `prover_accepted_iff`. Local model correspondence; no emitted-source connection.

```lean
theorem prover_accepted_iff (D : LiteralByteProtocol.Decoder)
    (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) :
    let i
```

Standalone top audit, verbatim:

```text
'AspisR33.FailureBoundModel.failure_bound40P_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FailureBoundModel.failure_le_per_query_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.effectiveProof_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.claims_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.run_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.execution_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.verifier_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.derived_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.finalPart_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.typed_row33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.decision_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.run_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.old_accepts_new' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.new_accepts_old' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.prover_accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
R33 closure modules 7457 edges 35562

```

## Compile evidence

All 51 launches used the same source revision and candidate LEAN_PATH above.
For each row M / attempt A, the exact command is the following, with those
literal row values substituted:

```sh
FV_CAP_G=8 LEAN_PATH="$(cat "$W/p0/env/lean_path.txt")" \
  bash "$W/fv_slot.sh" "$A" 900 \
  /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean \
  -j1 -M7000 -DElab.async=false -R "$W/p0/env/src" \
  -o "$W/p0/env/objs/$M.olean" "$W/p0/env/src/$M.lean"
```

The driver checks `test -e "$W/p0/HOLD"` before **each** launch and waits 180 s
while present; no HOLD was observed. Each compile has its own unique fv_slot
scope, and this lane ran at most one scope at a time. Limits in every receipt:
MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0, TasksMax=256.
All timed commands report swaps=0; all cgroup oom/oom_kill counters are zero.
The admission/aggregate reservation snapshots are in each receipt's
`admission.log`; fv_slot enforced its current aggregate-memory/load policy.
No scope approached the 24 GiB review point or ten minutes without a target.
No memory-killed job, enlarged-cap retry, package build, generated-certificate
replay, or unchanged full regression occurred.

The supplied exact native toolchain invocation is used rather than resolving
`lake env lean` through a possibly different local project. No local Lean
compile was run. Every row's target is the named single module. Wall is the
timed command (not queue delay); RSS is GNU time kB, scope peak is bytes.
The final column is the number of emitted `#print axioms` lines; their verbatim
output is below. Zero means no such command ran in that module, not an axiom-free
claim. Every row has swaps=0, including the failed import.

| Target M | Attempt A | Source SHA-256 | Exit | Wall | Peak RSS kB | Scope peak bytes | Axiom lines |
|---|---|---|---:|---|---:|---:|---:|
| AspisR33Claims | `P0-ENV-AspisR33Claims-1794802861224864956` | `cc1daa52aa2a7ad079168c1508a88b98db33c5f6594028b3141da1e0b3ccb31c` | 0 | 0:04.63 | 4317296 | 765906944 | 3 |
| AspisR33Reader | `P0-ENV-AspisR33Reader-1794802866075675694` | `a62c7a155edb2a4896854f79fa01e1c06b7105d4bbdc9a7661bf1651990137f7` | 0 | 0:10.28 | 4335344 | 379916288 | 16 |
| AspisR33Protocol | `P0-ENV-AspisR33Protocol-1794802876526591574` | `e657bc5a703e370180fa323e98e3362eee883a4692d83a86081386721f3ac315` | 0 | 0:05.62 | 4341516 | 379285504 | 20 |
| AspisR33Decision | `P0-ENV-AspisR33Decision-1794802882285412519` | `6346aedda91b11efac7ef50234a61202deb1ad1d3112cc0b25e4462b47e4a967` | 0 | 0:07.96 | 4348656 | 378466304 | 4 |
| AspisR33Checks | `P0-ENV-AspisR33Checks-1794802890400877049` | `2b68bb41f3be0d50586933209b4006144552d3c0f229e33a534efa7b6409ba08` | 0 | 0:26.51 | 4359664 | 386502656 | 10 |
| AspisR33Execution | `P0-ENV-AspisR33Execution-1794802917051979917` | `0d85b49287656a79b408d155ecf6b94379443216621b1b012d678815fd268837` | 0 | 0:04.36 | 4337444 | 367955968 | 11 |
| AspisR33Experiment | `P0-ENV-AspisR33Experiment-1794802921565016160` | `47b78ca8d2d34707956fe5911d62adc40225c2e3d95903c74e6a1cbcd1fa9f27` | 0 | 0:06.09 | 4340892 | 364945408 | 11 |
| AspisR33Run | `P0-ENV-AspisR33Run-1794802927799744809` | `2d5a5bb1cc3092aaac4cc16e7a0265051adbc2e1a0fae158479363389375d0bc` | 0 | 0:05.46 | 4362548 | 380608512 | 12 |
| AspisR33CheckedAcceptance | `P0-ENV-AspisR33CheckedAcceptance-1794802933407727112` | `d28945713926637ce57bf5df09d898d9255248398025b5e775033685e7dd9096` | 0 | 0:05.63 | 4354692 | 375533568 | 15 |
| AspisR33IgnoredSlot | `P0-ENV-AspisR33IgnoredSlot-1794802939254590329` | `23e368460050f41d3040bf2f4699903eba7ad12f3fb689af00adb5caf3ced32f` | 0 | 0:06.44 | 4350592 | 372609024 | 9 |
| AspisR33Acceptance | `P0-ENV-AspisR33Acceptance-1794802945836127834` | `89902b1291a7e2c19da2d7d00aa5a4f5f45ed051383dda2083317359529de141` | 0 | 0:04.09 | 4351580 | 377421824 | 1 |
| AspisR33Effective | `P0-ENV-AspisR33Effective-1794802950073237343` | `f42f9a70a6a28759435246130dd28c4cd77d563064bd2ab61626423ca31b303f` | 0 | 0:05.68 | 4345796 | 369512448 | 6 |
| AspisR33AcceptanceLinkR40 | `P0-ENV-AspisR33AcceptanceLinkR40-1794802955900813259` | `611ced92df2903ff8bd1c4ae10e895d28cf7db7ebdd552c04dd2f1d6ce1e0d0f` | 0 | 0:04.20 | 4344156 | 371441664 | 2 |
| AspisR33RowStarts40 | `P0-ENV-AspisR33RowStarts40-1794802960243901070` | `73497a001111a36a6be001caf026e2ac0c08f9e7dbe5b8beab115c161008df85` | 0 | 0:02.94 | 4348340 | 374812672 | 3 |
| AspisR33FinalShape | `P0-ENV-AspisR33FinalShape-1794802963368814444` | `54d5233c4760f14600f76a4419b3a8e380069b905e1a1acae8bd74fe729e2ce1` | 0 | 0:03.56 | 4357172 | 377151488 | 6 |
| AspisR33FinalLiteral | `P0-ENV-AspisR33FinalLiteral-1794802967105809781` | `3cfe4a1edaa11b77e43d594fe249e58adeb5593b285834033bd422e6e9e84b0f` | 0 | 0:03.19 | 4364320 | 372072448 | 3 |
| AspisR33FinalLegacy | `P0-ENV-AspisR33FinalLegacy-1794802970445639408` | `5587e860029cf0548e15ce302fbe4914437936512fcac9b97ae65949066ccca0` | 0 | 0:03.26 | 4360344 | 369909760 | 7 |
| AspisR33FinalBridgeStatement | `P0-ENV-AspisR33FinalBridgeStatement-1794802973839961089` | `50712fb1a1b73aea4cf3e4f6014797e95c003262629ef30e1b84de1adc5afc37` | 0 | 0:03.27 | 4360664 | 369766400 | 0 |
| AspisR33FinalRun | `P0-ENV-AspisR33FinalRun-1794802977262008258` | `b88fcfc7f6e9560a48de1103f1323df419c5873a0ae1a7dcb2ee0adc20334df9` | 0 | 0:05.01 | 4365980 | 374095872 | 3 |
| AspisR33ChargePrefix | `P0-ENV-AspisR33ChargePrefix-1794802982419916269` | `a85520ffe823419b5bd439ac5474b52ec059a7c3d12749d2080499bb30f89332` | 0 | 0:04.39 | 4368464 | 376504320 | 4 |
| AspisR33ChargedWeight40 | `P0-ENV-AspisR33ChargedWeight40-1794802986953598149` | `c14967be1706f41264736ba756b83cb7bfcb13c0322a7190ec1d055490c162b7` | 0 | 0:04.04 | 4367812 | 374194176 | 1 |
| AspisR33ChargeHitMass | `P0-ENV-AspisR33ChargeHitMass-1794802991135386825` | `dcb72470d8b5cec9531353b4f2c02756788e99b764ceacbfb5f82f6862b78ebb` | 0 | 0:03.84 | 4363864 | 369082368 | 4 |
| AspisR33FinalBefore | `P0-ENV-AspisR33FinalBefore-1794802995156594748` | `2a8071d23a063fdac627a31636ed804bb560a870109c0009f7c1a6e23badf78f` | 0 | 0:03.94 | 4361132 | 370302976 | 1 |
| AspisR33FinalAddr | `P0-ENV-AspisR33FinalAddr-1794802999247624281` | `a267bfe5045e5ff894aa543791d6338c60200c570b0ecc41ef761ec581037ee8` | 0 | 0:04.39 | 4363320 | 372117504 | 1 |
| AspisR33FinalBridge | `P0-ENV-AspisR33FinalBridge-1794803003810098700` | `9ded9c89b053d817b41b014a31de298714b58f83e3de329ac727c0f621edb418` | 0 | 0:03.75 | 4366660 | 372326400 | 2 |
| AspisR33FirstReadPrefix | `P0-ENV-AspisR33FirstReadPrefix-1794803007718584657` | `10a7dad306f60282636b5576da8ee0cffefda61ee2f4b1d777bdb37db08ed86b` | 0 | 0:03.73 | 4364236 | 369975296 | 1 |
| AspisR33WordRun | `P0-ENV-AspisR33WordRun-1794803011602397863` | `981871d1da4e79dc85bda30b4e5a48bd52f116efb14ea4ad2446ad24a673191d` | 0 | 0:03.56 | 4375884 | 381657088 | 8 |
| AspisR33FinalWords | `P0-ENV-AspisR33FinalWords-1794803015311372845` | `36a68e9b9395066676a222a6dad3d698529be21660e605f4675e2e0b286e307f` | 0 | 0:03.76 | 4394040 | 388382720 | 4 |
| AspisR33WordStability | `P0-ENV-AspisR33WordStability-1794803019223361146` | `4139de263b31b910d60548072458a37c7e000dd469c5da46fab25ab9d7cd726b` | 0 | 0:03.11 | 4376496 | 376025088 | 4 |
| AspisR33FinalDecoding | `P0-ENV-AspisR33FinalDecoding-1794803022484872926` | `ccc3e25dea8de29b228d05ab640cca3ff573694b49db2d511ae7509e0597c2de` | 0 | 0:03.42 | 4377980 | 377180160 | 5 |
| AspisR33ChargedFinalDecoding | `P0-ENV-AspisR33ChargedFinalDecoding-1794803026064303191` | `09828f157eac7bb6f0ea7dad897c0f75268bda57f7c35ac6dce65a491f343d70` | 0 | 0:02.83 | 4379688 | 376659968 | 2 |
| AspisR33ChargedHitMass40 | `P0-ENV-AspisR33ChargedHitMass40-1794803029069139879` | `8d8acec3a2f20b2ee7cd194b7bbe263ecfa17ed189ad7dddf78c0aa1c38f7b31` | 0 | 0:03.44 | 4366456 | 372834304 | 1 |
| AspisR33CleanRun | `P0-ENV-AspisR33CleanRun-1794803032676112288` | `f59bd16a4755401c28e4d358f09bdfca8f23ef387aec20170a0ddfa28772ae16` | 0 | 0:04.69 | 4387364 | 387354624 | 6 |
| AspisR33CleanFactsCore | `P0-ENV-AspisR33CleanFactsCore-1794803037512304601` | `283907f6530f11c7064d5363ca82a41262e2935e39f69450966faf850eaaa0ef` | 0 | 0:03.43 | 4380416 | 376184832 | 6 |
| AspisR33CleanTagVerifier | `P0-ENV-AspisR33CleanTagVerifier-1794803041091617041` | `6af05f4c51e6ae8be4285d5f8f51ed08ee12e5bfdcefc169daf10f21c391c42e` | 0 | 0:04.09 | 4373832 | 370135040 | 3 |
| AspisR33CleanTag | `P0-ENV-AspisR33CleanTag-1794803045325580109` | `92847930028c260a6c08477ef14c2dbf82ed6c778e3f0f3b6aeb9049869aed5d` | 0 | 0:02.81 | 4376224 | 372658176 | 1 |
| AspisR33CleanWords | `P0-ENV-AspisR33CleanWords-1794803048270974213` | `ef622faa12f2a95cf5d2ee26207125a3fa3b7bdb02b37fe53d92ea561dad39a1` | 0 | 0:02.72 | 4380500 | 374550528 | 2 |
| AspisR33CleanFacts | `P0-ENV-AspisR33CleanFacts-1794803051153207815` | `9743ac8f8d3acbaa33c3ec601a3583f8293087f3cf31e3a92e4c829387ebf394` | 0 | 0:03.77 | 4362328 | 364908544 | 0 |
| AspisR33FailureBound | `P0-ENV-AspisR33FailureBound-1794803055157046426` | `17ba41e06f1d1dec13ae2ade5144502b43baa5af969a4bd5b2d88abc3828315f` | 0 | 0:02.56 | 4380516 | 376872960 | 5 |
| AspisR33CleanJoin | `P0-ENV-AspisR33CleanJoin-1794803057860156052` | `f577b5561326f656de8ec404dd4df7f2a07dbc450975b88bef767f868356d045` | 0 | 0:06.56 | 4378868 | 374509568 | 5 |
| AspisR33FailureBoundJoined | `P0-ENV-AspisR33FailureBoundJoined-1794803064606999294` | `ff632bdf1215b12665a6e4244e08b50152dd6beb4857a132596764441991e94a` | 0 | 0:03.57 | 4374620 | 370642944 | 1 |
| AspisR33NumericBound | `P0-ENV-AspisR33NumericBound-1794803068336852218` | `034f104f68a6317638b9bc47eb6085c911ce40834cf48baa843bff8e9c0b19d6` | 0 | 0:03.33 | 4374988 | 371511296 | 1 |
| AspisR33FailureBoundModel | `P0-ENV-AspisR33FailureBoundModel-1794803071818727034` | `6dbcc4f58e2327cfc61aa5b48a847f7a28cb1d0718c3ceb782cf72368f264dcf` | 0 | 0:02.94 | 4374624 | 370106368 | 0 |
| AspisR33ConstantWalk | `P0-ENV-AspisR33ConstantWalk-1794803074950106952` | `ad6e7b256b15e355b2598ac4d4221526cf430df8b19f7ef68783fb9bb3fbde25` | 0 | 0:17.79 | 4440088 | 420855808 | 0 |
| AspisR33Correspondence | `P0-ENV-AspisR33Correspondence-1794803092898145496` | `7dab8c86680d708782e23c98abee60178abc3d94bd0650e37a467b2267874bfd` | 0 | 0:07.75 | 4373496 | 384593920 | 14 |
| AspisR33Phase2BAudit | `P0-ENV-AspisR33Phase2BAudit-1794803100829366266` | `04d4f10d2ed5b99207c37bf8bb9b311e815d3a3b59b1d60f9e782ec6ecdad7af` | 0 | 0:04.47 | 4361044 | 375681024 | 135 |
| AspisR33Phase2CAudit | `P0-ENV-AspisR33Phase2CAudit-1794803105500903134` | `b0c037e7ce610b33b733bcf3b6d15f7e10acf5be37fee3a360763ba868f00d26` | 0 | 0:03.40 | 4367792 | 370561024 | 69 |
| AspisR33Phase2DAudit | `P0-ENV-AspisR33Phase2DAudit-1794803109049532210` | `c243e81646785cb50fedad4c3a1e67be2efb926779bb82920444057ef1701cc8` | 0 | 0:03.75 | 4372656 | 372490240 | 2 |
| AspisR33Phase2DPrefixAudit | `P0-ENV-AspisR33Phase2DPrefixAudit-1794803112969035231` | `0d257d500acc3fa1182f53de7741f9defb48305e6dea2cd9debc781a4dc87f1c` | 0 | 0:02.99 | 4371232 | 371470336 | 22 |
| P0EnvAudit | `P0-ENV-P0EnvAudit-1794803119186155030` | `13186834110a82aa03b5d8cee34255e96c929fd9bf07901fe612630f127056bf` | 0 | 0:03.50 | 4395532 | 388505600 | 16 |
| AspisRefineEnv | `P0-ENV-AspisRefineEnv-1794803122830213902` | `e065cd7f1a57f704964e5e4fbad455fc56cd79ee701a0422c52f580c8b0baa76` | 1 | 0:01.80 | 2557596 | 239599616 | 0 |

Full receipt archive on host: `W/p0/env/evidence.json`, containing every
row's argv, stdout, stderr, exit, admission, limits, timing, scope wall,
cgroup peak and memory events. Its SHA-256 is
`adf324f48d35c39ed2d04be34127dcd73e75152bf905296ba95c7e903b467f50`.
The authoritative fv_slot originals remain in `W/receipts/<attempt>/`.
`compiled-sources.sha256` pins the sources actually compiled; `sources.sha256`
is the initial staging snapshot, before diagnostic relocation.

<details>
<summary>All per-module #print axioms output</summary>

`AspisR33Claims`:

```text
'AspisR33.claimsPayload_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.claimsMessage_payload' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.decodePairS_claimsMessage' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Reader`:

```text
'AspisR33.parseReachedS_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.parsePrefix33S_of_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_success' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.take33_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_take33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_erasure' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.derived33_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_typed_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.typedRows_queries' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.typedRows_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.typedRows_input_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33Bytes_failure_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Protocol`:

```text
'AspisR33.message_off33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.chain_first33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_eval_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.sampler_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_take' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.read33_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.fallback_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.decision_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Decision`:

```text
'AspisR33.verifySR33_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.accepted_detailsSR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.decision_budgetSR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalPartR33.toOld' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Checks`:

```text
'AspisR33.Checks.ofTypedS' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.firstBatch_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.finalPart_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.transport_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.transportS' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.toAspisChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.typedRows_take' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.accepted_checks_aspis' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.admitted_aspis' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.accepted_guardS' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Execution`:

```text
'AspisR33.Decision.eval_compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.compiled_experiment_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Compiler.eval_compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.verifier_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.rows_terminal_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.verifier_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.verifier_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Experiment`:

```text
'AspisR33.HitMass.original_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.compiled_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.projected_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.verifier_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.recorded_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.first_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_issued' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.original_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.projected_first_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.fallback_rejectsR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.accepted_derived33' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Run`:

```text
'AspisR33.Run.reached_take33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.accepted40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.decision_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.slots_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.distinct_bound40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.chain_reads40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.transcript_eq_of_chains' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.frame_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.frame_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.targets40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.maps_eq_builder40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.accepted_checks40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33CheckedAcceptance`:

```text
'AspisR33.Checked.original_view40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.recorded_view40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.original_fixed40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.annotated_fixed40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.fibre_checks40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.verifier_enrich40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.recorded_eval40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.canonical_valid40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.rows_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.ok_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.rows_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.output_statement40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.accepted_checks_canon40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.original_clean40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.checked_acceptance40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33IgnoredSlot`:

```text
'AspisR33.exp_replaceSlot33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.exp_replaceSlot33_extractor' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.builder_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.extractor_words_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.extractor_input_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.original_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.recorded_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.exp_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.exp_extractor_input_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Acceptance`:

```text
'AspisR33.accepted_run_pair33' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Effective`:

```text
'AspisR33.effectiveProof_off33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.effectiveMessage_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.chain_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.starts_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33AcceptanceLinkR40`:

```text
'AspisR33.AcceptanceLink.transcript_take33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.AcceptanceLink.aspis_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33RowStarts40`:

```text
'AspisR33.RowStarts40.row_weight40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.RowStarts40.rows_weight40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.RowStarts40.verifier_weight40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FinalShape`:

```text
'AspisR33.FinalShape.derived_payload' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.entry_message' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.entry_message_off33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.latePayload_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.latePayload_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.effective_latePayload' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FinalLiteral`:

```text
'AspisR33.FinalLiteral.lateLiteral_of_canon' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLiteral.lateLiteral_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLiteral.effective_lateLiteral' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FinalLegacy`:

```text
'AspisR33.FinalLegacy.effective_valid40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.message_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.erased_transcript_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.chain_eval_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.chain_firstCell_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.restricted_trace_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.actual_prefix40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FinalRun`:

```text
'AspisR33.FinalRun.restricted_trace_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalRun.original_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalRun.exp_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33ChargePrefix`:

```text
'AspisR33.ChargePrefix.base_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.charged_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.base_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.starts' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33ChargedWeight40`:

```text
'AspisR33.ChargedWeight40.charged_weight40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33ChargeHitMass`:

```text
'AspisR33.HitMass.chronological_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.recovered_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.hit_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.mass_of_recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FinalBefore`:

```text
'AspisR33.FinalBefore.run_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FinalAddr`:

```text
'AspisR33.FinalAddr.decodes_and_follows' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FinalBridge`:

```text
'AspisR33.FinalBridge.rawTrace_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalBridge.decodes_and_follows40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FirstReadPrefix`:

```text
'AspisR33.FirstReadPrefix.prover_decodes_and_follows40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33WordRun`:

```text
'AspisR33.WordRun.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.consistent40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.early_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.early_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.split' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.verifier_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.frame_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.frameFromView_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FinalWords`:

```text
'AspisR33.FinalWords.advance_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalWords.adjacent40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalWords.frames_before' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalWords.constructed_components40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33WordStability`:

```text
'AspisR33.WordStability.prover_decodes_and_follows40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordStability.frame_extended' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordStability.words_extended' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordStability.original_words' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FinalDecoding`:

```text
'AspisR33.FinalDecoding.message_enriched' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalDecoding.chain_enriched' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalDecoding.exp_output' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalDecoding.FinalDecodes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalDecoding.final_decodes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33ChargedFinalDecoding`:

```text
'AspisR33.ChargedFinalDecoding.base_words' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargedFinalDecoding.final_decodes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33ChargedHitMass40`:

```text
'AspisR33.ChargedHitMass40.restricted_union_bound_weighted40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33CleanRun`:

```text
'AspisR33.CleanRun.base_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanRun.words_base_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanRun.charged_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanRun.decodes_r1rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanRun.decodes40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanRun.hit_in_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33CleanFactsCore`:

```text
'AspisR33.CleanFacts.full_view' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanFacts.accepts_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanFacts.same_transcript' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanFacts.accepted_checks40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanFacts.format_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanFacts.format_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33CleanTagVerifier`:

```text
'AspisR33.CleanFacts.erased_transcript_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanFacts.decision_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanFacts.verifier_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33CleanTag`:

```text
'AspisR33.CleanFacts.accepted_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33CleanWords`:

```text
'AspisR33.CleanFacts.words_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanFacts.word_alignment40' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FailureBound`:

```text
'AspisR33.FailureBound.clean_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FailureBound.clean40_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FailureBound.clean40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FailureBound.failure_bound40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FailureBound.failure_bound40P' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33CleanJoin`:

```text
'AspisR33.CleanJoin.accepted_checks40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanJoin.word_alignment40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanJoin.hit_in_prefix40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanJoin.no_third_route' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.CleanJoin.read_owners' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33FailureBoundJoined`:

```text
'AspisR33.FailureBound.Joined.failure_bound40P_of_final' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33NumericBound`:

```text
'AspisR33.Numeric.Bound.failure_le_per_query' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Correspondence`:

```text
'AspisR33.Correspondence.effectiveProof_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.claims_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.run_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.execution_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.verifier_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.derived_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.finalPart_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.typed_row33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.decision_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.run_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.old_accepts_new' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.new_accepts_old' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.prover_accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Phase2BAudit`:

```text
'AspisR33.FinalPartR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifySR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifySR33_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.arithmeticSR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.dV_aspisR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.accepted_detailsSR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.decision_budgetSR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.decision_budget_r1R33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalPartR33.toOld' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.AspisChecksR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.SelChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.ofTypedS' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.f_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.p0_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.p1_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.alpha0_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.alpha1_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.Y_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.c0_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.gamma_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.kappa_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.F_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.F0_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.observe_second' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.bnd_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.fin_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.values_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.firstBatch_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.firstBatch_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.finalPart_ww' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.late_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.transport_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.transportS' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.toAspisChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.typedRows_take' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.accepted_checks_aspis' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.admitS' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.admitted_aspis' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checks.accepted_guardS' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.pr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.enrich_derived' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.message_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Starts.verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.program_bind_assoc' depends on axioms: [Quot.sound]
'AspisR33.Decision.verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.verifier_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.rows_terminal_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.verifier_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.verifier_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.original' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.annotated' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.eval_compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Decision.compiled_experiment_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Compiler.compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Compiler.eval_compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.original' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.compiled' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.annotated' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.projected' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.original_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.compiled_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.projected_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.verifier_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.recorded_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.first_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_issued' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.original_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.projected_first_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.fallback_rejectsR33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.accepted_derived33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.input' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.reached40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.terminal40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.run40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.reached_take33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.accepted40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.decision_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.slots_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.consistent40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.distinct_bound40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.chain_reads40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.transcript_eq_of_chains' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.view_run40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.frame_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.firstCell_mem40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.frame_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.frames40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.targets40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.maps_eq_builder40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Run.accepted_checks40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.output40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.rows40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.verifier_enrich40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.recorded_eval40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.original_view40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.recorded_view40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.original_fixed40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.annotated_fixed40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.message_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.canonical_valid40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.restore_canon_late' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.rows_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.ok_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.rows_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.output_statement40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.accepted_checks_canon40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.CheckedAcceptanceC4_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.original_clean40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.checked_acceptance40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.compiledRows40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.CheckedAcceptance40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Checked.fibre_checks40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.SameInput33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.SameView33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.r1_chain_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.builder_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.extractor_words_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.extractor_input_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.verifier_input_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.original_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.recorded_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.exp_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.exp_extractor_input_ignore33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.replaceSlot33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.exp_replaceSlot33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.exp_replaceSlot33_extractor' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.accepted_run_pair33' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Phase2CAudit`:

```text
'AspisR33.effectiveMessage' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.effectiveProof' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.effectiveProof_off33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.effectiveMessage_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.transcript_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.chain_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.rows_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.starts_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.LatePayload' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.derived_payload' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.entry_message' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.entry_message_off33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.latePayload_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.latePayload_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalShape.effective_latePayload' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLiteral.LateLiteral' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLiteral.lateLiteral_of_canon' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLiteral.lateLiteral_enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLiteral.effective_lateLiteral' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.Valid40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.effective_valid40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.message_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.erased_transcript_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.chain_eval_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.chain_firstCell_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.restricted_trace_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalLegacy.actual_prefix40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalBridgeStatement.rawTrace40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalBridgeStatement.DecodesAndFollows40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalRun.p' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalRun.hD' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalRun.addressProof' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalRun.trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalRun.restricted_trace_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalRun.proverPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalRun.original_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalRun.exp_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalBefore.run_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalAddr.decodes_and_follows' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalBridge.rawTrace_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalBridge.decodes_and_follows40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FirstReadPrefix.prover_decodes_and_follows40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.Prover' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.project' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.Run33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.Run40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.consistent40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.early_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.early_pub' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.early_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.split' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.verifier_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.frame_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordRun.frameFromView_eq40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalWords.advance_read40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalWords.adjacent40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalWords.frames_before' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalWords.constructed_components40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordStability.extended' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordStability.frame_extended' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordStability.words_extended' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordStability.original_words' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.WordStability.prover_decodes_and_follows40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalDecoding.message_enriched' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalDecoding.chain_enriched' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalDecoding.exp_output' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalDecoding.FinalDecodes' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FinalDecoding.final_decodes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Phase2DAudit`:

```text
'AspisR33.FailureBoundModel.failure_bound40P_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FailureBoundModel.failure_le_per_query_model' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`AspisR33Phase2DPrefixAudit`:

```text
'AspisR33.RowStarts40.row_weight40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.RowStarts40.rows_weight40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.RowStarts40.verifier_weight40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.prover' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.pureDecision' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.base' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.charged' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.base_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.charged_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.base_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargePrefix.starts' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargedWeight40.charged_weight40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.chronological_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.recovered_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.Classifier' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.prefixHit' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.hit_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.HitMass.mass_of_recovered' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargedHitMass40.restricted_union_bound_weighted40' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargedFinalDecoding.base_words' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.ChargedFinalDecoding.final_decodes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`P0EnvAudit`:

```text
'AspisR33.FailureBoundModel.failure_bound40P_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.FailureBoundModel.failure_le_per_query_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.effectiveProof_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.claims_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.run_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.execution_agreement' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.verifier_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.derived_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.finalPart_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.verify_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.typed_row33' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.decision_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.run_effective' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.old_accepts_new' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.new_accepts_old' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisR33.Correspondence.prover_accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## Downstream command — blocked, not an established environment

There is **no working downstream command importing AspisRefineEnv** in the
current pinned object sets: its own object does not exist. Downstream lanes
must not interpret the candidate LEAN_PATH or check_env.sh as G6 closure.
For reproducibility, the failed smoke can be reproduced by the per-module
command above with M=AspisRefineEnv and a fresh A, only after checking HOLD;
no unchanged rerun was performed here.

After a reviewed collision fix and a successful smoke, the intended consumer
shape is below. It is a proposed command, **not validated and currently fails**
because AspisRefineEnv cannot be imported. D is the consumer's own lane;
the module begins `import AspisRefineEnv`:

```sh
W=/home/dombarker/project-offloads/future-version-20261111
D="$W/p0/abs"
test ! -e "$W/p0/HOLD" || exit 75
bash "$W/p0/env/check_env.sh" || exit 1
FV_CAP_G=8 bash "$W/fv_slot.sh" P0-ABS-refinement-UNIQUE 900 \
  env LEAN_PATH="$D/objs:$(cat "$W/p0/env/lean_path.txt")" \
  /home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean \
  -j1 -M7000 -DElab.async=false -R "$D/src" \
  -o "$D/objs/Refinement.olean" "$D/src/Refinement.lean"
```

## Handoff

Established: dependency paths/toolchain agree; all pinned source checks pass;
49 R33 modules compile; theorem statements/proofs are unchanged; the two model
bounds and 14 R33-NV lemmas retain only the three standard axioms. Zero class-iii
constants are reached by the audited bound proofs, but 21 class-iii modules
remain imported. No assumptions were discharged, added, or changed.

Validation run: 49 per-module ports, one standalone axioms/import audit,
one failed combined smoke, source/object inventories and end hash check.
Validation reused: 1,392 X6 modules, both native emission sets and their common
Aeneas/Mathlib/toolchain objects; historical 4.32 results. No coherent release
or implementation soundness replay is claimed. Lane footprint at completion
before this text: 9.6 MiB; the final text remains far below 3 GiB. No keys,
wallets, Rust, emitted Lean, Aeneas library or foreign processes were modified.

Blockers: 26 duplicate global external declarations prevent the requested joint
import; the requested absence of two-transaction imports is false. Next
concrete deliverables: reviewed shared-external packaging with audited rebuilt
objects, and reviewed import-only pruning with a fresh closure audit. No
refinement theorem was attempted. These findings have not been weakened away.

Status: target not yet established.

## Lead review (zk-11, 16 November 2026)

Accepted as a correct record. Rulings:

1. **Counterexample 2 is a brief error, not a regression.** The brief asked that "the closure imports no two-transaction module". The R33 records never claimed that. R33-PHASE2D (line 680 on) records these 21 imports alongside a constant walk that reaches zero class-iii constants, and this lane reproduces that under 4.36. The release-relevant property is the constant-dependency one. Import pruning is hygiene: it is not required and is deferred. Still owed, and small: the same class-iii constant walk for the 14 R33-NV theorems. It goes to the next environment lane.
2. **Counterexample 1 blocks only the joint verifier-plus-Pool import.** The lead ran the verifier-only smoke `lean/refine/AspisRefineEnvV.lean`, sha256 713aa59f872def8dd1353db158570c1d5f538f9b56a7f7002e611f4f28c1ca0e. It imports AspisX1.Funs, AspisR33FailureBoundModel, AspisR33Correspondence, AspisV8R15.ExactTowerBase and WideTower. Attempt LEAD-envV-1: `lean -j1 -M7000 -DElab.async=false` under fv_slot (8 GiB max, 6 GiB high, swap 0), LEAN_PATH = W/p0/lead/objs then this lane's candidate path. Exit 0; wall 0:03.26; max RSS 4,388,900 kB (cgroup peak 372,924,416 B); memory events all 0. Object sha256 1a2efd60d3a4a37a287c6f5b020244a34ff6d31f0a109b110d3d8df87e4d4948. All six `#check`s print. The bound theorem's statement, as printed, has the same hypotheses and right-hand side as the 4.32 statement in R33-PHASE2D. No theorem was added, so there is no axioms audit for this module. The axioms audit of the R33 tops is this lane's.
3. **Verifier environment of record, for Phase 1** (every verifier-side refinement lane): W/p0/lead/lean_path_verifier.txt, the candidate path with the Pool's native/out removed so that AspisX2 cannot be imported by accident. Each lane puts its own overlay first. The pinned-source check is W/p0/env/check_env.sh. A Pool-side environment is built the same way, without the verifier's native/out.
4. **Joint import.** It is needed only for the payment-level join (plan Phase 3, item 19, adapter plus Pool). The 26 duplicate names are external declarations that both programs emit for the same std/SDK items. They map to the same trust rows in both maps (CoreArraySliceOps, S2TrustedSdkBorrow, SdkTypeModels, RuntimeSha256Value and so on). This lane's proposed resolution is a scripted, gated step in the emission driver: one shared external module, declarations byte-identical otherwise, and a gate that diffs it against both raw templates. It changes the emission packaging, so it goes to zk-73, who owns the driver and the pin rules, as an item for before Phase 3. It is not a reason to edit emitted Lean by hand. Until then, a theorem may relate the two programs only through model-level statements proved in separate environments.

Status: target not yet established.
