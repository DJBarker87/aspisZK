# R33-NV — OLD / NEW acceptance correspondence

Status: target not yet established.

15 November 2026, Stream A / zk-11. Branch `aspis/r33-nonvac-20261115`;
source base `cd932a54f41da7f2f3243a522fd50ed2eac1c610` (the requested
`79034985bba` plus the existing phase-1 scratch-record relocation). This lane
adds one model Lean module; OLD and existing NEW definitions remain unchanged.
The enclosing commit pins the new source; receipts also pin each attempted
source by SHA-256. No push or merge.

## Statements and interpretation

All declarations below are in namespace `AspisR33.Correspondence`, in
[lean/AspisR33Correspondence.lean](lean/AspisR33Correspondence.lean).
Their full quantified statements and proofs are in that file. Write
`T n = transcriptR33 (pr D) stored H pub pf n`,
`E = effectiveProof D stored H pub pf`, and
`shape = (pf 33 = derived33 stored (T 33))`.
No decoder correctness, freshness, query-budget, validity, stored-proof shape,
or acceptance premise is implicit in these abbreviations.

| Declaration | Line | Exact content (notation above) |
|---|---:|---|
| `effectiveProof_eq` | 19 | For every D, stored, H, pub, pf, shape implies E = pf. |
| `execution_agreement` | 29 | Under shape, for every n, T n equals the OLD 40-row protocol transcript on pf at n; for every i, the causal chain sampler equals the OLD chain sampler. In particular, final transcripts and every row trace agree. |
| `verifier_effective` | 41 | For every oracle decision d and every input, the complete causal verifier evaluation with d equals `AspisRec40.Decision.verifier D d pub E` evaluation (trace and Bool). |
| `claims_canonical` | 52 | `decodePairS (claimsMessage a b) = some (x,y)` implies `claimsMessage a b = claimsMessage x y`. |
| `derived_canonical` | 60 | `decodePairS (derived33 stored P) = some (x,y)` implies `derived33 stored P = claimsMessage x y`. |
| `finalPart_iff` | 75 | If every possible row-33 entry message of rs is a claimsMessage, then `FinalPartR33 rs data q rho ↔ FinalPart rs data q rho`. |
| `verify_iff` | 88 | Under the same literal-shape condition on rs, `verifySR33 rs i = verifyS rs i`. |
| `typed_row33` | 97 | For every D, stored, H, pub, pf, p, q, any row-33 entry of `typedRows p q (erasePrefix (T 40))` has message `claimsMessage a b` for some a,b. No acceptance premise. |
| `decision_eq` | 117 | On erasePrefix (T 40), for every terminal erased message m, `dV_aspisR33 stored ... m = dV_aspis stored ... m` as oracle Programs. |
| `run_effective` | 140 | Complete NEW evaluation on pf equals complete OLD evaluation on E, including the full row and terminal oracle trace and Bool, on every input. |
| `run_agreement` | 152 | Under shape, complete NEW evaluation on pf equals complete OLD evaluation on pf. |
| `old_accepts_new` | 160 | Under shape, OLD acceptance on pf implies NEW acceptance on pf. |
| `new_accepts_old` | 169 | NEW acceptance on any pf implies OLD acceptance on E. |
| `prover_accepted_iff` | 180 | For every stored-input prover P and every H, let i = (eval H P).2. NEW accepts i.proof iff OLD accepts its pointwise E (with i.stored and i.statement). |

The OLD runner here is `AspisRec40.Decision.verifier`, using precisely
`AspisRows40.Protocol.protocol D`, the 40-row verifier of the OLD experiment;
it is not the 33-row R1 verifier or an external-certificate variant. The
common-decision execution lemma is separate from the actual OLD/NEW-decision
run equality. Equality of `eval` includes the complete issued query/answer
list, not merely the final answer.

The canonicality argument uses the stronger fact available in this lane:
the effective message is already a canonical encoder output. `typed_row33`
uses `transcript_index`, `message_33`, and the definition of restoration at
row 33 to retain that literal output in the typed rows. OLD FinalPart then
gives `decodePairS m33 = some (claimS,rhs2)`. The round-trip theorem
`decodePairS_claimsMessage` (proved through `decodeWide_encode`) identifies
this decoded pair with the derived pair. Rewriting gives the required whole
literal equality `m33 = claimsMessage claimS rhs2`. Thus `finalPart_iff`
adds exactly the equality required by NEW. Its reverse direction is the
existing `FinalPartR33.toOld`.

No additional `.payload` hypothesis on pf 33 is needed: shape itself makes
pf 33 a derived claimsMessage; without shape, the NEW effective row is still
such a message. This does **not** assert injectivity of decoding on arbitrary
literal constructors. OLD admits other constructors, and their erasure can
share payload bytes. The equivalence is restricted explicitly to the
canonical family at the one row that matters.

The prover corollary does not define P33 as a Program. Its effective output
depends on H through T 33; it is pointwise mathematical postprocessing only.
It therefore identifies accepted sets of oracles for the two displayed
pointwise evaluations, and provides no query-free executable prover
transformation, probability-law transport, or complexity claim.

## OLD non-vacuity evidence

Searches of repository `.lean` and `.md` files and the research records for
honest acceptance, accepted model runs, completeness, non-vacuity, and
accepted fixtures found **no accepted OLD model run, compiled honest-prover
acceptance theorem, or model acceptance fixture**.

The affirmative evidence is an informal honest-run/premise compatibility
argument at `RECORDED-EXPERIMENT-40.md:1107–1122`; line 1120 explicitly says
no compiled honest-run instance exists. `ASPIS-FREEZE.md:99–100` lists model
completeness as uncompiled. `ASPIS-FAILURE-BOUND.md:572–575` states that the
model has no compiled honest acceptance statement and distinguishes Rust
acceptance on devnet from that missing result. The runtime accepted fixtures
in `ONE-TX-EXPERIMENT.md:446` are implementation evidence, not evaluations of
this Lean decision. `lean/AspisFailureBoundModel.lean:50–56` proves only
`hq_of_done`, non-vacuity of the query-budget hypothesis, not acceptance.
No new fixture was built in this lane.

Consequently, transport is established conditionally on an OLD accepted run
with the displayed honest-shape equation (or OLD acceptance of the pointwise
effective proof). Bare existential OLD acceptance of an unrestricted literal
proof has not been promoted to NEW non-vacuity. Actual nonemptiness of either
accepted set remains unestablished by the located evidence.

## Validation and receipts

Host: `dombarker@100.108.41.90`, W =
`/home/dombarker/project-offloads/future-version-20261111`.
Lean 4.32.0, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`.
Each target below is **AspisR33Correspondence**, with a fresh attempt:

```sh
bash "$W/fv_slot.sh" R33NV-<attempt> 300 bash "$W/r33/compile.sh" AspisR33Correspondence
# compile.sh, cwd W/r33:
lake env lean -j1 -M7000 -DElab.async=false -R src \
  -o out/AspisR33Correspondence.olean src/AspisR33Correspondence.lean
```

LEAN_PATH, in order: W/r33/out, W/x3/map4-old/out,
W/x3/l187-carried4, and
`/home/dombarker/project-offloads/codex-cx-replay-l187-20261109/base_ref`.
R6 source pin: `8a493a87b55966aa2bcc16ec0348d874dbd14f15`.
No dependency trees were copied and r6 was read only. The Mac was used for
inspection/editing and receiving evidence, not Lean compilation.

All jobs used fv_slot's MemoryHigh=6442450944, MemoryMax=8589934592,
MemorySwapMax=0. The current fv_slot admission policy records existing aggregate MemoryMax
reservations of 32, 28, 36 and 46 GiB respectively (40, 36, 44 and 54 GiB
including this job), below its current 96 GiB reservation limit; admission
also preserves at least 12 GiB of MemAvailable after this job’s cap. The
exact current script and admission snapshots are retained. Every attempt has swaps=0
and low/high/max/oom/oom_kill/oom_group_kill counters all zero. RSS below is
`/usr/bin/time -v` kB; scope peaks are cgroup bytes. Wall is the timed command;
slot queue time and scope timestamps are retained separately in the evidence.

| Attempt | Exit | Wall | Peak RSS kB | Scope peak bytes | Attempt source SHA-256 |
|---|---:|---|---:|---:|---|
| R33NV-core-1 | 1 | 0:04.41 | 4172728 | 445767680 | `201810d5361350d6eca94790b1ffa2ee0fd1ec7efc397df83bd49d2d3d5b923a` |
| R33NV-correspondence-2 | 1 | 0:04.06 | 4182656 | 449507328 | `8bf466f3d3b8f09ac326d1a1c45b70ad6fa7b2aefcfc7b9d0c9bb5c5d8abe20d` |
| R33NV-correspondence-3 | 1 | 0:08.10 | 4163572 | 420216832 | `fe66b265e5d744382315ab977d312ca13ee478597db21337e19f12da795bcc29` |
| R33NV-correspondence-4 | 0 | 0:09.27 | 4190440 | 433995776 | `7dab8c86680d708782e23c98abee60178abc3d94bd0650e37a467b2267874bfd` |

Final attempt exits 0 with no warnings. Its 14 `#print axioms` results are
all exactly `[propext, Classical.choice, Quot.sound]`; verbatim results:
[axioms.txt](evidence/r33-correspondence/axioms.txt). No sorry, new axiom,
native_decide, implemented_by, or raised elaboration/heartbeat option occurs
in the committed Lean file.

The three failed attempts are preserved, not treated as theorem evidence:
core-1 used unsupported simultaneous `split at h ⊢` syntax and a diagnostic
print with the wrong restore namespace; correspondence-2 needed the same
match discriminants rewritten on both sides; correspondence-3 had reached
identical terminal Programs and needed an explicit final reflexivity step.
The replacement uses an arithmetic equality under the shared parser matches.
No statement was false, no premise or budget was changed, and no cap was
raised. Failed logs' `sorryAx` values are Lean's failed-declaration placeholders;
they do not occur in the successful audit.

[host-evidence.json](evidence/r33-correspondence/host-evidence.json) contains
all four receipts (full argv, stdout, stderr, timing, source hashes, scope
wall, admission, limits, peaks and memory events), source/object hashes for
the imported R33 closure and its direct inputs, and the exact host scripts.
[input-checks.json](evidence/r33-correspondence/input-checks.json) checks the
12 resolved inputs against repository source texts where present and against
the prior accepted phase-2d source/object evidence where recorded. All local
source comparisons and prior source/object comparisons pass; every resolved
input object exists. AspisRec40Decision's resolved r6 source matches the
repository text; it was not part of the prior phase-2d direct-input hash list.

No unchanged passing compilation or full regression was repeated. The final
focused target contains the generic lemmas, dependent acceptance bridge and
one successful axioms audit; no frozen source, generated certificate or
manifest was changed, and no full library/release manifest replay was claimed.
Host writes stayed under W/r33 except fv_slot's mandated W/receipts outputs.
No deletion, foreign-PID process control, Rust/SBF/Aeneas build, wallet/key
operation or fixture construction occurred.


## Handoff and remaining obligations

The new correspondence establishes model execution and acceptance transport
on the stated inputs. It introduces no new model axioms or changes to any
budget, bound, failure observable, extractor, carrier, or executable definition.
Reused evidence is the existing R33 effective-proof execution transport,
R33 encoder round trip and transcript indexing, OLD 40-row verifier evaluation,
and `FinalPartR33.toOld`; the previous R33/r6 dependency objects are reused.
New evidence is the one correspondence module and its host compile/axiom output.

Remaining: an actual OLD honest-shape accepted model witness or completeness
theorem; the already separate Rust/source-to-model refinement, deployed
artifact connection, rejected-execution/shared-oracle transport, and campaign
accounting. No Rust, wallet/key, release artifact, or security contract work was
performed. Next deliverable: lead review of this correspondence and the
separately owned OLD completeness gap. No push or merge.

Model record, nothing about the Rust proved.

Status: target not yet established.

## Lead review (zk-11, 15 November 2026)

Accepted (5607bde344e).
- `old_accepts_new` (AspisR33Correspondence.lean:160) has one hypothesis: slot 33 holds the derived message.
- `new_accepts_old` (169) is unconditional.
- `prover_accepted_iff` (180) is stated pointwise in H.
- No payload-tag hypothesis was needed. The host receipt has exit 0 and the standard axioms.
Consequence: the NEW model accepts exactly what the OLD model accepts on honest-shape proofs, so one OLD accepted run with honest row 33 is a NEW accepted run.

Open, and recorded as a named obligation, not a new defect: neither model has a compiled accepted run or an honest-acceptance (completeness) theorem. This was already stated at ASPIS-FAILURE-BOUND.md:572-575 and RECORDED-EXPERIMENT-40.md:1120. Until one exists, both top theorems are non-vacuous only by the informal argument. My recommendation is an accepted-run witness for the Aspis model built from a pinned proof (the devnet or LiteSVM settlement of the pin), in the way R1's joint accepted fixture was built. It is proof work, so it starts after the pin. Status: target not yet established.
