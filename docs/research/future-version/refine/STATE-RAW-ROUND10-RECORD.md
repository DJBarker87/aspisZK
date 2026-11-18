# STATE-RAW round 10 — F7 scoped recursive preservation

18 November 2026. ONE deliverable, F7. **Status: target not yet established.**

Merged `origin/future-version` first, fast-forward from f9064c928f8 to
4242541bb3f9bdf88b6eea6620f1915d7886830a. Round-9 lead review accepts F1–F6.
Binding environment: X21 pin 25693841f3e, Pool emission 4d5140e0925. The older
common-brief emission hashes and X20 paths are superseded, not used here.

## Exact claims and classification

Source [AspisStateRawForeign10.lean](../lean/refine/AspisStateRawForeign10.lean).
[STATEMENTS](STATE-RAW-ROUND10-STATEMENTS.md) preserves every full elaborated
signature, every hypothesis and exact proof. This is conditional raw-runtime
preservation using the named adopted projections; it is not a release-linked
security theorem or an unconditional runtime/compiler equivalence proof.

- `foreign_fold10`, line 38: for arbitrary `writes`, `exec`, Pool, raw tree `e`,
  actual enclosing executor `current ≠ pool`, `Raw6 writes exec e` and the
  primitive projections `Rules10 pool current e`, every `Recorded1 pool e.pre
  key nf` implies `Recorded1 pool e.post key nf` for the SAME key and nf.
- `f7_same_trace10`, line 69: the F7 theorem, replacing raw validity by the
  adopted `traceComplete6 writes exec root root` on the SAME complete raw tree.
  It universally quantifies key/nf after all runtime inputs. No independently
  supplied occurrence, observation list or source-CPI list is involved.
- `preprocessing_scope10`, line 80: compose the existing fee/nonce
  `preprocessing_recorded1` with this one foreign raw scope, whose entry is
  `t.entry`. This is an application of F7, not F8 sequence induction.

`Recorded1` is unchanged: Pool ownership, emitted nonzero test, exactly 208
bytes, and successful emitted decoder with payload.nullifier equal to the
original nf. Lamports need not be constant. The proof preserves the owner and
full data at foreign atoms via round-1 `foreign_atom_recorded1`; it never
re-proves the decoder or assumes its correctness as a new boundary.

The induction threads `.seq` through `Raw6`'s predecessor equality. At a
successful foreign `.call`, it switches current to the callee's actual
`ix.program_id` and uses Raw6's body entry/exit equalities. A failed foreign
call uses `Execution21.post = entry` and does not inspect or constrain its
tentative body. At a reached Pool call, the existing
`Hybrid15.nested_effective_identity15` derives failure from the actual nested
height/source gate, so its effective endpoint is its entry; the body is not
expanded or summarized by F5. Tentative nested writes cannot escape that
rollback. There is no inclusive parent/child effect double count.

## Every hypothesis and definition audit

`Rules10`, line 19, is a recursive Prop over the existing Execution21, modeled
on VAULT-CONS `RawRules16`. It is a packaging of existing row applications,
not a new contract, runtime trust kind, class, carrier or marker invariant:

| Input | Exact content and justification |
| --- | --- |
| `writes : Writes6`, `exec : Exec6` | Arbitrary interpretations, required to be the SAME actual validator interpretations throughout traceComplete6 and Raw6. They assert no marker preservation. |
| `pool`, `current`, `root/e`, `key`, `nf` | Typed execution/state inputs; current is the actual enclosing executor at atoms, updated on call descent. No entry marker is assumed at every later predecessor. |
| `complete` / `valid` | Adopted RUNTIME-CUSTODY21 `traceComplete6 writes exec root root`, respectively its `Raw6` projection. Supplies ordered endpoints/rollback; not the separately needed primitive semantics. |
| `foreign` | Named brief precondition `current ≠ pool`. No claim about a Pool-executed atom. For a non-Pool root call current may be the root program, and the fold explicitly dispatches its actual callee id. |
| Rules atom data clause | Exact existing `rawForeignWrite16 current pool b a`, from adopted owner-only data-write semantics. It preserves data of Pool-owned accounts when current differs. |
| Rules atom owner clause | For every actual owner change on THIS atom, an actual writable flag satisfies adopted `RuntimeOwnerChange8 current oldOwner writable oldData`: current = oldOwner, writable = true, and old data all zero. No endpoint owner constancy is assumed. |
| Rules sequence | The same projections at each child. No endpoint, marker, size, decode, no-repeat or conclusion field. |
| Rules Pool-call clause | If the actual callee id is Pool: actual runtime height and transaction-level constant equations, height ≠ top, and `RuntimePoolNestedOutcome15` on THIS call/accounts/data/success/body. Exactly VAULT-CONS round 15's compiler-class gate instance. This is valid only for nested frames outside a successful top-level Pool scope, not an arbitrary top-level Pool call. |
| Rules foreign-call clause | Recursively instantiate the same projections for a successful non-Pool call's body, using its actual program id. Failed calls have no body-projection requirement. |
| `marker` | Selected base observation Recorded1 at the one input state, the brief's existing-marker precondition. Invariance at later states is derived by induction. |
| `preprocess` | Only preprocessing_scope10: adopted `preprocess13 system t` on THIS transaction, reused from round 1. Owner is preserved; data is preserved except the System-owned nonce alternative. |
| `distinct`, `entry` | Only preprocessing_scope10: accepted F2 domain `pool ≠ system`, and physical equality root.pre = t.entry. No deployment identity is inferred. The main F7 fold needs no Pool/System distinction. |

All runtime projections still require physical instantiation on the actual
validator execution. `traceComplete6` alone does not imply Rules10. The fields
above list exactly those adopted instance obligations; none carries the fact
being proved. RuntimeAtomic6, EntryOwner, funding-owner and RuntimeOwnerChange8
retain their ADOPTED statuses. The first three are not needed for this
foreign-scope induction; failed calls use the complete raw tree's effective
post, and no fee/original-entry confusion occurs. Whole failed transactions
remain round-1 `failed_recorded1` / STATE r6, reused without recompilation.

RuntimePoolNestedOutcome15 is the existing adopted compiler/translation-class
instance, despite historical pending source comments. Cite VAULT-CONS rounds
15–17 and its final F2-R3A evidence entry: pin 25693841f3e / ELF 9bfa408a…,
354/354 measured agreements (327 head80, nine checkpoints, 18 withdrawals).
Measurement is evidence, not a universal equivalence proof or new deployment
observation. No RuntimeCpiExact13 or source-child bijection is consumed.

## Validation actually run

[COMPILES](STATE-RAW-ROUND10-COMPILES.json) has both distinct source snapshots,
full commands, literal LEAN_PATH, source hashes/revision, stdout/stderr, scope
and GNU time receipts. [FINAL](STATE-RAW-ROUND10-FINAL.json) summarizes them.

| Target | Attempt | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- |
| AspisStateRawForeign10.lean prototype | STATE-RAW-r10-AspisStateRawForeign10-1795001066677070000 | 1 | 0:02.33 | 4683668 | 0 |
| AspisStateRawForeign10.lean final | STATE-RAW-r10-AspisStateRawForeign10-1795001083468892000 | 0 | 0:02.50 | 4692500 | 0 |

The prototype proofs elaborated but the audit footer specified unsupported
`pp.width`. Removed that option; the final source changed and passed with
zero warnings. Final SHA256:
`7489a6bb24408ace19aca9b562723c706b6c5122c7cc6c7b0593a8ebf6cee384`.
No limits were raised; no memory kill, cold build, package replay or full
manifest replay occurred. Every compile checked HOLD immediately before
launch, ran serially through `FV_CAP_G=8 bash W/fv_slot.sh`, 60 seconds,
`lean -j1 -M7000 -DElab.async=false`, swap disabled. No overlapping scope or
unchanged-source launch. Runner refuses duplicate target/source hashes.

The established fresh X21 lane overlay `W/p0/sraw/objs-x21` was reused, not
reseeded from retired environments. In required order, read-only
`W/state-rekey/objs-x21`, `W/p0/rekey/objs-x21`, `W/p0/vault/objs-x21`,
`W/p0/vcons/objs-x21` precede this overlay, then env/x21's joint path with
`x21env/joint/out`. [REUSE](STATE-RAW-ROUND10-REUSE.json) checks 1,487 inherited
fingerprints plus the new object. No source/object tree copied; lane footprint
271,120 KiB. All host writes stayed in W/p0/sraw, aside from fv_slot's receipts.

[AXIOMS](STATE-RAW-ROUND10-AXIOMS.json) records all THREE final #print axioms
outputs and maps all 72 emitted externals to the existing
STATE-REKEY-X21-20261117/AXIOMS.json trust rows. Only propext, Classical.choice,
Quot.sound and mapped pinned externals occur. No unknown/forbidden axiom.
The broad emitted processor inventory enters through the existing nested
source rejection theorem; this does not mean SDK externals were discharged.

Reuse, without reruns: STATE r1 terminal_admission, r2
terminal_marker_last_write, r6 RuntimeFaithfulPool6/RuntimeAtomic6 and failed
transaction preservation, r7 verifier fold, r9 seeded marker and terminal
WRITE bounds, r10 funding-owner (ADOPTED), r11 payer/vault exclusions and
EntryOwner bridges, with STATE-REKEY X21 receipts. Round 8 F5 and round 9 F6
remain accepted dependencies for NEXT composition, not preservation premises
here. P1-ACC `AspisMarkerOwner35X21.root_marker_size` remains the SAME-account
exit owner AND 208 result (P1-ACC-r36-marker-x21-1). NULLIFIER rounds 1–3 and
NULLIFIER-BIND-1 (Poseidon2 CR), and VAULT-CONS
`AspisVaultSequenceSolvency17` (VAULT-CONS-r17-sequence-01), are cited and not
rerun or substituted for the new induction.

Landing: run `/Users/dominic/aspis-lead-infra/review_landing.py HEAD
origin/future-version`; retained result in ROUND10-LANDING.txt. Pool-dependent
credit requires and has the exact final X21 receipt. This is focused cached
validation, not a coherent release rebuild. New files only, except the
explicitly requested Round 10 append to STATE-RAW-20261118.md.

F7 has no remaining proof blocker under the listed projections. F8 ordered
root/transaction sequence induction is next; F9 public/model composition and
the full release security target remain open. No sequence uniqueness claimed.
**Out of scope: RR; privacy; the deployment observation.** No model, Rust,
emission, wallet/key, cleanup, deployment or messaging operation occurred.

Status: target not yet established.
