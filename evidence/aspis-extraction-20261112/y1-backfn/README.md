# Y1: clean-emission gate (ix), the dropped give-back catch-all

Status: a tool record. Nothing here is proved or established. A translated, elaborated function is not a verified
function. Target not yet established.

Branch `aspis/y1-backfn-20261114` (from `future-version` f8c521f75ed). Host directory `W/y1`
(`W` = `~/project-offloads/future-version-20261111`). Tool pair: Charon 454586e9 (charon 57aa2359…, charon-driver
6a6552bc…), Aeneas 0d21a9ec (aeneas 230ee9f0…); Lean 4.36.0-rc2 with X3's build of the pinned Aeneas library
(objects by reference, never written).

## 1. Results in short

(First run. Section 11 has the follow-up: rule B made exact with the LLBC, after which both on-chain programs pass at
all three commits; rules C and D made binding through each program's own trust map, which pass for both programs at
all three commits against research d5be496dbdf; and the driver patch. Section 12 adds the iterator-walk rules E1-E3;
section 13 the lead's keeps decisions (mechanical E2 exemption, provisional keeps); section 14 check C2, every
externals.tsv row against the program's own trust maps at research 0ab843154e4.)

- On-chain programs (verifier and Pool, emissions of 4dceeaab48e, d78cbfaa403 and the head 0e08c52c3ca): rules A and
  U have no hit. Rule B has 2 hits in the verifier and 1 in the Pool, the same three in all three commits. By hand
  (section 6) all three are type coincidences: a by-value result that has the type of an argument. **No dropped
  write was found in either on-chain program.** The script's own verdict line says FAIL because B hits exist; it was
  not changed to remove them.
- The head's emission is byte-identical to 4dceeaab48e for both programs (Funs.lean 9d3a2bea… and 6504610852…), so
  its results are the same.
- Client emission p2-rb3 (privacy lead, read only): 15 hits. One is a real lost write: the timing-record shell
  (`CheckTimesShell::drop`, `CHECK_TIMES.with(|v| v.borrow_mut().append(&mut self.log))`, compiled in under
  `r1p-check`). The thread-local RefCell append does not exist in the model. This shell is already on the owner's
  separate list (PIN-RULES section 5, "the timing record"). The other 14 are classified in section 7.
- Plants: the gate fires on all five privacy shapes, on the reversed IterMut and on every other lossy planted shape.
  It is quiet on all controls. But the rule as specified ("a dropped backward function") does **not** fire on
  `Cell::set` and `RefCell::replace`. With this tool pair those calls produce no backward function at all: the
  external's Lean type has no give-back. They are caught only by the added listing rule C. The Box copy keeps its
  write with this tool pair in all eight forms tried, so there is no lossy Box case to fire on (section 4).
- Independent check: a Lean metaprogram over the elaborated definitions finds exactly the same dropped backward
  functions as the text gate in both compiled programs (verifier 3 in 2 definitions, Pool 70 in 27, at both commits).
- Library (input for Y2): no library definition drops a backward function. But the library's iterator trait models
  (`Iterator.next`, `DoubleEndedIterator.next_back`) carry no give-back. So every library adapter defined through
  them (Rev, Enumerate, Zip, Take, StepBy, TakeWhile) cannot give back a write made through a `&mut` item
  (section 9).

## 2. The encoding (Aeneas 0d21a9ec), read from the emissions and the library

A Rust function with mutable borrows becomes a Lean function whose result is a tuple. Besides the Rust return value,
the tuple carries the give-backs:

- a **backward function** for each borrow region that reaches the returned value. It is a pure Lean function: given
  the final value of the returned borrow, it rebuilds the borrowed inputs. Example:
  `Array.index_mut_usize : Array α n → Usize → Result (α × (α → Array α n))`; the caller writes
  `let (s, index_mut_back) ← …` and later `let bytes1 := index_mut_back s2`. A backward function is never applied
  monadically: there are 0 `← x_back` applications in the three emissions. A Rust callable that is a Lean function
  value has codomain `Result _` and is not a give-back.
- the **updated value** of a `&mut` input whose region does not reach the output (the merged backward function).
  Example: `Slice.copy_from_slice … : Slice T → Slice T → Result (Slice T)`.
- for a borrow whose region has no place in the model, a backward function with codomain `Unit`. Examples:
  `AccountInfo.try_borrow_data`, `AccountInfo.clone`, `RefCell.borrow_mut`, all from the lifetime of `AccountInfo<'a>`
  or `RefMut`. It gives back to nowhere.

The `do` elaborator of the library (`Aeneas/Do/Elab.lean`) turns `let (a, b) ← e` into
`Std.bind e (Std.uncurry fun a b => …)`. A `_` component is therefore a lambda binder in the elaborated term, and
the Lean companion (section 8) can see it.

Library functions whose result carries a backward function: 33. They are the `index_mut` and `get_mut` family for
arrays, slices and Vec, `to_slice_mut`, `as_mut`, `deref_mut` (Box, Vec, `DerefMut`), `split_at_mut`,
`TryFromMutArraySlice.try_from`, `Result.unwrap.mut`, `Slice.iter_mut`, the `&mut [T; N]` `into_iter`, and
`IteratorIterMut.next`. The full list is `results/gate-1/library-giveback-table.tsv`. ChunksMut, ChunksExactMut,
RChunksMut and `IterMut::next_back` are not in the library; they come in as axioms of the external template.

## 3. The gate (fv_emit_gate_backfn.py)

Input: Funs.lean (path given as argument), the external templates, Types.lean, and the library signatures dumped by
Lean itself (`y1_meta.lean`, T lines; 2865 constants of `Aeneas.Std`). The parser handles the Lean that Aeneas emits:
a tokenizer, a layout-aware recursive-descent parser (do blocks, term `let`, match, if, fun, struct instances with
punning, tuples), lexical scoping by binding identity, and a type parser for signatures. No regex is applied to
terms. Self-check: every local-looking identifier must resolve to a binder in scope or to a known global. It does
for every on-chain emission and the client (0 parse failures, 0 unresolved). Callee types are instantiated at each
call site from the argument types (first-order matching of type variables).

Rules (the full text is the docstring of the script):

- **A**, dropped backward function. A call-result component of backward-function type is bound to `_`, or bound to a
  name that is not used on every path that can return `ok`. Also covered: a backward-function parameter (loop
  bodies) not used on every `ok` path, a match that drops a payload carrying one, and the result of applying a
  backward function dropped (the rebuilt target).
- **B**, dropped updated value. A dropped component whose type equals an explicit parameter's type. It may be that
  parameter's updated value. Without the Rust signature this cannot be told apart from a by-value result of the same
  type, so B can produce type-coincidence hits.
- **U**, untyped drop. A dropped component whose type cannot be established: unknown callee, a pattern that does not
  align with the callee's type, or a wrong argument count. Flagged, never excused.
- **"Provably not live afterwards"** (the only excuse, for A and B). The targets are the arguments at the parameters
  whose type is the backward function's codomain (or a component of it), or the dropped value's type. R is the
  connected component of the targets' variables in an alias graph, among variables bound before the call. The graph
  links a borrow-returning call's forward values and backward functions to its targets, an updated value to its
  argument, a backward function's result to the function, and a projection, match, tuple, struct or other non-call
  right-hand side to every local it mentions. So a field, element or sub-slice is linked to its root, and the root
  must be dead as well. F is the set of the call's other give-backs into the same arguments and, for a dropped
  backward function, the forward borrows it would take back, together with everything derived from them. The drop
  is excused only if, on every path that drops it (paths ending in an explicit `fail` excluded), no variable of R is
  used and nothing in F escapes, that is, appears in the path's returned value or as an argument of a local
  (backward) function. A backward function with codomain Unit has no target. It is excused only if nothing linked to
  the call's forward values is later written through: a backward-function call on it, a `{ v with … }`, or an
  updated value that contains an opaque type. No exception by function name. The boundary list only splits the
  report.
- **C** (listed, not excused), absent give-back on unmodelled state. A call to a bodiless callee that receives a
  value containing an opaque type (an `axiom` type such as RefCell, Cell, Rc, Ref, Pubkey, Rent) and returns no value
  of that type and no backward function into it. On the Lean text a read and a write of such state look the same, so
  every such call is listed. Each needs a trust-row contract saying it does not change that state.
- **D** (listed), effect-only bodiless call: result Unit or `core.result.Result Unit E`.

Verdict line: `gate (ix) <label>: pass|FAIL`. It is FAIL iff an A, B or U hit lies outside the boundary list or the
parse self-check fails. Outputs per run: `.hits.tsv`, `.excused.tsv`, `.listed.tsv`, `.summary.txt`.

## 4. Plants (y1_plant/, y1_plant.sh; job Y1-plant-1)

One crate `y1_plant_lib`, 38 entry functions, each storing its own constant. Each was emitted once per form with the
program emissions' flags: crate form (`--mir built`), and dependency form (root crate `y1_plant_root`,
`--include y1_plant_lib`, optimized MIR). Per function: one Charon run (`--start-from`) and one Aeneas
`-abort-on-error` run. Tool hashes were checked before running. All Charon exits were 0. All Aeneas exits were 0
except `s10_unsafecell_get` (exit 2: rejected, no emission). Map to the X7 plant crate: p1 = i1, p2 = i2, p3 = i5,
p4b = i6, p5 = s2, p6 = s6, x3 = i3, x4 = i4, x7 = i7, s1 and s3 to s13 keep their numbers. p4 is the privacy lead's
split form (control2). LLBC hashes are in `results/plant-1/llbc.sha256` and Lean hashes in `results/plant-1/lean.sha256`.
The emitted Lean is in `results/plant-1/{crate,dep}/<fn>/raw/Y1P/`.

The table is `results/gate-1/plant-table.tsv`. Both forms give the same row for every function:

| planted shape | write in the emitted Lean (constant present) | gate |
|---|---|---|
| p1 reversed IterMut (slice), p1b (array) | lost (101, 111 absent) | **fires** U at `Rev…next` (pattern `(o, iter1, next_back, _)` against a library type with 2 components) |
| p2 `(&mut *a).into_iter().rev()` | lost | **fires** U, same site |
| p3 `rev()` on a helper's IterMut | lost | **fires** U |
| p4 `iter_mut` and `rev` split across two functions (control2 form) | lost | **fires** U in `p4_rev_loop.body` (`(o, iter1, _)`) |
| p4b generic `rev` helper (X7 i6 form) | lost | **fires** U |
| p5 `RefCell::replace` | lost (no cell state in the model) | rule A/B/U quiet; **listed C** (argument `RefCell T`, opaque, no give-back) |
| p6 `Cell::set` | lost | rule A/B/U quiet; **listed C and D** |
| x7 `chunks_mut().rev()` (not one of the five) | lost (207 absent) | **fires** U |
| s1 `*c.borrow_mut() = …` | lost | **fires** A (Unit-codomain back of `borrow_mut`, forward value written through by `deref_mut`); listed C |
| s3 replace_with, s4/s8 swap, s5/s9 take, s7 Cell::replace | lost (cell writes) | A/B/U quiet; **listed C** (s4, s8 also D) |
| s11, s12 `ptr::write`, s13 `ptr::copy_nonoverlapping` | effect outside the model | A/B/U quiet; **listed D** |
| s10 `UnsafeCell::get` write | rejected by Aeneas | no emission |
| p7 to p7h, Box in a dependency crate (n_mut reborrow, field write, slice and array box, reference through the box, box behind a struct field, Vec of boxes, read-only copy) | **kept** in all 8, both forms | quiet (correct: no lost write) |
| x3 `next_back`, x4 `rchunks_mut` | kept | quiet |
| controls c1 forward IterMut, c2 index, c3 sub-slice `copy_from_slice`, c4 field via helper, c5 forward chunks_mut, c7 field iter_mut, c9 returned borrow | kept | quiet |
| c6 write to a dead local (dead in Rust too) | dropped by Aeneas (406 absent) | quiet: the drop is excused (target `t` dead) |

Findings from the plants:

1. Rule A as specified catches the rev shapes only through U. The library's `Rev…next` returns
   `Option Item × Rev I`, but Aeneas binds three or four components there. The text does not align with the
   library type, so it would not compile either.
2. `Cell::set` and `RefCell::replace` leave no backward function to drop. Their externals are
   `Cell T → T → Result Unit` and `RefCell T → T → Result T`. Only the listing rule C (or the existing name-based
   gate iv') catches them. On the Lean types, `RefCell::replace` cannot be told apart from a read of the cell.
3. The Box copy (pv-singles u2) does not reproduce with this tool pair. Charon 454586e9 keeps the place whole at
   optimized MIR (X1 and the privacy lead's controlbox found the same), and the write is kept.

Lean-level planted violations (`y1_mutants.py`; table `results/gate-1/mutant-table.tsv`). Each mutant is a control
emission with one text edit that drops a give-back the control keeps. The mutants are not compiled. The gate fires
with the expected rule on all 8:

| mutant | edit | rule fired |
|---|---|---|
| M1 | c3: `index_mut` backward function bound to `_`, stale array returned | A (and B on the now-unused copy) |
| M2 | c1: `IterMut.next` backward function not applied on the `some` path, iterator state goes on (the rev failure, well typed) | A |
| M3 | c9: returned borrow's backward function bound to `_`, stale array returned | A |
| M4 | c4: updated value of `&mut s.inner` dropped, stale `s` returned (projection: target `s.inner`, root `s` live) | B |
| M5 | c7: loop's updated iterator dropped, stale iterator given back | B |
| M6 | c7: rebuilt array (result of applying a backward function) dropped, stale field kept | A |
| M7 | c1: loop body does not apply its `back` parameter on the `none` path | A (parameter) |
| M8 | c3: a component of a call with no known type bound to `_` | U |

## 5. Runs and receipts

All in `fv_slot.sh` scopes (MemoryHigh 6G, MemoryMax 8G, swap 0), receipts under `receipts/<attempt>/`:

| attempt | command | exit | wall | peak RSS kB | cgroup peak B |
|---|---|---|---|---|---|
| Y1-plant-1 | `y1_plant.sh y1/bin/y1_plant y1/runs/plant-1` | 0 | 1:53.92 | 162,440 | 110,854,144 |
| Y1-meta-lib-1 | `y1_meta.sh … Aeneas.Std dump` | 1 (Lean API error in the first meta file: `Options.setNat`; fixed) | 0:04.74 | 2,717,408 | 644,685,824 |
| Y1-meta-lib-2 | the same, fixed file | 0 | 0:10.92 | 2,740,812 | 288,698,368 |
| Y1-meta-all-1 | `y1_meta_all.sh y1/runs/meta-all-1` (library, and both programs at both commits from X7's native objects) | 0 | 0:25.83 | 2,768,816 | 347,885,568 |
| Y1-gate-1 | `y1_gate_job.sh y1/runs/gate-1 y1/runs/plant-1 y1/runs/meta-all-1` | 0 | 0:19.09 | 91,588 | 96,059,392 |

No memory event in any scope. Script hashes as run: fv_emit_gate_backfn.py ead2736a…, y1_plant_table.py 9a764d3d…,
y1_mutants.py 323e76e7…, y1_crosscheck.py 2b2f3706…, y1_lib_table.py aa7f7f35…, y1_plant.sh e54b0842…,
y1_meta.lean e6c97769… (Y1-meta-all-1; Y1-meta-lib-2 ran the version before the match-motive filter), library dump
`results/meta-all-1/lib/meta.tsv` 0f9348ba…. Input Funs.lean hashes are in each `results/gate-1/programs/*.summary.txt`:
verifier 9d3a2bea… (4dceeaab48e, d78cbfaa403, 0e08c52c3ca), Pool 6504610852… (4dceeaab48e, 0e08c52c3ca) and ca2f60f0…
(d78cbfaa403), client 6d34c5be… (p2-rb3, `codex-pv-aspis-hashfn-20261112/p2-rb3/lean/src/ProverAspis`).

## 6. On-chain hits (all three commits), classified by hand after the run

Boundary list given to the gate: verifier `r1_pool_adapter.write_zero_data`, `r1_pool_adapter.write_lamports`,
`SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into`; Pool `account_write.write_account_data_v1`. No A, B or U
hit touches them. The boundary calls appear only in the C and D listings, as they should: their writes are outside
the model by design.

| program | function | line | callee | rule, why | classification |
|---|---|---|---|---|---|
| verifier | `aspis_r1_cost_probe.weights.factored_s2_libra_weights_loop.body` | 9002 | `aspis_core.field.QM31.mul` | B: whole result `_`, type QM31 = parameter type, args `q3`, `q` live | Not a give-back. Rust `let _q4=q3.mul(extra[side]);` (`weights.rs` 113); `QM31::mul(self, rhs: QM31) -> QM31` takes both by value (`field.rs` 460). An unused computed value. |
| verifier | `aspis_statement.state_only_poseidon.external_linear_packed.closure…FnOnce….call_once` | 14929 | `…closure…FnMut….call_mut` | B: closure state `_` (the alias `closure` expands to QM31, the type of argument `q` too); `q1` escapes | Not a lost write. `call_mut` returns `(q, c)` with `c` unchanged (Funs.lean 14915-14916); `call_once` consumes the closure. Type coincidence QM31. |
| Pool | `processor.initialize_vault_account` | 27821 (d78cbfaa403: 27519) | `vault.pool_v1_vault_token_account_address` | B: component 1 `_` of type Pubkey = parameter type; `pool`, `program_id` live | Not a give-back. Rust `pool_v1_vault_token_account_address(program_id: &Pubkey, pool: &Pubkey) -> (Pubkey, u8)` (`vault.rs` 51): both shared; the dropped Pubkey is the returned address, and only the bump is used. |

Excused drops: verifier 61, Pool 82 (`results/gate-1/programs/*.excused.tsv`). They include the 70 Unit-codomain
backward functions of `try_borrow_data`, `AccountInfo.clone` and the account-array helpers in the Pool (no write
through them), the two `to_slice_mut` drops in `validate_pool_v1_pair_forest_terminal_statement_v1` (target dead),
partial drops on error paths (the borrowed local is abandoned there), and closure-state drops in `call_once`.

Listings for the trust inventory (4dceeaab48e; the head is identical). Verifier: C 89 sites in 11 callees, D 6 sites
in 4 callees. Pool: C 350 sites in 25 callees, D 27 sites in 4 callees. Per callee:

- Reads of opaque data: `Pubkey.eq`, `to_bytes`, `as_ref`, `create_program_address`, `create_with_seed`,
  `Hash.to_bytes`, `AccountInfo.data_len`, `data_is_empty`, `lamports`, `try_lamports`, `try_borrow_data`,
  `Ref.deref`, `Rent.minimum_balance`, `is_exempt`, `AccountMeta.new` and `new_readonly`, the
  `solana_system_interface::instruction` builders.
- Runtime effects (D, or C on account-carrying arguments): `invoke`, `invoke_signed`, `set_return_data`, `sol_log`.
- The section 5 boundary: `write_account_data_v1` (Pool, 20 sites), `write_zero_data` and `write_lamports` (verifier).

These callees are by-name SDK/std items. The classification is by their Rust semantics, read by hand, and is not
part of the script. Full site lists: `results/gate-1/programs/*.listed.tsv`.

## 7. Client emission p2-rb3 (privacy lead; source 8657ba438e3 on 4e8dec876c7; Aeneas without -abort-on-error)

Classified by hand. Rust lines are from `aspis-next` 0e08c52c3ca where the function is unchanged:

| function | line | callee, rule | classification |
|---|---|---|---|
| `prover.DropCheckTimesShell.drop.closure…call_once` | 56507, 56508 (two), 56509 | `RefCell.borrow_mut` A (Unit codomain, written through), `RefMut.deref_mut` A (both backward functions `_`), `Vec.append` B | **Real lost write.** Lean: `let (rm, _) ← core.cell.RefCell.borrow_mut tupled_args` / `let (v, _, _) ← core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut rm` / `let (_, v1) ← alloc.vec.Vec.append alloc.alloc.Global v c` / `ok v1`. Rust `crates/aspis-r1-cost-probe/src/prover.rs` 188-192: `impl Drop for CheckTimesShell { fn drop(&mut self) { #[cfg(feature="r1p-check")] CHECK_TIMES.with(\|v\| v.borrow_mut().append(&mut self.log)); } }`. The append into the thread-local RefCell is not in the model (`prover.CHECK_TIMES` is `sorry`). This is the timing-record shell of PIN-RULES section 5's separate list. |
| `aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest` | 10585 | `Zeroizing.zeroize` B | Secret wiping (`self.field_mask_entropy.zeroize()`; the same line is at `state_only_entropy.rs` 536 in `reserve_and_build_pool_v1_pair_forest_mask_material_v1` at 0e08c52c3ca; the `_with_digest` variant exists only in the client source 8657ba438e3, which was not checked out here). In the emitted signature `self` is a plain argument with no give-back, and only other fields are read afterwards. The wipe has no functional effect in the model. It is the "secret wiping" item of the same separate list. |
| `aspis_prover.state_only_hiding.apply_mask_material_for_layout` | 23342, 23353, 23357, 23360 | `core.mem.take` B | Not a loss. Each `take` empties one field of the by-value `material`; only other fields are read afterwards (`material.mask_only_c1`, `g`, `h1_padding`, `mask_nonce`). The flag comes from the root-level rule (field-insensitive by design). |
| `aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_zero_factor_d` | 10826 | `core.mem.take` B | Not a loss in the model: `Ok(core::mem::take(&mut d.0))` (`state_only_entropy.rs` 778). `d` is a local `SensitiveQm31Vec` dropped afterwards, and the escaping value is the taken one. Its `Drop` zeroes the emptied buffer with `write_volatile`, which is secret wiping outside the model. |
| `aspis_statement.state_only_poseidon.external_linear_packed.closure…call_once` | 30015 | `call_mut` B | Same as verifier line 14929. |
| `aspis_core.r0.opening.points_from_alphas` | 4393 | `core.array.from_fn` U (Aeneas binds `(p1, _)`; the library `from_fn` returns only the array) | Not a loss here: the dropped component is the final closure state (`p0` shared, `carry` mutable), and `carry` is not used after `p1` (`opening.rs` 41-56). The text does not compile against the library. |
| `aspis_core.r0.opening.points_from_alphas.closure_1…call_once` | 4290 | applied backward function, A (first component `_`) | Not a loss: the dropped component is the shared capture `p0` of the rebuilt closure state, and the original is used (`call_mut` itself is `sorry`). |
| `host_commitment.EncodingDomain.evaluate` | 49672 | `Vec.deref_mut` A (not applied on the error path of the first recursive `evaluate`) | Not a loss: on that path the function returns `Err` and the local `odd` buffer is abandoned (`crates/aspis-r1-cost-probe/src/host_commitment.rs` 19-32). The escape is a type coincidence: `split_coefficients` returns two slices of the same type. |
| `compact.compact_semantic_loop.body` | 48557 | U (`let (_, size) := val`, type of `val` not established) | Not a give-back: `val` is the `row_shape` payload. The same code typed and passed in the verifier emission. |

Also in the client: `weights.Weights.materialize` walks `iter_mut().enumerate()`. Aeneas binds
`(o, iter1, next_back)` from `IteratorEnumerate.next`, whose library type has no give-back. The emitted body passes
`some (j, v1)` to that missing backward function, so the text does not compile against the library. The gate
reports no hit there: the component is used, not dropped, and the mismatch is visible only as a type error. It is a
Y2 shape (section 9).

## 8. Independent check: elaborated terms (y1_meta.lean, y1_crosscheck.py)

A Lean metaprogram imports the compiled emission (X7's native objects) and walks the value of every definition. It
reports every lambda or let binder that has a function component and is unused in its scope (match motives are
excluded), with its kind: `back` (pure codomain) or `callable` (codomain `Result _`). The gate's rule-A components
bound to `_` or never used, hits and excused together, must name the same definitions with the same counts. Result
(`results/gate-1/cross-*.txt`): **agree** for the verifier (2 definitions, 3 binders) and the Pool (27 definitions,
70 binders) at both 4dceeaab48e and d78cbfaa403. The client's Funs did not compile (no Funs.olean), so it has no
cross-check.

## 9. The library itself (input for Y2)

- `y1_meta.lean` on all 2561 definitions of `Aeneas.Std`: 5 unused function-component binders. They are all in the
  `Result` and WP machinery (`WP.Result.instWP`, `MatchResult.ctorIdx`, `Result.reprInst`, a matcher alternative of
  `instWP.match_1`). **No library definition drops a backward function.**
- The iterator trait models carry no give-back: `Iterator.next : Self → Result (Option Item × Self)` and
  `DoubleEndedIterator.next_back : Self → Result (Option Item × Self)`. The following `next` models are defined
  through them and so cannot give back a write made through a `&mut` item:
  `core.iter.adapters.rev.Rev…next` (via `DEInst.next_back`), `enumerate.IteratorEnumerate.next`,
  `zip.Zip…IteratorPair.next`, `take.IteratorTake.next`, `step_by.IteratorStepBy.next`,
  `take_while.TakeWhile…next`. Only `core.slice.iter.IteratorIterMut.next` gives back an item
  (`IterMut T → Option T → IterMut T`). Aeneas emits call patterns that expect the give-back (Rev over IterMut: 4
  components; Enumerate over IterMut in the client: 3), and these do not align with the library types.
- Suggested Y2 cases from this: `iter_mut().enumerate()`, `.zip(..)`, `.take(n)`, `.step_by(k)`, `.skip(..)`,
  `.take_while(..)` over IterMut, ChunksMut and ChunksExactMut; `chunks_mut().rev()` (lossy here, x7);
  `chunks_exact_mut` forward; `IterMut::next_back` through the external axiom (kept here, x3); `rchunks_mut` (kept,
  x4).
- 17 `next` / `next_back` models without a give-back, and the 33 functions with one:
  `results/gate-1/library-giveback-table.tsv`.

## 10. Not done, limits

- (Superseded by section 11.1: rule B now reads the `&mut` parameters from the LLBC.) Rule B and the escape test
  were type-based. Without the Rust signature they cannot tell an updated value from a by-value result of the same
  type, which gave the 3 on-chain and several client type-coincidence hits.
- The liveness rule is field-insensitive (a projection is linked to its root), as specified. Disjoint-field uses are
  flagged, as in the client's `mem::take` rows.
- Match payloads whose type is not established are counted, not flagged: verifier 12, Pool 22, client 87
  (`count:` lines in the summaries). A dropped payload of a known type that carries a backward function is flagged.
- Rule C cannot separate a read from a write of opaque state. Section 11.2 makes it binding through the trust
  inventory: every listed callee must name a row.
- The mutants are text edits. They were not compiled.
- Nothing was run on the prover's final emission (rebased onto 0e08c52c3ca), which does not exist yet. The gate takes
  the file path as an argument; `y1_gate_job.sh` shows the call.
- Not wired into the driver. Section 11.3 gives the patch for the lead to apply.

## 11. Follow-up after the lead's decisions of 14 November (job Y1-gate-4)

Sections 1 to 10 describe the first run (Y1-gate-1) and stay as they were. This section supersedes them where they
differ: rule B is now exact (11.1), rules C and D are now binding through each program's own trust map (11.2), and the gate has a
driver patch (11.3).

### 11.1 Rule B made exact with the LLBC

The gate takes `--llbc <Charon's out.llbc of the emission>`. Each Lean declaration is matched to its LLBC function
through the docstring Aeneas writes before it: the bracketed Rust name and the `Source` span. For a macro-generated
item, Aeneas prints the macro body's span as `Source` and the item's own span as the invocation site, and both are
matched. The LLBC then gives, for each input, whether it holds a mutable borrow and whether the function returns
unit:

- **Holds a mutable borrow:** `&mut` anywhere in the type, or an ADT instantiated with a region (e.g. `IterMut<'a, T>`,
  `AccountInfo<'a>`). The second case is an over-approximation, so that no give-back of a borrow hidden in a type is
  missed.
- **Give-back positions:** every position of the Lean result when the function returns unit; otherwise every
  position after the first, unless the Lean result is the return value alone (not a product, or exactly the Rust
  return tuple).
- **What counts:** a dropped component counts for rule B only if it sits in a give-back position and is the give-back
  of such a parameter. Its targets are only those parameters.
- **Fallback:** callees with no LLBC function keep the type rule. These are loop functions, library definitions and
  Aeneas primitives such as `Array.update`. Disagreements between the LLBC and the Lean are written to
  `<prefix>.llbc.tsv`, and the fail-closed choice is kept.

This is not a loosening: a component in the return position is a returned value and cannot carry a lost write.

The three on-chain B hits of section 6, under the exact rule:

| hit | LLBC signature | result now |
|---|---|---|
| verifier 9002 `QM31.mul` | 2 inputs, `self: QM31` and `rhs: QM31`, both **by value**; no input holds a mutable borrow | the dropped value is the return value; no B candidate |
| Pool 27821 `vault.pool_v1_vault_token_account_address` | 2 inputs, `program_id: &Pubkey` and `pool: &Pubkey`, both **shared**; returns a 2-tuple | component 1 is part of the return value; no B candidate |
| verifier 14929 `external_linear_packed` closure `call_mut` | input 0 is `&mut` closure state, input 1 the argument tuple `(QM31,)` by value | Not "by value". The dropped `_` **is** the give-back of the real `&mut self`. It no longer hits because its only target is now the closure state `c`, which `call_once` does not use afterwards (excused). Before, the type rule also counted the by-value argument `q` as a target, because the closure's state type is a QM31, and `q1` escaped. |

Matching statistics (4dceeaab48e):

| | verifier | Pool |
|---|---|---|
| LLBC functions | 1316 | 975 |
| declarations matched | 907 | 654 |
| loop functions (type rule) | 314 | 74 |
| trait-implementation blocks (instances, not functions) | 183 | 107 |
| unmatched declarations | 0 | 0 |
| LLBC/Lean disagreements | 0 | 0 |

Every on-chain B candidate was decided by the LLBC (verifier 41, Pool 10); none needed the type rule. For the client,
78 were decided by the LLBC and 1 by the type rule. The counts are in the `count:` lines of
`results/gate-4/programs/*.summary.txt`. d78cbfaa403's Pool has 969 LLBC functions and 650 matched declarations, with
0 unmatched and 0 disagreements. The head's figures equal 4dceeaab48e's.

Results with `--llbc`:

| input | A | B | U | gate (ix) | LLBC/Lean disagreements |
|---|---|---|---|---|---|
| 4dceeaab48e verifier | 0 | 0 | 0 | **pass** | 0 |
| 4dceeaab48e Pool | 0 | 0 | 0 | **pass** | 0 |
| d78cbfaa403 verifier | 0 | 0 | 0 | **pass** | 0 |
| d78cbfaa403 Pool | 0 | 0 | 0 | **pass** | 0 |
| head 0e08c52c3ca verifier (Stream C's emission, finished) | 0 | 0 | 0 | **pass** | 0 |
| head 0e08c52c3ca Pool | 0 | 0 | 0 | **pass** | 0 |
| client p2-rb3 | 5 | 6 | 2 | FAIL | 2 |

The on-chain verdict is now PASS without hand classification.

Client: 13 hits, down from 15. The removed B hits are `derive_pool_v1_zero_factor_d` (`mem::take`: the dropped value
is the give-back of `d.0` into the dead local `d`) and the `external_linear_packed` closure (as on-chain). The B hits
that remain are give-backs of real `&mut` parameters: four `mem::take` on fields of the by-value `material` (the
field-insensitive rule), `zeroize(&mut self)`, and the timing record's `Vec::append`.

The client's two LLBC/Lean disagreements, reported and not resolved:
- **`RefCell::borrow_mut`** in the timing-record closure. The Lean result carries a backward function with codomain
  Unit, but the LLBC has no parameter holding a mutable borrow (`&self` on a `RefCell` with no region). This is the
  interior-mutability gap itself.
- **`prover.CHECK_TIMES.const.closure.as_fn`** has no LLBC function at its docstring span.

The planted `s1_refcell_borrow_mut` shows the same `borrow_mut` disagreement, in both forms.

Plants and mutants with `--llbc`: the plant table's verdicts are identical to Y1-gate-1 for all 76 rows. The gate
fires on every lossy shape and is quiet on every control. All 8 mutants fire with the expected rule. M4 (B on the
`&mut` field argument of `set_a`) is now decided by the LLBC, and M5 (a loop) by the type rule.

### 11.2 Rules C and D made binding: every listed on-chain call names a row of the program's own trust map

`fv_emit_gate_rulec_rows.py` maps every callee listed by rule C or rule D to a row of the program's own trust map(s).
The first version also borrowed rows from the Pool map for the verifier. Under that version (job Y1-gate-4, research
63f493135204, inventory kept in `rulec/inventory-63f493135204/`), the verifier failed on
`AccountInfo::try_lamports`, and rule D was reported only. Both points are superseded here.

The soundness lead then added the rows at research d5be496dbdf: try_lamports joined S2TrustedSdkBorrow (read side),
and a new row RuntimeLog covers sol_log. The verifier also got its own SDK map.

The current check uses each program's own maps only. Rule D is promoted into the same check, so a C or D callee with
no row fails. The maps, copied with blob ids in `rulec/inventory/`:
- **Verifier:** `ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv` (exact Rust path), then
  `ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv` (std items, matched after its `{impl}` normalisation).
- **Pool:** `ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv`.

Job Y1-crows-1 ran on the listings of Y1-gate-4. Tables are in `results/crows-1/`:

| program | 4dceeaab48e | d78cbfaa403 | head 0e08c52c3ca |
|---|---|---|---|
| verifier (11 C + 4 D callees) | pass | pass | pass |
| Pool (25 C + 4 D callees) | pass | pass | pass |

The planted case, the verifier listing against its std map alone, FAILS with 14 callees without a row
(`results/crows-1/planted-verifier-without-sdk-map.tsv`). The verifier's rows now include try_lamports →
S2TrustedSdkBorrow, sol_log → RuntimeLog, set_return_data → RuntimeReturnData, and write_zero_data /
write_lamports → AccountWriteBoundary, all from its own map.

### 11.3 Driver patch (not applied; Stream C's run on the head has finished, the driver was not touched)

`driver/fv_emit_job.sh.patch` is against `host/fv_emit_job.sh` 9943eced… (= `W/x7/bin`). It applies with `git apply`.
Stream C's copy (`W/sc-x7gates/x7/bin`, e91b20e5…) differs only in its output path, so the patch applies there too.

The patch adds, per program, step `g9-<P>` (the gate with `--llbc $O/<P>/charon/out.llbc` and the config's
`write_boundaries`) and step `g9c-<P>` (the rule C and D row check, verifier with its SDK map then the r2 map, Pool with
the Pool map). Their `gate (ix) …` and `gate (ix-C rows) …` lines join `gates.txt`, and a `: FAIL` there fails the
driver.

Files to place next to the script:
- `fv_emit_gate_backfn.py`
- `fv_emit_gate_rulec_rows.py`
- `fv_emit_gate_backfn_libtypes.tsv` (= `results/meta-all-1/lib/meta.tsv`)
- `trust/` (= `rulec/inventory/`, research d5be496dbdf): `ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv`,
  `ASPIS-EXTERNALS-TRUST-MAP-20261112-r2.tsv`, `ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv`

With that inventory both `g9c` steps pass. (Superseded for the verifier: section 14 replaces the r2 map with the
verifier's own STD map at research 0ab843154e4.)

### 11.4 Receipts

| attempt | command | exit | wall | peak RSS kB |
|---|---|---|---|---|
| Y1-gate-2, Y1-gate-3 | `y1_gate_job2.sh` | cancelled while queued (killed before a slot was taken, to update the gate's docstring); no output | - | - |
| Y1-gate-4 | `y1_gate_job2.sh y1/runs/gate-4 y1/runs/plant-1 y1/runs/meta-all-1` | 0 | 0:43.30 | 779,712 (cgroup peak 994,742,272 B, no memory event) |
| Y1-crows-1 | `y1_crows_job.sh y1/runs/crows-1 y1/runs/gate-4` (fv_emit_gate_rulec_rows.py e25df52d…) | 0 | 0:00.45 | 12,496 (cgroup peak 7,802,880 B, no memory event) |

Script hashes as run: fv_emit_gate_backfn.py 0d0a4163…, fv_emit_gate_rulec_rows.py 52b735b2…, y1_plant_table.py
bb2fd63c…, y1_mutants.py f6b7e58c…, y1_gate_job2.sh e3a903c0…. LLBC and Funs.lean hashes of every input are in
`results/gate-4/programs/inputs.sha256`. The cross-check against the elaborated-term walk still agrees for both
programs at both commits (`results/gate-4/cross-*.txt`).

## 12. Iterator walks the model cannot give back (lead, 15 November; privacy lead's section H)

Section H of the privacy lead's review (branch codex/pv-aspis-rev2b-20261112, commit d56f70c663e) names two shapes
that lose a write with this tool pair:
1. A std method other than next/next_back walking a mutable iterator: `nth_back`, `rposition`, `find`, `position`,
   `for_each`, `rfold`, `last`.
2. A forward walk of a generic `I: Iterator<Item = &mut u32>` taken by value.

### 12.1 Plants: second batch (y1_plant/, entries-2.txt; job Y1-plant2-1)

Eight functions `m1`..`m8` (constants 501..508) were emitted in both forms with the same flags as before. All Charon
exits were 0. All Aeneas exits were 0 except `m3_find` (exit 2: "lifetime constraint relating a higher-ranked
lifetime to a free lifetime", `core/src/slice/iter/macros.rs` 338). Tables: `results/plant2-1/`. In both forms:

| plant | write in the emitted Lean | gate ix (Lean, --llbc) | iii name scan | iii' (types) | iv' (types) | E rules (LLBC) |
|---|---|---|---|---|---|---|
| m1 `iter_mut().nth_back(0)` then write | passed to the give-back of an external axiom (`nth_back_back it1 (some 501)`) | quiet | 0 | pass | pass | **E1** |
| m2 `rposition(\|x\| { *x = ..; false })` | in the closure; the axiom's result does not consume it | quiet | 0 | pass | pass | **E1** (+E2) |
| m3 `find(..)` then write | rejected by Aeneas (no emission) | - | 0 | pass | pass | **E1** |
| m4 `position(\|x\| { *x = ..; false })` | in the closure, not consumed | quiet | 0 | pass | pass | **E1** |
| m5 `for_each(\|x\| *x = ..)` | in the closure, not consumed (`for_each` axiom `IterMut T -> F -> Result (IterMut T)`) | quiet | 0 | pass | pass | **E1** |
| m6 `rfold((), ..)` | in the closure; no iterator comes back | **U** | 0 | pass | pass | **E1** (+E2) |
| m7 `last()` then write | passed to the give-back of an external axiom | quiet | 0 | pass | pass | **E1** |
| m8 generic `I: Iterator<Item=&mut u32>` walked by value | lost (508 absent); the helper ignores the item | **U** (3-component pattern against the trait model's 2) | 0 | pass | pass | **E3** (strict also E2 on `into_iter`) |

The existing rules catch only m6 and m8, both through U, and none of iii, iii' or iv' fires on any of the eight.
Rule C lists nothing here: the axioms' arguments hold no opaque type.

### 12.2 New LLBC rules (fv_emit_gate_iterwalk.py)

The rules apply to every call in the body of a function of the inspected crates.

- **E1:** a call of an `Iterator` or `DoubleEndedIterator` method other than `next`/`next_back` on a mutable iterator,
  i.e. one whose Item or Self is or contains `&mut`, or is a std iterator type with `Mut` in its last name segment.
  This covers the callee's trait impl, its trait default, or a call through a trait clause.
- **E2:** a call that instantiates a type parameter of the callee with a type that is or contains `&mut`. That
  includes a Mut-named std iterator, and through the fields of the inspected crates' structs and closures. Two
  exemptions: the callee is an inspected function whose body the LLBC contains, or it is named in `--keeps`.
  (Section 13.1 adds a third, the mechanical shared-only rule.)
- **E3**, added because E2's own exemption leaves a gap: a call of `next`/`next_back` through a trait clause whose
  Item is or contains `&mut`. The library models the trait method as `Self -> Result (Option Item x Self)`, with no
  give-back, so every generic walk of a mutable iterator loses its write (m8, and G shape 5). E2 cannot see this,
  because it exempts the generic helper, whose body is in the LLBC.

`--keeps` is meant for library definitions shown in Y2's positive runs to keep the write. Y2 has not reported. So
`y1_keeps.txt` holds one entry on Y1's own evidence, for you to confirm: the blanket `IntoIterator::into_iter`
(the `for x in it` desugaring). It is the identity in the library (Iter.lean 193-199), and Y1's controls c1, c5, c7
and x4 keep their writes through it.

Plant results (job Y1-ixe-2, `results/ixe-2/plants/`, both forms identical; the full list is in
`results/ixe-2/plants/*.keeps.tsv`):
- Every lossy iterator plant fires: m1-m7 E1; m8 E3; the reversed shapes p1, p1b, p2, p3, p4 and x7 E1 and E2; p4b
  E2.
- Every control is quiet with the keeps file. Strict mode (no keeps) adds E2 on the forward `for` loops over
  IterMut, ChunksMut and RChunksMut (c1, c5, c7, x4). Those keep their writes, which is the cost of E2 without a keep
  list.
- The cell, pointer and Box plants are quiet. E rules are iterator rules only; the cells stay with rule C and iv'.

### 12.3 On-chain, head 0e08c52c3ca (Stream C's emission; LLBC f678d868… and e9cfa558…)

| program | E1 | E3 | E2 (strict = with keeps) |
|---|---|---|---|
| verifier | 0 | 0 | 2 |
| Pool | 0 | 0 | 18 |

No iterator walk of a mutable iterator: no E1 and no E3. The E2 hits involve only two callees. Both were classified
by hand after the run, and the rule was not changed:
- **`core::cell::{impl Deref for Ref}::deref` with `T = &mut [u8]`:** verifier `owned::snapshot`; Pool, 18 functions
  reading account data. This is the shared `Deref` of the read guard `try_borrow_data` returns
  (`Ref<&mut [u8]>`): a read, with no write possible through it. It is an external axiom under the trust row
  S2TrustedSdkBorrow.
- **`core::convert::{impl TryInto for T}::try_into` with `&mut [u64] -> &mut [u64; 416]`:** verifier
  `one_tx::base_lanes_tight`. The emitted Lean keeps the write: the library's `TryFromMutArraySlice.try_from`
  returns a backward function, which the body applies on the success path (`let s1 := try_from_back
  (core.result.Result.Ok array1)`). Gate ix A excuses only the error-path drop.

Neither is a lost write. Whether they become keeps entries is for you to decide: one is an SDK/std axiom (read
side), the other a library definition with a give-back. Until then, rule E2 does not pass on-chain as specified.
(Decided 15 November; see section 13: the deref hits are exempt by a mechanical rule, TryInto is a provisional keep.)

### 12.4 Second check: the privacy lead's typegate_llbc.py, unchanged

`pvtypegate/typegate_llbc.py`, sha256 e42fe740…, as in their H.1, run with no option except `--json`. Output:
`results/ixe-2/head/*.typegate.*`. Both programs exit 1.

| rule | verifier | Pool | what it fires on |
|---|---|---|---|
| 1, 1c, 1f (adaptor over a mutable iterator) | 0 | 0 | nothing |
| 2 (core::cell write method) | 0 | 0 | nothing |
| 4 (generic over `&mut` items) | 0 | 0 | nothing |
| E (Charon error) | 0 | 0 | nothing |
| 2b (cell-carrying value to a bodiless function) | 8 | 126 | AccountInfo, which contains `Rc<RefCell<..>>`, passed to SDK and std functions with no body: slice `index`/`len` over `[AccountInfo]`, `try_borrow_data`, `try_lamports`, `data_len`, `lamports`, `clone`, `invoke`, and the write boundaries. This is the account-handle class that rule C lists and the trust rows cover. |
| 2c (propagation of 2b to callers) | 4 | 107 | the handlers and dispatchers that pass AccountInfo on |
| 3 (raw pointer) | 2 | 2 | Charon's generated drop glue `impl Destruct for [T0]` (slice drop through `*mut T0`), not Aspis code |

No iterator or cell-write hit in either program, which agrees with E1/E3. Its 2b/2c lines are the account boundary,
already covered by rule C plus the trust rows.

### 12.5 Receipts

| attempt | command | exit | wall | peak RSS kB | cgroup peak B |
|---|---|---|---|---|---|
| Y1-plant2-1 | `y1_plant2_job.sh y1/runs/plant2-1 …/meta-all-1/lib/meta.tsv` | 0 | 0:30.33 | 163,864 | 77,389,824 |
| Y1-ixe-1 | `y1_ix_e_job.sh y1/runs/ixe-1 …` | 0; not used: a shell-quoting bug in the job script left the plant outputs empty (the head outputs equal Y1-ixe-2's); fixed | 0:21.68 | 415,732 | 452,227,072 |
| Y1-ixe-2 | `y1_ix_e_job.sh y1/runs/ixe-2 y1/runs/plant-1 y1/runs/plant2-1` | 0 | 0:31.72 | 415,576 | 442,630,144 |

No memory event. Script hashes as run: fv_emit_gate_iterwalk.py 38a57b80…, y1_keeps.txt 652c2830…,
y1_ix_e_job.sh c781f757…, y1_plant.sh 50fe04db…, y1_plant_table.py 0de3a157…, y1_plant2_job.sh 09a0729f….

Not wired into the driver: the E rules are not in the `fv_emit_job.sh` patch, and the on-chain E2 hits above would
fail it today. (Superseded: section 13.4 adds them.)

## 13. Keeps decisions (lead, 15 November): a mechanical exemption for E2, provisional keeps, typegate lines expected

### 13.1 Rule E2's shared-only exemption (replaces the name entry for `Ref<&mut [u8]>::deref`)

E2 now exempts a call when the callee has no `&mut` parameter and every occurrence of each instantiated type
parameter in the callee's LLBC signature, inputs and output, sits behind a shared reference. A `&mut` parameter means
a `&mut` or `*mut` anywhere in an input type (inside references, ADT arguments, arrays and slices). Between that shared
reference and the type variable there may be no
interior-mutability type (`UnsafeCell`, `Cell`, `RefCell`, `RefMut`, `OnceCell`, `LazyCell`, `SyncUnsafeCell`,
`Mutex`, `RwLock`, `OnceLock`, `LazyLock`, `AtomicPtr`), and any other constructor that mentions the variable counts as
not shared. No callee is named. The decision order for an E2 candidate is:
1. the inspected-body exemption;
2. a keeps entry (printed as `KEEP` with its status);
3. the shared-only rule (printed as `EXEMPT-SHARED`);
4. otherwise an E2 hit.

### 13.2 Provisional keeps

`y1_keeps.txt` now holds two entries, each with a status column, and no entry without Y2 evidence:
- the blanket `IntoIterator::into_iter`;
- `TryInto` for `&mut [T] -> &mut [T; N]`: `core::convert::{impl TryInto for T}::try_into<&mut [slice], &mut [array],
  core::array::TryFromSliceError>`, an entry limited to that instantiation.

Both have the status `evidence: Y1 reading, pending Y2`. A pass that used an entry prints `pass (provisional: <n> keeps
entries pending Y2 used: …)` and a `# keep used: <name> (<calls>); status: …` line, so gates.txt shows it.

### 13.3 Results

**Plants, third batch** (`y1_plant/entries-3.txt`, both forms; job Y1-ixe2-2, `results/ixe2-2/`). The callees are
generic helpers in a separate crate `ext_y1_opaque`, instantiated with `T = &mut u32`:

| plant | callee signature | expected | E gate |
|---|---|---|---|
| m9 `m9_shared_generic` | `peek<T>(x: &T) -> usize` | exempt | `EXEMPT-SHARED ext_y1_opaque::peek<&mut ?>`, pass |
| m10 `m10_byvalue_generic` | `take_val<T>(x: T) -> usize` | E2 | **E2** `take_val<&mut ?>`, FAIL |
| m11 `m11_shared_with_mut_param` | `peek_and_poke<T>(x: &T, y: &mut u32) -> usize` | E2 | **E2** `peek_and_poke<&mut ?>`, FAIL |

Gate ix (A/B/U on the Lean) is quiet on all three. These plants test E2's classification only. Whether the emitted
Lean keeps m11's write through `y` was not checked.

The first emission of this batch (Y1-ixe2-1) did not test the rule. The helper crate was then named
`y1_plant_opaque`, which starts with the inspection prefix `y1_plant`. Charon 0.1.315 extracts the generic helpers'
bodies into the LLBC, as it does for core's generic functions. So all three calls were exempt by the inspected-body
rule, and m10 and m11 did not fire (`results/ixe2-1/plants/*-m9*`, `*-m10*`, `*-m11*`). The gate was not changed.
The crate was renamed outside the prefix, as core and std are outside `aspis_` on-chain, and only this batch was
emitted again.

**Earlier plants** (Y1-ixe2-1, the gate 586f2179… with the new keeps file, on every LLBC of Y1-plant-1 and
Y1-plant2-1): the same hit lines as Y1-ixe-2 in all 92 tables. The only change is in the detail text, which now
prints the instantiation. Every lossy iterator plant still fires; every control is quiet. The controls c1, c5, c7 and
x4, and the lossy plants that also call it, use the into_iter keep and print as provisional.

**On-chain, head 0e08c52c3ca** (Y1-ixe2-1; verifier LLBC f678d868…, Pool e9cfa558…):

| program | with y1_keeps.txt | with an empty keeps file | EXEMPT-SHARED (lines; calls) |
|---|---|---|---|
| verifier | pass (provisional: TryInto keep used once, in `one_tx::base_lanes_tight`) | FAIL, 1 E2 (the TryInto call) | 1; 3 |
| Pool | pass | pass | 18; 41 |

The shared-only rule exempts 19 lines in all, and every one of them is
`core::cell::{impl Deref for core::cell::Ref}::deref<&mut [slice]>`. These are exactly the 19 hit lines of section
12.3 (verifier `owned::snapshot`, Pool 18 functions). The rule exempts no other on-chain call. E1 and E3 stay at 0.

### 13.4 Driver

Step `g9e-<P>` runs `fv_emit_gate_iterwalk.py $O/<P>/charon/out.llbc aspis_ --keeps
$B/fv_emit_gate_iterwalk_keeps.txt --label <P>` into `gates/ix-e-<P>.txt` (keeps file = `y1_keeps.txt`). The driver
has not run with the patch. Run by hand on the head emission's LLBCs (above), E2 passes on-chain except for the
provisional TryInto keep (verifier), and passes outright on the Pool. A driver run would therefore print `gate (ix-E)
verifier: pass (provisional: …)` in gates.txt.

### 13.5 Typegate rules 2b, 2c and 3 are expected on-chain, not hits

The privacy lead's `typegate_llbc.py` (section 12.4) fires rules 2b and 2c on both on-chain programs, and rule 3 on
both. These lines are expected and are recorded here, not as hits:
- **2b, 2c:** AccountInfo (which holds `Rc<RefCell<..>>`) passed to bodiless SDK or std functions, and the callers
  that pass it on. This is the account boundary that rule C lists and the trust rows cover (S2TrustedSdkBorrow, the
  write boundary, invoke).
- **3:** Charon's generated drop glue for slices (`impl Destruct for [T0]` through `*mut T0`), which is not Aspis code.

An iterator or cell-write rule (1, 1c, 1f, 2, 4) or an E line there would still be a hit.

### 13.6 Receipts

| attempt | command | exit | wall | peak RSS kB | cgroup peak B |
|---|---|---|---|---|---|
| Y1-ixe2-1 | `y1_ix_e_job2.sh y1/runs/ixe2-1 y1/runs/plant-1 y1/runs/plant2-1 …/meta-all-1/lib/meta.tsv` (75b98745…) | 0; the third batch in it did not test the rule (13.3) | 0:20.68 | 411,532 | 455,204,864 |
| Y1-ixe2-2 | `y1_ix_e_job3.sh y1/runs/ixe2-2 …/meta-all-1/lib/meta.tsv` (7cc14ac2…) | 0 | 0:15.93 | 154,660 | 54,353,920 |

No memory event. Script hashes as run: fv_emit_gate_iterwalk.py 586f2179…, y1_keeps.txt 667267c2…, y1_plant.sh
0f0a3abe…. Plant sources are hashed in `results/ixe2-2/inputs.sha256` and `results/ixe2-2/plant3/src.sha256`, and the
plant LLBCs in `results/ixe2-2/llbc.sha256` (the LLBCs themselves are not kept).

## 14. Check C2: every externals.tsv row maps to a row of the program's own trust maps (lead, 15 November)

The lead asked for an independent check (the soundness lead asked for one) that every row of each program's
`externals.tsv` maps to a row of the soundness lead's maps. That file is the externals table the X7 driver writes
from the emission. The check covers both functions and types. `fv_emit_gate_extmap.py` does this. It is written
from the externals table and the map files only, and it does not reuse the rule C row check.

### 14.1 Matching

A path is tried exactly first. Otherwise the same normalisation is applied on both sides:
- **N1:** each top-level brace group `{..}` becomes `{impl}`, the abbreviation the r2 map used.
- **N2:** a trait impl group `{impl Trait<..> for path::Type<..>}` becomes the last segment of its self type, a form
  some r2 rows used. It applies only when every group of the path converts.

A map cell is first cut at a parenthetical note outside braces and split at `, ` outside braces (one r2 row lists
several types). Map rows whose trust_row is `-` or empty are ignored. Each output row says whether its match was exact
or names the normalised key. A normalised match is weaker than an exact one, because an r2 `{impl}` row covers every
impl of that method in the module. Three examples:

| externals.tsv path | candidates after N1 / N2 | map row it met (historical run) |
|---|---|---|
| `core::cell::{impl core::ops::deref::Deref<T> for core::cell::Ref<'_0, T>}::deref` | `core::cell::{impl}::deref` / `core::cell::Ref::deref` | r2 `core::cell::{impl}::deref` (N1) |
| `core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::any` | `core::slice::iter::{impl}::any` / `core::slice::iter::Iter::any` | r2 `core::slice::iter::Iter::any` (N2) |
| `core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::ne` | `core::array::equality::{impl}::ne` / none (self type `[T]` has no name) | r2 `core::array::equality::{impl}::ne` (N1) |

### 14.2 Results (job Y1-c2-1; maps of research 0ab843154e4, unchanged at research 7dc89c5a97f)

Maps, copied with git blob ids in `rulec/inventory/`:
- **Verifier:** `ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv` and `ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv`. The STD map
  supersedes r2 for the verifier.
- **Pool:** `ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv`.

The inventory read at d5be496dbdf moved to `rulec/inventory-d5be496dbdf/`.

| program | 4dceeaab48e | d78cbfaa403 | head 0e08c52c3ca |
|---|---|---|---|
| verifier: 50 rows (42 functions, 8 types) | pass, all 50 exact | pass, all 50 exact | pass, all 50 exact |
| Pool: 69 rows (60 functions, 9 types) | pass, all 69 exact | pass, all 69 exact | pass, all 69 exact |

The verifier's externals.tsv is byte-identical at the three commits (fdfa09bf…). The Pool's is identical at 4dceeaab48e
and the head (661923c5…), and differs at d78cbfaa403 (c5a126da…). With the current maps, no row needs the
normalisation.

The rule C/D row check (`fv_emit_gate_rulec_rows.py`, unchanged) was rerun in the same job with these maps, so the
verifier now uses SDK + STD instead of SDK + r2. Both programs pass at all three commits (`results/c2-1/*.c-rows.tsv`).

### 14.3 The planted case from real history: the verifier against the maps of research d5be496dbdf (SDK + r2)

`results/c2-1/historical-d5be496dbdf-verifier.c2.tsv`: **FAIL, 3 rows without a trust row** (29 exact, 18 by
normalisation):
1. `core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual`
2. `alloc::boxed::convert::{impl core::convert::TryFrom<alloc::boxed::Box<[T]>, alloc::boxed::Box<[T]>> for alloc::boxed::Box<[T; N]>}::try_from`
3. `core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq`

The first two are the rows the soundness lead added at 0ab843154e4. The third was not in the lead's expected two.
r2 has no row for Option's `PartialEq::eq` under any form: its only `core::option` rows are `{impl}::branch` and
`{impl}::copied`. So this is a real missing row, not a normalisation miss. The new STD map covers it
(`CoreArraySliceOps (HM-D)`, note "no Aspis caller in the LLBC (called from std/SDK code or a trait instance)"). That
note explains why a check over Aspis call sites could not see it, while the externals table does. The check therefore
finds those two rows plus this one at d5be496dbdf, and none at the research head.

### 14.4 Driver

Steps `g9c2-verifier` and `g9c2-pool` run after `st tables-pool`, because externals.tsv is written by the tables step.
They use the same `trust/` maps as `g9c-<P>` and write `gates/ix-c2-<P>.txt`, whose `gate (ix-C2 externals) …` line
joins `gates.txt`. `g9c-verifier` now takes `--map trust/ASPIS-VERIFIER-SDK-TRUST-MAP-20261114.tsv --map
trust/ASPIS-VERIFIER-STD-TRUST-MAP-20261115.tsv`. `trust/` is `rulec/inventory/`, research 0ab843154e4. The patch
still applies with `git apply` to `host/fv_emit_job.sh` 9943eced… and reproduces `driver/fv_emit_job.sh`
(b5ed419e…; patch be51d4a5…).

### 14.5 Receipts

| attempt | command | exit | wall | peak RSS kB | cgroup peak B |
|---|---|---|---|---|---|
| Y1-c2-1 | `y1_c2_job.sh y1/runs/c2-1 y1/runs/gate-4` (fv_emit_gate_extmap.py 0c62f7f3…, fv_emit_gate_rulec_rows.py e25df52d…) | 0 | 0:00.43 | 12,672 | 9,162,752 |
| local (Mac, no slot; python 3.12.0) | the same seven C2 runs on copies of the six externals tables (`results/c2-2-local/externals/`, same hashes) with fv_emit_gate_extmap.py 9bd6a83b…, which adds the exact/normalised column and counts | 0 | <1 s | - | - |

No memory event. The local rerun gives the same rows, matched rows and verdicts as Y1-c2-1 (first six columns
identical). Only the match column and the count line are new. Input hashes are in `results/c2-1/inputs.sha256`,
`results/c2-1/externals.sha256` and `results/c2-2-local/inputs.sha256`.

## 15. Round 2f emission (lead, 15 November)

The emission is round 2f's own: branch aspis/r2f-cpi-read-20261114, 17ac974ab2e, at `W/r2f/x7/runs/r2f-17ac974ab2e`
(read only). The maps are those of research a1c9c03137c, copied with blob ids in `rulec/inventory-r2f-a1c9c03137c/`:
- **Pool:** `ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv` (72 rows).
- **Verifier:** the SDK and STD maps, unchanged.

Job Y1-r2f-1 (`y1_r2f_job.sh`; outputs in `results/r2f-1/`, emission hashes in `results/r2f-1/emission.sha256`) ran
Y1's own copies of the gates. Gate ix used `--llbc` and Y1's library table, with the boundary list from the r2f
config's `write_boundaries`.

| program | gate ix (A/B/U) | rules C/D rows | E rules | check C2 |
|---|---|---|---|---|
| verifier | pass | pass | pass (provisional: the TryInto keep, as at the head) | pass, 50 of 50 exact |
| Pool | pass | pass (33 callees) | pass | pass, 72 of 72 exact (63 functions, 9 types) |

The verifier's Funs.lean is the head's (9d3a2bea…), and its externals.tsv is unchanged (fdfa09bf…).

**The three CPI read boundaries** (`account_write.invoke_copy_v1`, `invoke_copy_two_v1`, `invoke_signed_copy_two_v1`;
the config's `cpi_read_boundaries`):
- They are the only new rows of the Pool's externals.tsv; 69 head rows plus 3 gives 72.
- Gate ix lists each under rule C, with 2 call sites each.
- In both the C/D row check and C2, each resolves exactly to its new row, `RuntimeCpi + S2TrustedSdkBorrow`.

**Classes, compared with the head 0e08c52c3ca:**
- **Gate classification:** no other Pool callee changed rule or row. The read-side call counts fell, because those
  reads now go through the boundaries: `Ref::deref` 32 to 25, `try_borrow_data` 32 to 25, `data_len` 22 to 11,
  `data_is_empty` 7 to 5, `lamports` 5 to 3. The E2 shared-only exemptions are still all `Ref<&mut [u8]>::deref`
  (16 Pool lines and 1 verifier line, against 18 and 1 at the head). Three Pool functions now have such a read
  (`account_data_or_empty_v1`, `zeroed_values_of_account_v1`, `account_copy_v1`), and five no longer do
  (`require_program_owned_zeroed`, `authenticate_verifier_selection_v1` and `_v2`, `validate_exact_deposit_delta_v1`,
  `validate_exact_withdrawal_delta_v1`).
- **Map level:** two existing rows have a different trust row in the r2f map than in the Pool map of research
  0ab843154e4. C2 passes either way, because it checks only that a row exists.
  - **Option `PartialEq::eq`:** CoreOptionResultCombinators (HM-C) becomes CoreArraySliceOps (HM-D). This matches the
    verifier's STD map.
  - **`solana_sysvar::rent::{impl Sysvar for Rent}::get`:** "RuntimeRent (new runtime row) / SDK Rent methods" becomes
    RuntimeClockSlotBinding, with the note "existing". This looks like a regeneration slip. The `solana_rent::Rent`
    type row stays RuntimeRent, and ASPIS-TRUST-ROWS describes RuntimeRent as covering `Rent::get` at dispatch. It is
    for the soundness lead to confirm or correct. The Pool map of the frozen line, `…-20261114.tsv` at a1c9c03137c,
    keeps RuntimeRent for it and only appends the three boundary rows.

Receipt: Y1-r2f-1, exit 0, wall 0:10.63, peak RSS 421,836 kB, cgroup peak 423,964,672 B, no memory event, slot 1.
Scripts as run: fv_emit_gate_backfn.py 0d0a4163…, fv_emit_gate_iterwalk.py 586f2179…,
fv_emit_gate_rulec_rows.py e25df52d…, fv_emit_gate_extmap.py 9bd6a83b…, y1_keeps.txt 667267c2…, y1_r2f_job.sh
9b29b31b…. All inputs are hashed in `results/r2f-1/inputs.sha256`. The r2f Pool externals.tsv (5b297a1d…) is copied
to `results/r2f-1-local/`.

## 16. Trust maps v2 and check C3 (lead, 15 November)

Both class changes found in section 15 were slips from one bug: the regeneration matched on crate plus last path
segment. The soundness lead fixed it at research dc146b86e44:
- a full-path classifier, `aspis_trust_classify.py`;
- `ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv`, one verifier map for std, SDK and runtime, which supersedes the STD
  and SDK maps;
- the regenerated r2f Pool map;
- `ASPIS-TRUST-MAP-CHANGELOG.md`.

All of these are copied with blob ids in `rulec/inventory-v2-dc146b86e44/`. Job Y1-c3-1 (`y1_c3_job.sh`, outputs in
`results/c3-1/`) ran the checks below.

### 16.1 C2 and the rule C/D rows with the v2 maps

Verifier with the v2 map; Pool with the regenerated r2f Pool map. C/D listings are from Y1-gate-4 (head) and
Y1-r2f-1 (r2f).

| emission | verifier C2 | verifier C/D rows | Pool C2 | Pool C/D rows |
|---|---|---|---|---|
| head 0e08c52c3ca | pass, 50 of 50 exact | pass | pass, 69 of 69 exact | pass |
| r2f-17ac974ab2e | pass, 50 of 50 exact | pass | pass, 72 of 72 exact | pass |

### 16.2 Check C3 (fv_emit_gate_changelog.py)

C3 compares two consecutive versions of a program's map(s).
- **Items:** every row of the program's externals.tsv, looked up in each version exactly as C2 does, plus any map row
  that matches no externals row. An item with no row has the class NONE, so a row that appears or disappears counts as
  a class change.
- **Class:** the trust-row names in the cell, that is CamelCase identifiers, HM-x codes, FLAG and NONE outside
  parentheses. Annotations are ignored: `CoreIteratorAny (new, HM-B class)` and `CoreIteratorAny` are one class.
  `TrustedStd / HM-B types` and `TrustedStd` are two.
- **Rule (a):** every class change must be matched by an entry of the changelog section for that version.
- **Rule (b):** every entry naming this program must match a cell that actually changed, in class or label.
- **Matching an entry to an item:** the identifiers of the entry's item text must occur in order in the item's path.
  `(type)` restricts the match to types. Every name in the entry's old and new labels must occur in the old and new
  cells.

Runs on the history. The verifier's externals table is the same at every commit. For the Pool, the r2f table is used,
which holds the head's 69 rows and the 3 boundaries.

| program | transition | changelog section | result |
|---|---|---|---|
| verifier | d5be496dbdf (SDK + r2) to 0ab843154e4 (SDK + STD) | none (before the changelog) | backfill: 4 undocumented class changes |
| verifier | 0ab843154e4 to a1c9c03137c | none | no change (same files) |
| verifier | a1c9c03137c to v2 | "v2 maps" | **pass**: 5 class changes, all listed; 5 entries, all matched; 4 label-only changes |
| Pool | d5be496dbdf to 0ab843154e4 | none | no change (same file) |
| Pool | 0ab843154e4 (20261114 map) to a1c9c03137c (first r2f map) | none | backfill: 5 undocumented class changes |
| Pool | a1c9c03137c (first r2f map) to v2 (r2f map regenerated) | "v2 maps" | **pass**: 3 class changes, all listed; 4 entries, all matched (from_utf8 is a listed label change); 22 label-only changes |
| Pool | the 20261114 map file, 0ab843154e4 to dc146b86e44 | none | backfill: 3 (the boundary rows appended at 5e7c87609b8) |
| planted | first r2f map to the v2 Pool map with `program::invoke` RuntimeCpi changed to SdkInstructionBuilders, unlisted | "v2 maps" | **FAIL**, 1 unlisted class change (exactly the planted row) |
| planted | first r2f map to v2, changelog with an added entry `Pool, solana_rent::Rent (type), RuntimeRent -> TrustedStd` | "v2 maps" (planted file) | **FAIL**, 1 entry without a change (exactly the planted entry) |

Only the v2 transitions count toward pass or fail, as the soundness lead asked. The plants are in `y1_c3_plant/`, with
`NOTE.txt`.

**Undocumented class changes, for backfill** (row, old class, new class, the two versions):

| # | program | row | old class | new class | from | to |
|---|---|---|---|---|---|---|
| 1 | verifier | `core::option::{impl PartialEq<Option<T>> for Option<T>}::eq` | no row | CoreArraySliceOps (HM-D) | d5be496dbdf (r2) | 0ab843154e4 (STD-20261115) |
| 2 | verifier | `core::option::{impl FromResidual<Option<!>> for Option<T>}::from_residual` | no row | CoreOptionResultCombinators (HM-C) | d5be496dbdf | 0ab843154e4 |
| 3 | verifier | `core::result::{impl Clone for Result<T, E>}::clone` | CoreOptionResultCombinators (HM-C) | TrustedStd | d5be496dbdf | 0ab843154e4 |
| 4 | verifier | `alloc::boxed::convert::{impl TryFrom<Box<[T]>, Box<[T]>> for Box<[T; N]>}::try_from` | no row | AllocatorABICompilerSourceToELF + TrustedStd | d5be496dbdf | 0ab843154e4 |
| 5 | Pool | `core::option::{impl PartialEq<Option<T>> for Option<T>}::eq` | CoreOptionResultCombinators (HM-C) | CoreArraySliceOps (HM-D) | 0ab843154e4 (20261114 map) | a1c9c03137c (first r2f map) |
| 6 | Pool | `solana_sysvar::rent::{impl Sysvar for Rent}::get` | RuntimeRent | RuntimeClockSlotBinding | 0ab843154e4 | a1c9c03137c |
| 7-9 | Pool | `aspis_pool::account_write::invoke_copy_v1`, `invoke_copy_two_v1`, `invoke_signed_copy_two_v1` | no row | RuntimeCpi + S2TrustedSdkBorrow | 0ab843154e4 | a1c9c03137c (first r2f map); also appended to the 20261114 map file at 5e7c87609b8 |

Changes 3, 5 and 6 are the collision slips that v2 reverts (the changelog lists the reversals). Change 1 is the row
the STD rebuild added under HM-D, which v2 moves to HM-C.

**A note on the 20261114 map file.** The frozen-line file `ASPIS-POOL-EXTERNALS-TRUST-MAP-20261114.tsv` is still at
blob a2786d5b in dc146b86e44. It differs from the regenerated r2f Pool map in class in one row, `MaybeUninit`: FLAG
there, NONE in v2. All its other differences are labels. The driver no longer uses it (16.3).

C3 compares map versions, not an emission, so it is not a driver step. Every class change is now required to have
a changelog entry, including rows added or removed. Its output for each future map version can be attached to that
research commit.

### 16.3 Driver patch

`trust/` = `rulec/inventory-v2-dc146b86e44/`. Steps `g9c-verifier` and `g9c2-verifier` take
`--map trust/ASPIS-VERIFIER-TRUST-MAP-4dceeaab48e-v2.tsv` only. `g9c-pool` and `g9c2-pool` take
`--map trust/ASPIS-POOL-EXTERNALS-TRUST-MAP-r2f-17ac974ab2e.tsv`, which covers the head's 69 rows and round 2f's 72.
The patch applies with `git apply` to `host/fv_emit_job.sh` 9943eced… and reproduces `driver/fv_emit_job.sh`
(7f5b9012…; patch 6d14916c…).

Receipt: Y1-c3-1, exit 0, wall 0:00.82, peak RSS 13,024 kB, cgroup peak 8,851,456 B, no memory event, slot 2.
Scripts as run: fv_emit_gate_changelog.py 7dc51c4e…, y1_c3_job.sh fb7a5a81…, fv_emit_gate_extmap.py 9bd6a83b…,
fv_emit_gate_rulec_rows.py e25df52d…. All inputs are hashed in `results/c3-1/inputs.sha256` and
`results/c3-1/c2/emission.sha256`. Before the host run, C3 was also run locally on the same files with the same
verdicts.

## 17. C3 over the full history with the backfilled changelog (lead, 15 November)

At research 014eb9e0101 the soundness lead did three things. Copies with blob ids are in
`rulec/inventory-014eb9e0101/`; the r2f Pool map and the v2 verifier map are unchanged.
- **Backfill:** all nine pre-v2 changes were added to `ASPIS-TRUST-MAP-CHANGELOG.md` (section "Backfill").
- **Superseded file:** the 20261114 Pool file is marked superseded, by a `#` line before its header.
- **Strict reading adopted:** a row that appears or disappears gets an entry.

Every transition now counts.

The backfill table is laid out differently from the v2 table, so C3's entry reading was changed, and then everything
was rerun, plants included. The changes:
- columns are found by header name;
- an optional transition column is read, where `same` repeats the row above, and `--transition` selects entries by
  it;
- an item cell may list several items, and each must match a change;
- `no row` reads as NONE;
- map files may start with `#` lines.

Item matching also changed. It no longer uses identifier order, because the backfill writes `Option PartialEq::eq`
(type before trait) for `core::option::{impl PartialEq<Option<T>> for Option<T>}::eq`. Instead the entry's last
identifier must be the path's last identifier, and its other identifiers must all occur in the path. Rules (a) and
(b) are unchanged.

Job Y1-c3-2 (`y1_c3_job2.sh`; outputs in `results/c3-2/`):

| program | transition | changelog section (entries) | result |
|---|---|---|---|
| verifier | d5be496dbdf (SDK + r2) to 0ab843154e4 (SDK + STD) | Backfill, transition "r2 (d5be)" (4) | pass: 4 class changes, all listed; 4 entries matched |
| verifier | 0ab843154e4 to a1c9c03137c | none (0) | pass: no change |
| verifier | a1c9c03137c to dc146b86e44 (v2) | v2 maps (5) | pass: 5 class changes listed; 5 entries matched |
| verifier | dc146b86e44 to 014eb9e0101 | none (0) | pass: no change |
| Pool | d5be496dbdf to 0ab843154e4 | none (0) | pass: no change |
| Pool | 0ab843154e4 (20261114 map) to a1c9c03137c (first r2f map) | Backfill, transition "first r2f map" (3: #5, #6, #7-9) | pass: 5 class changes listed; 3 entries matched |
| Pool | a1c9c03137c to dc146b86e44 (r2f map regenerated) | v2 maps (4) | pass: 3 class changes listed; 4 entries matched |
| Pool | r2f map, dc146b86e44 to 014eb9e0101 | none (0) | pass: no change |
| Pool | 20261114 file, 0ab843154e4 to a1c9c03137c (rows appended) | Backfill, transition "20261114 file" (1: #7-9) | pass: 3 class changes listed; 1 entry matched |
| Pool | 20261114 file, a1c9c03137c to 014eb9e0101 (superseded marker) | none (0) | pass: no change |
| planted | v2 Pool map with `program::invoke` changed and unlisted | v2 maps | FAIL, 1 unlisted (the planted row) |
| planted | changelog with an entry for a change that did not happen | v2 maps | FAIL, 1 entry without a change (the planted entry) |
| planted | backfilled changelog without entry 3 (verifier Result `Clone::clone`) | Backfill | FAIL, 1 unlisted (exactly that row) |

The third plant was added for this run (`y1_c3_plant/NOTE.txt`). It shows that the counted pre-v2 transitions have
teeth.

Receipt: Y1-c3-2, exit 0, wall 0:00.68, peak RSS 13,024 kB, cgroup peak 8,646,656 B, no memory event, slot 4.
Scripts as run: fv_emit_gate_changelog.py 015c90ba…, y1_c3_job2.sh e169e648…; inputs hashed in
`results/c3-2/inputs.sha256`. A local run of the same job on the same files gave the same last lines.

## 18. C3 matching tightened against the Rent/Clock `get` collision (lead, 15 November)

The lead pointed out a weakness in section 17's rule. Pinning the last name and requiring the other names somewhere
is close to the crate-plus-last-segment matching that caused the soundness lead's collision bug: both `Sysvar::get`
rows end in `get`. The section 17 rule did require every other name of the entry to occur in the path, so "Rent
Sysvar::get" could not reach the Clock row by name. But an entry naming only `get` would reach both rows, and only the
labels could then pick one. C3 now resolves each entry item by name alone:
- **(a)** A row is a candidate when every named component of the entry item occurs in the row's path, as a segment
  or inside the impl text. Order is free and stop words are dropped. The entry's last component must also be the
  path's last segment.
- **(b)** Exactly one changed row may be a candidate. Two or more fail as ambiguous, and labels never choose between
  candidates. The single candidate's cells must then match the entry's old and new labels; a mismatch fails the entry.
  A class change counts as listed only when it is the resolved row of some entry item.

The collision plants are in `y1_c3_plant/` (see NOTE.txt). Both `Sysvar::get` rows of the v2 r2f Pool map are
changed to the same class, Rent's from RuntimeRent and Clock's from RuntimeClockSlotBinding, both to TrustedStd, so
the labels cannot tell them apart:

| changelog | result |
|---|---|
| one entry, `solana_sysvar Rent::get` | resolves to the Rent row only; the Clock row FAILs as unlisted (gate FAIL, 1 unlisted) |
| entries for Rent and Clock | pass; each resolves to its own row |
| one entry naming just `get` | FAIL: ambiguous, 2 changed rows; both rows unlisted (2 unlisted, 1 entry without a change) |

Full history rerun (job Y1-c3-3, `results/c3-3/`): the ten transitions of section 17 all pass. Every entry item
resolves to exactly one row, and no entry is ambiguous. The three earlier plants still FAIL as before, and the three
collision plants give the table above.

Receipt: Y1-c3-3, exit 0, wall 0:00.84, peak RSS 13,024 kB, cgroup peak 8,482,816 B, no memory event, slot 4.
Scripts as run: fv_emit_gate_changelog.py e0d5f980…, y1_c3_job2.sh 1262eb92… (Y1-c3-2 ran its earlier text,
e169e648…, without the collision plants). A local run gave the same verdicts.

## 19. The consolidated X7 driver for the final head (lead, 15 November)

The driver, its gate table, the change accounting and the runs are recorded in `../host-final/README.md`. It merges:
- R2F's scripts;
- this lane's gate (ix) steps;
- Y3's gate (v) patches;
- F3's deposit-decoder gate;
- Y2's library-writes gate, for the verifier and Pool;
- a new borrow-confinement step (xi).

The host copy is `W/y1/final-bin`; the pin run used the byte copy `W/y1/final-bin-pin1`. Records of the runs are in
`results/final-rehearsal-1/`, `results/final-rehearsal-2/`, `results/final-borrowplant/`, `results/final-vfrozen-1/` and
`results/final-pin-677d4b17d78/`, with receipts under `receipts/Y1-final-*`, `Y1-borrowplant-1`, `Y1-vfrozen-1` and
`Y1-llbc-cmp-*`. The scripts used are:
- `y1_tree.sh`: W/fv_frz_tree.sh with its temporary directory under W/y1;
- `y1_borrowplant.sh`;
- `y1_vplants/` (Y3's frozen-source plants);
- `y1_final_run.sh`: the phased launcher;
- `y1_llbc_cmp.py`, `y1_llbc_diffpaths.py` and `y1_llbc_job*.sh`.

The keeps file `y1_keeps.txt` is now confirmed by Y2: cases a12 and e01-e04, so gate (ix-E) no longer prints
provisional. C3 also reads the round 2h changelog layout (`row`, `change`, `class`).

Results of the pin's gate run (aspis-next 677d4b17d78, fresh emission):
- **Gates:** every gate passes. The SBF stack offsets are the same as the frozen build's.
- **Emission:** the Lean emission (Funs, Types, both templates, externals) of both programs is byte-identical to F3's
  80a44547ef4 emission, and so are both ELFs.
- **LLBC:** it differs only in Charon's recorded paths, and on the Pool in the embedded text of lib.rs and one doc
  comment, 677d4b17d78's own change.

## Files

`fv_emit_gate_backfn.py` (the gate), `fv_emit_gate_rulec_rows.py` (rule C rows), `y1_plant/` and `y1_plant.sh`
(plants), `y1_plant_table.py`, `y1_mutants.py`, `y1_meta.lean`, `y1_meta.sh` and `y1_meta_all.sh` (Lean companion
and library dump), `y1_crosscheck.py`, `y1_lib_table.py`, `y1_gate_job.sh` (first run), `y1_gate_job2.sh` (follow-up
run), `y1_crows_job.sh` (row check), `fv_emit_gate_iterwalk.py`, `y1_keeps.txt`, `y1_ix_e_job.sh`,
`y1_plant2_job.sh` and `pvtypegate/` (section 12), `y1_ix_e_job2.sh`, `y1_ix_e_job3.sh`, `y1_plant/opaque/` and
`y1_plant/entries-3.txt` (section 13), `fv_emit_gate_extmap.py` and `y1_c2_job.sh` (section 14), `y1_r2f_job.sh` (section 15),
`fv_emit_gate_changelog.py`, `y1_c3_job.sh` and `y1_c3_plant/` (section 16), `y1_c3_job2.sh` and
`rulec/inventory-014eb9e0101/` (section 17), `driver/` (patched
job script and patch), `rulec/inventory/` (trust inventory, research 0ab843154e4), `rulec/inventory-d5be496dbdf/` (as
read for Y1-crows-1 and the C2 historical case), `rulec/inventory-r2f-a1c9c03137c/` and `rulec/inventory-v2-dc146b86e44/`
(sections 15 and 16; the driver's trust/ is the latter) and `rulec/inventory-63f493135204/` (as read for Y1-gate-4),
`results/` (gate-1, gate-4, crows-1, ixe-2, ixe2-1, ixe2-2, c2-1, c2-2-local, r2f-1, r2f-1-local, c3-1, c3-2, c3-3, meta-all-1, plant-1 and plant2-1 outputs
and hashes; LLBCs replaced by their hashes), `receipts/`.
