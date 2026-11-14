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
all three commits against research d5be496dbdf; and the driver patch.)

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

With that inventory both `g9c` steps pass.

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

## Files

`fv_emit_gate_backfn.py` (the gate), `fv_emit_gate_rulec_rows.py` (rule C rows), `y1_plant/` and `y1_plant.sh`
(plants), `y1_plant_table.py`, `y1_mutants.py`, `y1_meta.lean`, `y1_meta.sh` and `y1_meta_all.sh` (Lean companion
and library dump), `y1_crosscheck.py`, `y1_lib_table.py`, `y1_gate_job.sh` (first run), `y1_gate_job2.sh` (follow-up
run), `y1_crows_job.sh` (row check), `driver/` (patched job script and patch), `rulec/inventory/` (trust inventory,
research d5be496dbdf) and `rulec/inventory-63f493135204/` (as read for Y1-gate-4), `results/` (gate-1, gate-4,
crows-1, meta-all-1, plant-1 Lean outputs and hashes), `receipts/`.
