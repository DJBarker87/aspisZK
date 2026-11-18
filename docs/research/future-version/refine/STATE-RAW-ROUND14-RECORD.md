# STATE-RAW round 14 — ASQ8 classification completeness

18 November 2026. Item (b), ONE deliverable, established conditionally.
Status: target not yet established.

Merged origin/future-version first, fast-forward to `fde8f0e5929`.
Read the parent AGENTS, round-13 lead review, STATE r1–11 statements and
remaining-obligation record, NULLIFIER r1–3 and VAULT-CONS r13–17 method/reviews.
No Rust, emitted Lean, model, contract or accepted theorem was changed.
All additions stay in lean/refine and refine; the requested Round 14 append
is the only existing-file edit. Out of scope: **RR; privacy; the deployment
observation**. The joint real-shaped satisfier is the next round, not asserted here.

## Exact claim and theorem ledger

All declarations are in `AspisRefine.State.RawSpend13`, new
`lean/refine/AspisStateRawClassification14.lean`.
[STATEMENTS](STATE-RAW-ROUND14-STATEMENTS.md) reproduces full elaborated
statements, exact source/proofs and literal axiom output. Its compiled source
SHA256 is `4c3797ae5aa68f97d6f771a29af049f5a68453981e87d77a6e0339cfef489776`.

| Declaration and line | What is established | Classification and limit |
| --- | --- | --- |
| `payment_nullifier_total14`, :14 | For every actual terminal-payment enum value, some `nf` satisfies `payment.nullifier = .ok nf`; exhaustive `.PrivateTransfer` / `.Withdrawal` cases | Local emitted accessor theorem, no execution claim |
| `terminal_classification14`, :23 | Successful actual logged terminal computation yields the SAME loader inputs, returned layout, selected marker AccountInfo and payment nullifier, with load/plan/index/accessor equations | Local source inversion; no raw success premise or admission/physical endpoint conclusion |
| `successful_asq8_is_spend14`, :51 | Every successful raw call with Pool program and ASQ8 first-four bytes, under its same-frame outcome and slice equality row, has `∃ key nf, Spend1 pool (Execution21.call ix accounts signers before after true body) key nf` | Conditional source-to-raw classification; no deployment instantiation or joint satisfier |

The final theorem's entire statement is:

```lean
theorem successful_asq8_is_spend14
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (program : ix.program_id = pool)
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8]) :
    ∃ key nf, Spend1 pool (.call ix accounts signers before after true body) key nf
```

There is no `.Withdrawal` restriction, successful-loader assumption,
independently supplied handler success, read/owner assumption, new carrier,
raw-child correspondence, or conclusion-bearing structure. `Spend1` is unchanged
at AspisStateRawSpend13:11. The conclusion constructs ALL its witnesses,
including layout and marker index, rather than merely proving request decode.
Both actual payment constructors are covered; the brief's Transfer is emitted
`.PrivateTransfer`.

Before: no_double_spend_solvency13 quantifies over successful raw roots with
Spend1 witnesses; classification of arbitrary successful ASQ8 roots was open.
After: on exactly the same raw call and actual accounts/data, the witnesses
are derived from outcome, program identity and tag, using the existing SDK
slice-equality row. Every successful Pool ASQ8 root in the unchanged Domain1 /
RootRows11 scope therefore falls within Spend1, so it cannot escape the
round-13 no-double-spend/solvency theorem through classification. The
round-13 runtime, same-master, extraction and binding conditions remain intact;
this does not remove them or prove extraction success/effectiveness.

## Every hypothesis and its justification

1. `sliceEq` is the adopted CoreArraySliceOps / HM-D byte slice-array equality
   contract, `contracts/CoreArraySliceOps_poolSliceArrayEq.lean:13`:
   `∀ {n} s a, eq PartialEqU8 s a = .ok (decide (s.val = a.val))`.
   It describes length-sensitive byte equality, not dispatch or classification.
   The existing contract cites pinned nightly-2026-09-17 Rust
   `library/core/src/array/equality.rs:43–67`, commit `923c95cdf`.
2. `outcome` is the existing adopted compiler/translation-class instance,
   `AspisStateRawPoolOutcome4.lean:20–29`, RuntimePoolOutcome3. For THIS raw
   call, program equality and success give emitted `processor.process_instruction
   pool accounts ix.data.slice = .ok (.Ok ())` and a computed successful
   `processTrace5 ... []` log. This is AllocatorABICompilerSourceToELF plus
   pin-record F1/F2, measured by F2-R3A for Pool; no new trust request or
   universal source/ELF equivalence is asserted. No endpoint is included.
3. `program` and `tag` are precisely the brief's selected-domain observations.
   Success is fixed to `true` in the raw call, not supplied as an unrelated
   source-success claim. The take-4 condition implies at least four bytes;
   arbitrary longer instruction data remain covered. No exact-length
   restriction was introduced; failed/aborted calls are outside the requested
   successful-call statement.
4. The helper's `h` is an actual successful source computation. It is derived
   in the final theorem by `RawPool8.terminal_dispatch8` from the outcome's
   SAME computed log and actual tag. No caller must assume it separately.
5. All other binders are arbitrary data: pool/instruction/accounts/signers,
   physical endpoints/body, source bytes/slot/rent/log and enum value. They
   carry no hidden conclusion. No PlatformWord64 premise is required.

`traceComplete6` is not needed to invert a single frame's computation. Its
unchanged full raw carrier and all completeness/physical/history hypotheses
remain at no_double_spend_solvency13. No observation-carrier bridge was added.

## Pinned dispatcher, loader and nullifier source

[SOURCES](STATE-RAW-ROUND14-SOURCES.json) retains exact numbered Rust excerpts
and full file SHA256 at X21 pin **25693841f3e**.

- `programs/aspis-pool/src/processor.rs:1087–1116` is the process wrapper;
  :1169–1187 selects ASQ8, obtains Clock/Rent and calls
  `process_pair_forest_terminal_v1` with the same program/accounts/data.
  Pool R3A emitted `Funs.lean:29668–29766` is the dispatcher; :29770 is process.
  Reuse `RawPool8.terminal_dispatch8`, AspisStateRawDispatch8:17.
- `pair_forest.rs:2699–2717` delegates to the concrete Solana verifier host;
  emitted Funs:27207. Reuse `terminal_process_call`.
- `pair_forest.rs:2286–2294` immediately returns an error on failed loader or
  preparation; :2295–2315 requires successful verification, settlement and
  writes. Emitted Funs:27152–27203 has the same explicit `Err` branches.
  Reuse `terminal_handler_calls` to obtain loader/preparation/write equations.
- `pair_forest.rs:2323–2379` is the loader: :2347–2349 reads the payment
  nullifier for output-lane selection; :2362–2365 distinguishes withdrawal
  only for the layout flag, and :2366–2370 checks transfer custody hints.
  Neither branch bypasses loading. Emitted Funs:27010.
- `pair_forest.rs:2399–2412` plans the layout, indexes its actual marker and
  puts `*inputs.request.public.nullifier()` into its payload. Emitted
  Funs:26869. Reuse `prepare_layout_call` and the actual successful final
  `terminal_write_boundaries` index. `payment_nullifier_total14` proves the
  emitted accessor's two cases directly, with no cryptographic premise.

No numeric recurrence, broad unfolding, large decide/norm_num, generator,
manifest, Rust gate or emission build is involved.

## Validation, axiom audit and cache reuse

[COMPILES](STATE-RAW-ROUND14-COMPILES.json) retains both exact source attempts,
full command, source revision/hash, literal LEAN_PATH, stdout/stderr, cgroup
limits, HOLD observation, exit, wall/RSS/swap and all `#print axioms` output.

| Attempt suffix | Exit | Wall | Peak RSS KiB | Swaps | Meaning |
| --- | ---: | ---: | ---: | ---: | --- |
| 1795004014671075000 | 1 | 0:02.91 | 4,715,380 | 0 | Parser rejected reserved binder `public`; missing namespace opens also reported. Failed evidence only. |
| 1795004032756121000 | 0 | 0:02.79 | 4,725,916 | 0 | Corrected binder and namespace opens; final exact source, zero warnings/errors. |

Each unique source snapshot compiled once, smallest/new module first, serially
through `FV_CAP_G=8 bash W/fv_slot.sh ... 60 env LEAN_PATH=... lean -j1 -M7000
-DElab.async=false ...`, after checking HOLD absent. MemoryHigh=6 GiB,
MemoryMax=8 GiB, MemorySwapMax=0. No cap increase, overlap, OOM, swap or
unchanged-source rerun. No other Lean target changed, hence no dependent
unchanged final-theorem/manifest replay.

[AXIOMS](STATE-RAW-ROUND14-AXIOMS.json): three final audits, standard logical
axioms plus **72 mapped pinned externals**, none forbidden/unmapped. Each
external is listed with its inherited trust row/declaration mapping. The
accessor totality proof uses only propext, Classical.choice and Quot.sound.
Opaque external behavior needed by dispatch is used through the named
slice-equality contract; the remaining external calls are inverted on their
successful results, not given invented implementations. Failed elaboration's
sorryAx is retained only in the failed attempt, never final proof credit.

[REUSE](STATE-RAW-ROUND14-REUSE.json): **1,513** inherited source/object/emission
fingerprints match. Read-only overlays, in order:
`W/state-rekey/objs-x21 : W/p0/rekey/objs-x21 : W/p0/vault/objs-x21 :
W/p0/vcons/objs-x21`, then lane `W/p0/sraw/objs-x21`, then committed
`env/x21/lean_path_joint.txt` beginning with `x21env/joint/out`. Pin
25693841f3e, Pool emission 4d5140e0925; no retired object path.
[OVERLAY](STATE-RAW-ROUND14-OVERLAY.json) records the reference-only fresh
lane overlay, previous directory retained in quarantine and all 77 references.
It was refreshed after the focused compile, preserving every resolved
source/object and path ordering; no object tree copied or unchanged compile
replayed. The collector then rechecked all inherited fingerprints and the
final object. Lane footprint approximately 274 MiB, below 3 GB. This is
focused cached X21 validation, not a coherent release rebuild.

Reuse, do not redo: STATE r1 terminal_admission, r2 terminal_marker_last_write,
r6 RuntimeFaithfulPool6/RuntimeAtomic6 and failure preservation, r7 verifier-CPI
fold, r9 seeded address/write bounds, r10 adopted funding clause, r11 payer /
AS8I vault exclusion / EntryOwner bridges; STATE-REKEY X21 receipts; P1-ACC
`AspisMarkerOwner35X21.root_marker_size` EXIT OWNER AND 208,
`P1-ACC-r36-marker-x21-1`; NULLIFIER r1–3 / publication receipt 167;
VAULT-CONS r13–17 / `AspisVaultSequenceSolvency17`, receipt
`VAULT-CONS-r17-sequence-01`; accepted STATE-RAW r1–13. All retain original
receipts and are hash-checked through inherited reuse. RuntimeAtomic6,
EntryOwner, System funding-owner, RuntimeOwnerChange8 and the specified
runtime/library rows are ADOPTED; NULLIFIER-BIND-1 is adopted Poseidon2 CR.
No accepted runtime/adversarial/reproducibility gate was rerun.

[LANDING](STATE-RAW-ROUND14-LANDING.txt) retains review_landing.py output,
including exact-source Pool-dependent X21 credit.

## Handoff

Established item (b): every successful raw Pool ASQ8 call has Spend1 witnesses
for either payment kind, from the same-frame outcome and adopted byte equality.
No classification blocker remains. Retained all round-13 physical/runtime,
same-master, extraction and adopted binding conditions. Validation: one final
new X21 module, three final audits; one failed distinct development source
retained. Reused 1,513 fingerprint-matching artifacts and all accepted gates;
zero unchanged-source launches. Next deliverable is (c), the JOINT real-shaped
one-deposit/one-transfer/one-withdrawal satisfier. Deployment and complete
soundness/extraction/security-experiment instantiation remain separate.
No wallet/key, cleanup, deployment or messaging action occurred.
Status: target not yet established.
