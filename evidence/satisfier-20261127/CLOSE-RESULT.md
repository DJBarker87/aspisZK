Route chosen: C. That is Route B carried out through the existing pure I3 cores. Route A is dominated by it, and Route B "assuming nothing" is impossible because the terminal itself calls the opaque core.num.U16.trailing_zeros. Generic lemma: it exists as I3.model_terminal_cube_zero49, and its compile-free form is proved as PTOP.Satisfier.Close.all_masks_of_bank and payment_boundary. Rows checked: all 1024 of 1024. The row tree equals all 16 by 1024 exported cells, and every finite bank fact that the per-row composition lemma consumes is checked, including all 57 Poseidon blocks with their 11 round transitions each. H2 proved: yes. H1 proved: yes. privacy_one_spend_inhabited compiled: yes. It still carries I1.PlatformWord64, I2.StdRangeInclusiveContains and I3.StdU16TrailingZerosAdopted16Nov. Axioms: [propext, Classical.choice, Quot.sound] plus the eleven opaque Aeneas function constants already inherited through the target's definitions; there is no sorryAx and no new axiom. Compiles used: 36 of 150 (j143 to j180; j160 and j163 were never launched). Tip: the commit that records this report. Headline sources: SatCloseFinal at 428b56909e7, SatClosePlug at bb9e430dd15, SatCloseAudit at 2de39d93ad7.

## What was proved

`PTOP.Satisfier.Payment.privacy_one_spend_inhabited` (lean/SatCloseFinal.lean) takes three arguments: `platform : I1.PlatformWord64`, `std : I2.StdRangeInclusiveContains` and `trailing : I3.StdU16TrailingZerosAdopted16Nov`. It concludes the conjunction of all twenty hypotheses of `PTOP.AspisPrivacyCertificate62.privacy_one_spend_final_eps`, written in the target's displayed forms, at the unchanged real payment. The instantiation is Payment.pre, index 0, privateTransfer, Native.g, Native.pivot and Payment.terminal (= terminal40 at the exported semantic public record), with Payment.call, the empty store and history, the native charts and guards, and the product wallet law. The first conjunct is the statement of the accepted `real_payment_eighteen`, unchanged. The second is H1 (`valid`), for every coin choice. The third is H2 (`material_cube_clear_added`), for every material.

`PTOP.Satisfier.Payment.privacy_one_spend_plugs` (lean/SatClosePlug.lean) applies `privacy_one_spend_final_eps` positionally to those values and supplies every hypothesis from that conjunction. The observer `d` is arbitrary, and so is any `epsPole ≥ 0`. The kernel therefore confirms that the twenty displayed statements are exactly the target's premises at these values. Its own conclusion is `True`. An earlier attempt to state the bound directly as a definition with an inferred type timed out (j176; see below).

## How

**Generic part (route C core).** Each per-row argument of the I3 validity chain is already a symbolic theorem: `terminal_summands_zero27` for the packed semantic constraints, `composition_poseidon_arbitrary49` for Poseidon, `masked_copy_zero49` with `genuine_columns49` for the copy/helper constraint, and `model_terminal_cube_zero49`, which turns "composition zero at every Boolean row, plus the two lane-26 sums" into "terminal cube sum zero". The compile return `CompileReturn32` entered that chain only to produce finite facts about the bank words `I2.bankWord9 c`. These are NodeZeroRows25, SchedBank26, PathBank26, two consistency identities, ValueRangeRows22, OccBank27, AssetBank26, DigestCells27 and PoseidonRows25, together with the two column agreements and the public-copy parameters.

SatCloseCore restates `masked_comp_zero49` and `model_all_masks49` with an arbitrary compilation value and a structure `BankFacts` in place of the compile return. SatClosePayment then proves the agreements from `BankCells` (the bank holds the payment's cells). It takes the first lane-26 sum from the accepted `CopyReadback.helper_balance` and the second from the pure `model_helper_off_active47`, giving `payment_boundary`: at any public record of the payment geometry and any clear challenge, the terminal cube vanishes for every pair of masks.

SatCloseTargets instantiates this twice. H2 comes from `material_cube_clear_of_bank`, through `CubeEquation.oracle_cube` (η times zero). Its record is Native.g with the material's challenge record, kept as a variable. H1 comes from `valid_general` and `valid_of_bank` at `issued42` records, exactly as in `validCov_join49_literal`. H1 is therefore proved from the same core as H2, not derived from H2.

**Concrete part.** `bankCompilation` (SatCloseBank) is an auxiliary Lean value of type I1.Compilation. Its stable, late and merged banks all hold the 16 by 1024 exported cells, and every other field is a fixed filler. It is a carrier for the bank-fact predicates. It is not asserted to be the native compiler's return value; the theorem is about Payment.pre.

`bank_cells` reads it back, using the kernel check `columns_canonical` that every cell is below p. SatCloseTree proves that the SatTreeData row tree equals the exported columns, one 1024-cell kernel comparison per column. From then on, a cell read costs ten branches.

The facts are Nat statements, each checked by one bounded `decide +kernel` and transported through `bank_cells`:
- SatCloseFactsA: consistency, asset 77, occupancy, value ranges, path, schedule, and node-zero rows. The node-kind selector is evaluated through the retained range-contains row.
- SatCloseDigest: 26 eight-word digests against semanticPublic. These are the anchor, nullifier, recipient, change, next root, the carry frontier word, and the twenty walk rows with the node-compression tweak. The twenty frontier clauses are vacuous, because every empty choice holds at next_pair_index = 0. The empty-choice selector and the append carry are evaluated symbolically at that index; the carry uses `I2.bounded_append_carry_ok30` and needs `platform`.
- SatClosePosCore and SatClosePos0 to SatClosePos4: the Poseidon rows. They are a flat certificate of the 13 row states, the two leading-pair intermediates and the ten round-pair mid states of every block, as literal lists. Each list equation is one round of the I2 Nat model, and `block_of_cert` composes them through the existing `leadPair_congr25`, `rpair_congr25`, `applyRound_congr25` and `fullRound_congr25`. The generator gen/close/close_pos.py and its Nat model gen/close/poseidon_model.py are untrusted, because the kernel re-checks every value. The model reproduces all 627 transitions of the exported trace.

## Assumptions, discharged and retained

Compared with Route A (`validCov_join49_literal`), the following are no longer needed: RealPaymentCompilationJoin (CompileReturn32 at this payment), I2.StdVecReserveContents, I2.StdArrayMapIdentityM31 and I1.StdOptionEqU32.

Retained, each as a visible hypothesis:
- `I1.PlatformWord64` (numBits = 64).
- `I2.StdRangeInclusiveContains`, the law of `core.ops.range.RangeInclusive.contains`. It is used by the packed-semantic lemma and by node_kind.
- `I3.StdU16TrailingZerosAdopted16Nov`, the law of `core.num.U16.trailing_zeros`. It is used by the selector masks inside the terminal.

None of the three is asserted. NEXT.md recorded that the trailing-zeros law needs a lead ruling, and that ruling is still needed. No count-ones law is used. The axiom audit lists the opaque function constants that the target's own definitions mention (count_ones, trailing_zeros, RangeInclusive.contains, reverse_bits, sort_unstable, Vec reserve/dedup, and the Option try-trait pair). They are constants with no laws, inherited as in the eighteen-premise audit.

Unchanged from earlier passes: the binding of Payment.pre to the native fixture is the exported binary (hash in SatTreeData and the earlier manifests). It is not a Lean proof of the native client execution. The wallet law is the permitted product law, not a property of the payment. The privacy bound remains conditional on the three rows above. The implementation security target is not established.

No hypothesis turned out false. The 28 November pole counterexample sits at a non-clear material (SatMaterialClear), which H2 excludes, and H2 holds at every clear material.

## Validation

Every Lean job ran through tools/run.sh, under turn.sh admission, MemoryHigh=5G, MemoryMax=6G, MemorySwapMax=0, `-M5000`, a 600 s timeout and the 62 GiB disk guard. The job wrapper was tools/close_cycle.sh. The object order and root are unchanged from BUILD-RECORD.md; all predecessor objects were used by reference. CLOSE-LEDGER.tsv has all 36 receipts (target, exit, wall time, peak RSS, swap 0, source revision, SHA-256); 18 succeeded. Every current headline source hash matches a successful receipt.

The failures and their replacements are in CLOSE-ATTEMPTS.tsv:
- Four `-M5000` aborts (j151, j152, j154, j155) came from deep kernel list walks (about a million getD steps in one declaration). They were replaced by the row tree and not rerun unchanged.
- One abort on the nested Poseidon probe (j167) was replaced by the flat certificate.
- One 600 s timeout (j176) came from a definition whose type was inferred from the full target application. It was replaced by the explicit conjunction plus the plug check.
- The rest were small elaboration fixes.

The largest peak RSS was 5.1 GiB, in the aborted runs; successful runs stayed at or below 4.8 GiB. No Rust job ran. No suite, manifest replay or Aeneas replay ran.

The audit (SatCloseAudit, j179, with full names and no `open`) and the plug check (j180) produced CLOSE-AUDIT-AXIOMS.txt, which contains no sorryAx. The closure checker on 7f2850249ef, with roots SatCloseFinal, SatCloseAudit and SatClosePlug, reported:

```text
commit 7f2850249ef79fbfe408dc9e3d0f5822d9315161: roots 3, closure modules found 4385
MISSING from the commit: 0
AMBIGUOUS (more than one copy): 4
```

The four inherited basename pairs are BinMerkle32Path, BinMerkleNodeCodec, EmptyRoots and Occupancy. The three diagnostic probe files (SatCloseProbe, SatCloseProbeB, SatClosePosProbe) are retained but sit outside the headline closure.

## Remaining, and what needs the lead

1. A ruling on the three retained rows. Either accept PlatformWord64, StdRangeInclusiveContains and StdU16TrailingZerosAdopted16Nov as named trust-boundary assumptions of the one-spend result, or commission a source-backed semantics attachment for `core.num.U16.trailing_zeros` and `RangeInclusive::contains`. Without one of these, the unconditional inhabitant stays open: the terminal's selectors depend on trailing_zeros, so no proof can avoid that law.
2. The final changed-module manifest replay is now meaningful, because an inhabitant exists. It is about 90 module compiles, including the heavy SatReadCells files. It was not started under this brief's budget, and I recommend it as a separate, explicit job.

Composition record, target not established.
