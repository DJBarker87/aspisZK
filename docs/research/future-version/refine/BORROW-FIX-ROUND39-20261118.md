# Round 39 -- the pre-funded-page branches: no witness exists for `deposit_layer1_38` or `deposit_layer1_33`

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND39-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND39-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND39-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND39-20261118-evidence/AXIOMS.md).

## Result

**Finding.** The antecedents of `deposit_layer1_38` (`Antecedent38`) and `deposit_layer1_33` (`Antecedent33`) are unsatisfiable whenever the page address holds a nonzero number of lamports at the entry state, that is, on exactly the `transfer` + `allocate` + `assign` and `allocate` + `assign` branches of the helper. The cause is the formulation of `HelperLink38` (`HelperLink31` on the rollover path), not the emitted code and not the physical states chosen: it quantifies over every decomposition `Body26 sys tok rest` of the entry body whose prefix `sys` satisfies `PrefixShape26`. With two or three leading System calls, the first call alone (the second call in the place of `tok`) is such a decomposition, and `HelperLink38` then requires `[first].map CallIx31 = is.map some` as well as `sys.map CallIx31 = is.map some` for the full prefix, with `is` the helper's list of two or three instructions. No physical state, cell table or observation list changes this. The theorems `deposit_layer1_38`, `deposit_layer2_plug38`, `deposit_layer1_33` and `deposit_layer2_plug33` therefore say nothing about an execution in which the page was pre-funded, and the requested witnesses `genesis_prefunded_witness39_a`, `_b` and `rollover_prefunded_witness39_a`, `_b` do not exist for these statements. Per the brief this is the stop point; they were not built.

The zero-lamport witnesses of rounds 33 and 38 are unaffected (one System call; the only prefix decomposition is the full one).

## Item 1: lamport conditions and builders of each branch (emitted code)

AspisX2 Funs.lean of the X21 environment (W/x21env/joint/src/AspisX2/Funs.lean, sha256 610cf434bc...), `processor.create_or_allocate_pda_copy_v1` (definition at line 17940). Let `required_lamports = max (minimum_balance rent 8256) 1` and `account_lamports` the value of `AccountInfo.lamports account` (the second component returned by `fresh_account_creation_amounts_v1`, line 17893).

| Branch | Condition | Calls | Builders (lines) |
|---|---|---|---|
| create | `account_lamports = 0` (line 17968) | `invoke_signed_copy_v1` of one instruction (17976) | `create_account` (17972) |
| transfer, allocate, assign | `account_lamports ≠ 0` and `deficit != 0`, `deficit = saturating_sub required_lamports account_lamports` (17979, 17980); that is `0 < account_lamports < required_lamports` | `invoke` (17986), `invoke_signed` (17998), `invoke_signed_copy_v1` (18008) | `transfer` (17983), `allocate` (17992), `assign` (18003) |
| allocate, assign | `account_lamports ≠ 0` and `deficit = 0`, that is `required_lamports ≤ account_lamports` | `invoke_signed` (18029), `invoke_signed_copy_v1` (18039) | `allocate` (18024), `assign` (18034) |

Builder projections: `poolCreateAccount`, `poolTransfer`, `poolAllocate`, `poolAssign` (program id) and `systemMetas33` (bound on the metas of all four; the existence half `systemMetasExist33` is used only on the witness side). `systemMetas33` covers `transfer`, `allocate` and `assign` as well as `create_account`. Formal counterparts: `HelperInstrs31` (AspisRolloverHelper31.lean:34) already records the three cases; `amounts_lamports39` and `helperInstrs_len39` (AspisPrefundedHelper39.lean) give, from the emitted definition, that the second component of a successful amounts pair is the page's lamports and that a nonzero value gives a list of two or three instructions.

Execution of the helper on these branches is reachable and consistent with the observation discipline: `create_or_allocate39t` and `create_or_allocate39a` (AspisGenesisSysPrepare39.lean) prove that the helper returns the created copy from observations at the tuple's own arguments, and `prepare_genesis_system39t`, `prepare_genesis_system39a` that the genesis preparation then returns `(2, some 8256)`. These are local helper-side theorems; they do not give a witness of `Antecedent38`.

## Items 2 and 3: the finding, formally

* `helperLink_prefix_false38` (AspisPrefundedGenesis39.lean:34) and `helperLink_prefix_false31` (AspisPrefundedRollover39.lean:29): for every `root` with `root = .call entryIx (Entry26 ..) [] b w2 true (Body26 (s1 :: s2 :: ss) tok rest)`, `PrefixShape26 .. (s1 :: s2 :: ss)` and any `is` with `HelperInstrs31 .. is`, `¬ HelperLink38 pool system a root` (resp. `¬ HelperLink31`). Proof: the same root equals `Body26 [s1] s2 (Body26 ss tok rest)` and `[s1]` satisfies `PrefixShape26`; the two instances of the link give lists of lengths `ss.length + 2` and `1`.
* `genesis_prefunded_unsat38` (AspisPrefundedGenesis39.lean:61): for `systemMetas33`, `Antecedent38 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top` and `(root.pre (a 2).key).copied_lamports ≠ 0#u64`, the conclusion is `False`. Proof: the handler success gives, through `stages38`, a helper run and (by `helper_shape31`) a list `is` with `HelperInstrs31`; `amounts_lamports39`, the adopted metadata and entry-lamports rows of `Antecedent26` and the premise show every successful amounts pair has a nonzero second component, so `2 ≤ is.length`; the source-supplied occurrence (`shape38`) gives a decomposition with prefix of the same length (by the link), hence two or more leading System calls, and `helperLink_prefix_false38` contradicts the link.
* `rollover_prefunded_unsat33` (AspisPrefundedRollover39.lean:56): the same for `Antecedent33` with the page at index 3 (`stages30`, `shape30`, `helper_shape31`).

Hypotheses by class (PREMISES.md has the table): `systemMetas33` (projection of an adopted row); the antecedent itself (adopted rows, source-supplied occurrences, `HelperLink38`/`HelperLink31` not an adopted row, the copy-out row at the occurrence's own arguments); the domain condition that the page holds lamports at the entry state. The conclusion is `False`; the theorems are premises-to-contradiction results, not witnesses, and no premise carries a conclusion clause.

What is not shown: `ReadBack38` and `LastSystemCopyRow38` (and their rollover counterparts) quantify over the same family of prefix decompositions. They were not analysed separately, because `HelperLink38` already suffices for the finding; the repair below covers them as well.

## Recommended repair (for the lead; not made in this round)

Restrict the three predicates (`HelperLink38`, `ReadBack38`, `LastSystemCopyRow38`, and the rollover counterparts) to the maximal System prefix: add the hypothesis that `tok` is not a call to the System program (the source-supplied occurrence has the Token call there; `poolSystemTokenDistinct` gives `system ≠ token`). Every use in the Layer 1 derivation applies the predicates to the occurrence's own decomposition, so `deposit_layer1_38` and `deposit_layer1_33` should survive the change, and the two statements then become satisfiable on the pre-funded branches. After that change the helper-side material of this round (`prepare_genesis_system39t`/`a`, `create_or_allocate39t`/`a`, `legFacts_of_steps39`, `sites39`, `genesis_cpi_frames39`, `genesis_bodies39`) is the starting point for the witnesses. This is a change to the statements of rounds 31 to 38, hence for the lead's decision.

## Helper-side modules kept from the interrupted attempt

AspisGenesisSysPrepare39.lean (page holding `L` lamports: `amounts39`, `create_or_allocate39t`/`a`, `prepare_genesis_system39t`/`a`, `deficit_ne39`, `deficit_zero39`, `ObsCreateT39`, `ObsCreateA39`), AspisGenesisSysWorld39.lean (`Ctx39`, `GenesisRoot39` with an arbitrary System leg, `StepGood39`, `LegFacts39`, `legFacts_of_steps39`), AspisGenesisSysSites39.lean (`sites39`), AspisGenesisSysAntecedent39.lean (`genesis_cpi_frames39`, `genesis_bodies39`). All four compiled in their final form and are consistent with the finding: `LegFacts39` does not contain `HelperLink38`, and `Antecedent38` is not assembled from them.

## What this round does not establish

Any witness for the pre-funded branches; the repair; the other items listed at the end of round 38 (adoption of the builder projections and `LastSystemCopyRow38`, candidate row S, several roots, other execution kinds). No suspension is lifted.

## Validation

`origin/future-version` fetched; already contained in the branch. Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (ordered list in LEAN-PATH.txt, as in round 38). Seven Lean modules, each compiled in its final form; every cited attempt exit 0, capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and 7000 MiB). Peak RSS at most 4,886,960 KiB, swap 0, wall time at most 2.55 s. No memory kill, no raised limit. Compile order: AspisPrefundedHelper39, AspisPrefundedGenesis39, AspisPrefundedRollover39 (new files, each compiled once after the first fix); the four helper-side modules were compiled in the interrupted attempt in the order Prepare39, World39, Sites39, Antecedent39 and no module was edited after a dependent compiled. Earlier attempts of changed sources, not cited: `BFIX39-AspisGenesisSysPrepare39-01`, `-02`, `BFIX39-AspisGenesisSysSites39-01`, `-02`, `BFIX39-AspisGenesisSysWorld39-01`, `-02`, `BFIX39-AspisPrefundedGenesis39-01` (exit 1 in each; the last: a `simp` that rewrote a length equation to list emptiness before `omega`). Reused unchanged: all round 13 to 38 objects. No byte list, tree or hash was evaluated; no package-wide build or adversarial suite was run.

## Handoff

Established: the lamport conditions and builders of the three helper branches from the emitted code; `genesis_prefunded_unsat38` and `rollover_prefunded_unsat33` (with `helperLink_prefix_false38`, `helperLink_prefix_false31`, `amounts_lamports39`, `helperInstrs_len39`): the antecedents of `deposit_layer1_38` and `deposit_layer1_33` cannot hold when the page is pre-funded. Not built: the witnesses `genesis_prefunded_witness39_a`, `_b`, `rollover_prefunded_witness39_a`, `_b` (they do not exist for the stated predicates). Stopped after item 1 and the compiled finding for items 2 and 3. Next deliverable: the lead's decision on restricting the three predicates to the maximal System prefix, then the witnesses on the helper-side modules.

landing check exits 0.

Status: target not yet established.
