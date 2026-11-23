# Round 40 -- the helper link, read-back and copy-out row on the canonical decomposition; witnesses on all three helper branches

23 November 2026. Status: target not yet established.

[Receipts](BORROW-FIX-ROUND40-20261118-evidence/COMPILES.json), [ordered search path](BORROW-FIX-ROUND40-20261118-evidence/LEAN-PATH.txt), [premises](BORROW-FIX-ROUND40-20261118-evidence/PREMISES.md), [axioms](BORROW-FIX-ROUND40-20261118-evidence/AXIOMS.md).

## Result

The round 39 finding is repaired. The premises of the System-created deposit statements that quantified over every decomposition `Body26 sys tok rest` are restated on the canonical decomposition (`sys` the maximal prefix of System calls of the entry body, `tok` the first node that is not a call to the System program). Both Layer 1 statements are re-proved from the restated antecedent, and each statement has a one-tuple joint witness on all three branches of the emitted helper `create_or_allocate_pda_copy_v1`: one `create_account` (page holds no lamports), `transfer` + `allocate` + `assign` (the page holds `0 < L < required` lamports), `allocate` + `assign` (the page holds `L >= required`). Nothing was stopped; the three items of the brief are complete. All new modules compile in the X21 environment. The statements remain relative to candidate row S (`SystemBodies26`); no suspension is lifted and nothing is lifted to an adopted row.

## Item 1: the canonical decomposition

AspisCanonDecomp40.lean: `IsSystemCall40 system e` (`e` is a call whose instruction has program id `system`, line 31); `CanonicalSplit40 system sys tok` (every element of `sys` is a System call and `tok` is not, line 36); `body_unique40` (line 39): two canonical splits of the same `Body26` coincide, `sys = sys' ∧ tok = tok' ∧ rest = rest'`; `canonical_of_shape40` (line 70): `PrefixShape26 ... .CreateOrAllocateSystemOwned sys` together with `¬ IsSystemCall40 system tok` gives `CanonicalSplit40`; `notSystem_call40` (line 80): a call to a program other than the System program is not a System call. The proof of uniqueness is an induction on `sys` using injectivity of `Execution21.seq`; the two mixed cases (one list empty, the other not) are contradictions with `tok` not being a System call.

Restated premises (each is the old predicate with one added hypothesis `¬ IsSystemCall40 system tok`, placed after the root equation):

| Mode | `HelperLink40` | `LastSystemCopyRow40` | `ReadBack40` | `SysMetas40` |
|---|---|---|---|---|
| genesis | AspisGenesisSysLink40.lean:28 | :42 | AspisGenesisSysShape40.lean:29 | :48 |
| rollover | AspisRolloverLink40.lean:30 | :45 | AspisRolloverShape40.lean:29 | :48 |

(old: `HelperLink38`, `LastSystemCopyRow38` (AspisGenesisSysLink38.lean:37, :50), `ReadBack38`, `SysMetas38` (AspisGenesisSysShape38.lean:38, :57), and `HelperLink31`, `LastSystemCopyRow33`, `ReadBack30`, `SysMetas30`.)

Other premises with the all-decompositions pattern. Antecedent38 and Antecedent33 consist of `Antecedent26` (unchanged), `pool ≠ system`, the page owner at the entry state, `HelperLink` and `LastSystemCopyRow`. Search of every conjunct of `Antecedent26`, of the statement's extra hypotheses and of the internal `AntecedentB38`/`Antecedent30`: the pattern occurs in exactly four predicates, `HelperLink`, `LastSystemCopyRow` (the two premises of `Antecedent38`/`33`) and `ReadBack`, `SysMetas` (derived conjuncts of the internal `AntecedentB`; each follows from the first two). Restated: all four. Not of the pattern: `AtSuccessfulSites26` (an existential statement about the source-supplied occurrence), `ModeEntry26`, `EntryData`/`EntryLamports`/`EntryOwner`/`ReadMetadata10` (statements about `root.pre` and the entry slice), `AllCallsSucceeded`, `CpiFrames26` and `SystemBodies26` (structural recursions over the right fold of the body, no decomposition quantifier), `PageSystemOwned` (`root.pre`). `LastSystemCopyRow31` (all-arguments form) was already superseded by `LastSystemCopyRow33` and is not used.

Before and after (genesis; the rollover statements differ only in indices):

```
before  HelperLink38 pool system a root :=
  ∀ entryIx b w2 sys tok rest,
    root = .call entryIx (Entry26 ..) [] b w2 true (Body26 sys tok rest) →
    PrefixShape26 system (a 8) (a 2) .. .CreateOrAllocateSystemOwned sys →
    ∀ is, HelperInstrs31 .. is → sys.map CallIx31 = is.map some
after   HelperLink40 pool system a root :=
  ∀ entryIx b w2 sys tok rest,
    root = .call entryIx (Entry26 ..) [] b w2 true (Body26 sys tok rest) →
    ¬ IsSystemCall40 system tok →
    PrefixShape26 system (a 8) (a 2) .. .CreateOrAllocateSystemOwned sys →
    ∀ is, HelperInstrs31 .. is → sys.map CallIx31 = is.map some
```

and the same added premise in `LastSystemCopyRow40`, `ReadBack40`, `SysMetas40`. Explanation. This is a correction of a mis-stated premise, not a weakening of the security claim: with two or three System calls the old predicate also ranged over the proper prefixes of the System leg (a shorter `sys` with the next System call in the place of `tok`), where it demanded a different list length (`helperLink_prefix_false38`, `helperLink_prefix_false31`; `genesis_prefunded_unsat38`, `rollover_prefunded_unsat33`), so `Antecedent38` and `Antecedent33` were unsatisfiable on every execution in which the page address held lamports at the entry state, which anyone can arrange. The new predicates constrain exactly the decomposition the helper produces. `Antecedent38` implies `Antecedent40` (`antecedent40_of38`, `antecedent40_of33`: the new link and row are instances of the old ones), so the new theorems are the old ones with weaker premises; the conclusions are unchanged. The restatement does not change what the join identification 4(c) says about the helper's calls: it says it for the canonical split of the root, and the source-supplied occurrence supplies a split whose Token node is a call to `token` with `token ≠ system` (adopted `poolSystemTokenDistinct`), hence canonical (`shape40` applies the predicates there). Whether `HelperLink40` and `LastSystemCopyRow40` can be discharged from the emitted helper and the adopted rows is unchanged from round 31 to 38: they remain a candidate link and a projection at the occurrence, not adopted rows.

## Item 2: the two Layer 1 statements and their Layer 2 plugs

* Genesis: `Statement40` (AspisGenesisSysStatement40.lean:23), `deposit_layer1_40_genesis` (:50), `deposit_layer2_plug40_genesis` (:66). Relative to row S, `systemMetas33`, `poolSystemTokenDistinct`, `Antecedent40` (AspisGenesisSysLink40.lean:122), `CpiFrames26`, `SystemBodies26`.
* Rollover: `Statement40Rollover` (AspisRolloverLink40.lean:156), `deposit_layer1_40_rollover` (:181), `deposit_layer2_plug40_rollover` (:189), with `Antecedent40` (:125).

Method: the downstream clause theorems of rounds 30 and 38 read the antecedent only through `shape`/`stages` and the prefix `(Antecedent26, pool ≠ system, ...)`. `AntecedentB40` (AspisGenesisSysShape40.lean:61, AspisRolloverShape40.lean:61) is `AntecedentB38`/`Antecedent30` with `ReadBack40`, `SysMetas40` and a derived last conjunct `token ≠ system`; `shape40` (genesis :136, rollover :137) applies the read-back and the metas bound to the occurrence's own decomposition after `notSystem_call40`. The clause modules (Clauses, Physical, PhysClauses, Frames, and for rollover Statement) are the round 38 and round 30 modules regenerated by name substitution (`38`/`30` to `40`) from the committed sources; their statements and proofs are those of the old modules with `AntecedentB40` and `shape40`. `readback_of40`, `sysmetas_of40`, `antecedentB40_of40` are the round 38/33 derivations with the added premise (`antecedentB40_of40` also takes `poolSystemTokenDistinct` for the derived conjunct). Conclusions of the two layers: unchanged from `Statement38`/`Statement33` (clause by clause).

What this does not establish: the discharge of `HelperLink40`, `LastSystemCopyRow40`, row S; any lift (the two statements join the System-created modes still relative to row S); the other items listed at the end of round 38.

## Item 3: witnesses on the three branches

For each mode a one-tuple joint witness: one tuple of ten (genesis) or eleven (rollover) accounts, the emitted observations at the tuple's own arguments, from which `HandlerSuccess`, `Antecedent40`, `CpiFrames26`, `SystemBodies26` hold on the tuple's execution tree, together with the finite consistency check of the observation list.

| Mode | create_account | transfer + allocate + assign | allocate + assign |
|---|---|---|---|
| genesis | `genesis_system_witness40c` (AspisGenesisSysCreate40.lean:36), from `genesis_system_witness38` (round 38, reused unchanged) with `antecedent40_of38` | `genesis_system_witness40t` (AspisGenesisSysWitness40T.lean:22) | `genesis_system_witness40a` (AspisGenesisSysWitness40A.lean:22) |
| rollover | `rollover_system_witness40rc` (AspisRolloverCreate40.lean:38), from `rollover_joint_witness33` (round 33, reused unchanged) with `antecedent40_of33` | `rollover_system_witness40rt` (AspisRolloverWitness40T.lean:22) | `rollover_system_witness40ra` (AspisRolloverWitness40A.lean:22) |

All six built; no branch is unsatisfiable. Structure of the four new branch witnesses: the System leg is a function of the entry state, a list of one to three calls with their states (AspisSysLeg40.lean: `tState40`, `aState40`, `gState40`, `stepsT40`, `stepsA40`, `stepsGood_T40`, `stepsGood_A40`); `LegFacts39`/`LegFacts40R` (program ids, builder provenance, metas bound, frames, last state) follow from the emitted builder equations, the adopted builder rows and `systemMetas33`/`systemMetasExist33` (AspisGenesisSysLegs40.lean, AspisRolloverLegs40.lean); the canonical decomposition of the tuple's tree is unique (`canonical_root40`, `canonical_root40r`), so `ReadBack40`, `SysMetas40`, `HelperLink40` and `LastSystemCopyRow40` are proved on it (`extras40`, `extras40r`, `helper_link_witness40t/a`, `...40rt/ra`, `last_copy_row_witness40t/a`, `...40rt/ra`); the whole-tuple theorems `genesis_whole40` and `rollover_whole40r` are the round 38 and round 33 whole-tuple theorems with the System leg, its observations, its consistency check and the helper-run facts as parameters. The helper link is proved from the emitted `fresh_account_creation_amounts_v1` at the tuple's page balance (`amounts39`, `amounts40r`): `accl = L ≠ 0` and `saturating_sub required L ≠ 0` select the three-call list, `= 0` the two-call list. The copy-out row uses the observed signed copy invocation `invoke_signed_copy_v1 ixG ... = ok (Ok (CreatedPage30 pool lam))`. Preparation and helper run for the pre-funded branches: AspisGenesisSysPrepare39.lean (round 39) and AspisRolloverPrepare40.lean (this round, the rollover indices: payer 9, page 3, System program 10, page number 1).

Balance observations consistent with the pre-funded amount and the transfers: the observation list states the page's lamports as `L` (`ObsCreateT39`, `ObsCreateA39`, `ObsCreateT40r`, `ObsCreateA40r`) and the table states it too (`pageLamports : lamports (page).lamports = L`); on the transfer branch the transfer moves `D = saturating_sub required L` from the payer to the page and the created page holds `lam = required` (`lamEq`), with `lam = L + D` proved (`transfer_balance40`, AspisSysBalance40.lean:14); on the allocate branch no lamports move and `lam = L` (`lamEq`). `numeric_domains_satisfiable40` (AspisSysBalance40.lean:24) exhibits values of `m, L, lam` for the numeric conditions of both branches. The hypotheses `pageLamports` and `lamEq` are not used by the proofs; they make the observation list (which states the page's lamports twice) satisfiable and the created-page balance consistent with the transfer.

Hypotheses by class: PREMISES.md. In short: ADOPTED rows (`poolSystemTokenDistinct`, `poolTransfer`, `poolAllocate`, `poolAssign`, `poolCreateAccount`, `Fixed10` and the round 10 rows, `poolChunksM31_12`, `poolAccountsAt28`/`30`), PROJECTIONS (`systemMetas33`, `systemMetasExist33`, the copy-out row at the occurrence), builder equations and the observation list at the tuple's own arguments, and domain conditions on the key table and the page balance. No hypothesis carries `Antecedent40`, `HelperLink40`, `LastSystemCopyRow40` or a conclusion clause.

## Remaining caveats (not blockers of this round)

1. The witnesses exhibit consistency of the premises with a model in which the System calls change only the accounts they name (row S, candidate, not adopted) and in which the page's intermediate states are definitions of the witness (`tState40`, `aState40`, `gState40`: credit to `lam`, 8256 zero bytes, program owner). They are not claims about the System program beyond row S.
2. The hypotheses `distinct`, `nonzeroKeys`, `separation` and the key-table conditions are the round 28, 30 and 38 domain conditions, unchanged; their satisfiability is as established there. The numeric lamport conditions are shown satisfiable (`numeric_domains_satisfiable40`); a concrete ten- or eleven-account tuple for the pre-funded branches was not constructed numerically (the witnesses are over the tuple's variables, as in rounds 33 and 38).
3. Rounds 33 and 38 remain correct on the zero-lamport branch; `deposit_layer1_33` and `deposit_layer1_38` are superseded by `deposit_layer1_40_rollover` and `deposit_layer1_40_genesis` for the System-created modes (their antecedents are strictly stronger).
4. The program-owned-page deposit statements of rounds 29 and 34 and the `ExistingSamePage` deposit are unaffected (they use no helper link).

## Validation

`origin/future-version` fetched; already contained in the branch. Environment X21, pin 25693841f3e, lane overlay first, then the read-only overlays (ordered list in LEAN-PATH.txt, as in round 39). 43 new Lean modules, each compiled in its final form on the build host in a capped slot (MemoryHigh 6 GiB, MemoryMax 8 GiB, MemorySwapMax 0, one job at a time, Lean with one worker and 7000 MiB), in dependency order; no module was edited after a dependent compiled. Every cited attempt exit 0; peak RSS at most 4,928,796 KiB, swap 0, wall time at most 3.5 s. Failed attempts of changed sources (exit 1, not cited): `BFIX40-AspisCanonDecomp40-01`, `-02` (a reserved word as a local name), AspisGenesisSysExtras40 (three attempts: two typing errors), AspisGenesisSysLink40-090028 (a renamed lemma), AspisGenesisSysConsistency40-091040 (a missing import), AspisGenesisSysJoint40T-091401 (a `subst` direction), AspisSysLeg40-090749 (a misspelt hypothesis), AspisRolloverPrepare40 (three attempts: stale closing lines), AspisRolloverWorld40-091859, AspisRolloverSites40-091929, AspisRolloverAntecedent40-091933 (missing predecessor), AspisRolloverExtras40-092020, AspisRolloverJoint40T (four attempts) and AspisRolloverJoint40A (three attempts) (slice lemma name, a variable eliminated by `cases`). The clause modules were produced by a name-substitution script from the committed round 30 and 38 sources; the generated files are the committed sources. Reused unchanged: all round 13 to 39 objects, in particular the round 33 and round 38 witnesses. No byte list, tree or hash was evaluated; no package-wide build, adversarial or runtime suite was run; `decide` occurs only on the small index facts inherited from round 38 and on two numeral comparisons in `numeric_domains_satisfiable40`.

## Handoff

Established: the canonical decomposition and its uniqueness; the restated `HelperLink40`, `LastSystemCopyRow40`, `ReadBack40`, `SysMetas40` (genesis and rollover); `deposit_layer1_40_genesis`, `deposit_layer2_plug40_genesis`, `deposit_layer1_40_rollover`, `deposit_layer2_plug40_rollover` relative to row S; six one-tuple joint witnesses, one per mode and helper branch (`genesis_system_witness40c/t/a`, `rollover_system_witness40rc/rt/ra`). Assumptions: discharged none; retained row S, `HelperLink40` as a candidate link and the adopted rows named above; changed the all-decompositions premises to the canonical decomposition. Next: the lead's decision on lifting the System-created modes (row S and `HelperLink40` remain open), the remaining items at the end of round 38 (adoption of the builder projections and of the copy-out row at the occurrence, several roots, other execution kinds), and the final coherent replay.

landing check exits 0.

Status: target not yet established.
