# Round 14 theorem inventory

Full statements, definitions and proof bodies are reproduced in STATEMENTS.md. Line numbers below are in the named Lean source. These are local source-helper, relative-composition and finite compatibility results.

| Theorem | Source | Establishes and limit |
|---|---|---|
| `assignments_functional14` | `AspisDepositConsistency14.lean:20` | Independent finite key/borrow assignment or cell interpretation theorem; no final Obs hypothesis. |
| `assignments_of_implication14` | `AspisDepositConsistency14.lean:27` | Independent finite key/borrow assignment or cell interpretation theorem; no final Obs hypothesis. |
| `key_assignments_from_totality14` | `AspisDepositConsistency14.lean:46` | Independent finite key/borrow assignment or cell interpretation theorem; no final Obs hypothesis. |
| `cells_at14` | `AspisDepositConsistency14.lean:68` | Independent finite key/borrow assignment or cell interpretation theorem; no final Obs hypothesis. |
| `borrow_assignments14` | `AspisDepositConsistency14.lean:88` | Independent finite key/borrow assignment or cell interpretation theorem; no final Obs hypothesis. |
| `master_lane_handles14` | `AspisDepositConsistency14.lean:99` | Independent finite key/borrow assignment or cell interpretation theorem; no final Obs hypothesis. |
| `whole_relative14` | `AspisDepositExecution14.lean:47` | Five emitted stages, HandlerSuccess10 and all unchanged round-10 antecedents for one execution, relative to named targets/rows/Obs. |
| `load_relative14` | `AspisDepositLoad14.lean:12` | Relative emitted load and master/root provenance; no later stage by itself. |
| `functional_singleton14` | `AspisDepositObsConsistent14.lean:10` | Independent complete finite observation/row compatibility check, with named key-return and supplied-handle domains; no final Obs hypothesis. |
| `other_assignments14` | `AspisDepositObsConsistent14.lean:41` | Independent complete finite observation/row compatibility check, with named key-return and supplied-handle domains; no final Obs hypothesis. |
| `obs_consistent13` | `AspisDepositObsConsistent14.lean:80` | Independent complete finite observation/row compatibility check, with named key-return and supplied-handle domains; no final Obs hypothesis. |
| `create_seeds_injective14` | `AspisDepositPdaConsistency14.lean:45` | Independent argument separation, row-implied bump extension or finite PDA assignment check; no hash evaluation. |
| `find_seeds_injective14` | `AspisDepositPdaConsistency14.lean:56` | Independent argument separation, row-implied bump extension or finite PDA assignment check; no hash evaluation. |
| `find_create_alignment14` | `AspisDepositPdaConsistency14.lean:68` | Independent argument separation, row-implied bump extension or finite PDA assignment check; no hash evaluation. |
| `pda_assignments14` | `AspisDepositPdaConsistency14.lean:90` | Independent argument separation, row-implied bump extension or finite PDA assignment check; no hash evaluation. |
| `clone_bytes14` | `AspisDepositPlan14.lean:51` | Byte-clone specification or relative transfer plan; no Token effect or handler success by itself. |
| `plan_relative14` | `AspisDepositPlan14.lean:64` | Byte-clone specification or relative transfer plan; no Token effect or handler success by itself. |
| `relative_whole_and_consistent14` | `AspisDepositRelativeWitness14.lean:31` | One common relative whole-antecedent witness plus its independent finite check; no Layer 1 clause or unconditional deployment claim. |
| `request_one14` | `AspisDepositRequestOne14.lean:11` | Reused POOL-HASH request correction/counterexample; no other Closed target or Layer 1 clause. |
| `old_request_target_false14` | `AspisDepositRequestOne14.lean:20` | Reused POOL-HASH request correction/counterexample; no other Closed target or Layer 1 clause. |
| `sliceComparisonTotality13_of_adopted` | `AspisDepositRows14.lean:8` | Adopted-predicate implication, conditional combinator return, or key-byte inverse; no helper/handler success. |
| `pubkeyEqTotality13_of_adopted` | `AspisDepositRows14.lean:12` | Adopted-predicate implication, conditional combinator return, or key-byte inverse; no helper/handler success. |
| `isOkAndTotality13_of_adopted` | `AspisDepositRows14.lean:16` | Adopted-predicate implication, conditional combinator return, or key-byte inverse; no helper/handler success. |
| `optionResultTotality13_of_adopted` | `AspisDepositRows14.lean:20` | Adopted-predicate implication, conditional combinator return, or key-byte inverse; no helper/handler success. |
| `asRefTotality13_of_adopted` | `AspisDepositRows14.lean:24` | Adopted-predicate implication, conditional combinator return, or key-byte inverse; no helper/handler success. |
| `five_premises_from_fixed14` | `AspisDepositRows14.lean:29` | Adopted-predicate implication, conditional combinator return, or key-byte inverse; no helper/handler success. |
| `is_ok_and_relative14` | `AspisDepositRows14.lean:39` | Adopted-predicate implication, conditional combinator return, or key-byte inverse; no helper/handler success. |
| `unwrap_default_relative14` | `AspisDepositRows14.lean:47` | Adopted-predicate implication, conditional combinator return, or key-byte inverse; no helper/handler success. |
| `key_bytes_injective14` | `AspisDepositRows14.lean:56` | Adopted-predicate implication, conditional combinator return, or key-byte inverse; no helper/handler success. |
| `select_relative14` | `AspisDepositSelect14.lean:20` | Relative ExistingSamePage selection; no plan/settlement by itself. |
| `delta_relative14` | `AspisDepositSettle14.lean:14` | Exact copy-byte projection, delta validator or relative settlement; no additional Ref borrow or deployed CPI claim. |
| `source_copy_bytes14` | `AspisDepositSettle14.lean:50` | Exact copy-byte projection, delta validator or relative settlement; no additional Ref borrow or deployed CPI claim. |
| `vault_copy_bytes14` | `AspisDepositSettle14.lean:57` | Exact copy-byte projection, delta validator or relative settlement; no additional Ref borrow or deployed CPI claim. |
| `settle_relative14` | `AspisDepositSettle14.lean:64` | Exact copy-byte projection, delta validator or relative settlement; no additional Ref borrow or deployed CPI claim. |
| `zero_scan14` | `AspisDepositTokenImages14.lean:21` | Symbolic byte scan or positive mint/token parser from explicit constructors; no account borrow/handler success. |
| `zero_slice14` | `AspisDepositTokenImages14.lean:60` | Symbolic byte scan or positive mint/token parser from explicit constructors; no account borrow/handler success. |
| `coption_pubkey_zero14` | `AspisDepositTokenImages14.lean:65` | Symbolic byte scan or positive mint/token parser from explicit constructors; no account borrow/handler success. |
| `coption_u64_zero14` | `AspisDepositTokenImages14.lean:78` | Symbolic byte scan or positive mint/token parser from explicit constructors; no account borrow/handler success. |
| `mint_parses14` | `AspisDepositTokenImages14.lean:92` | Symbolic byte scan or positive mint/token parser from explicit constructors; no account borrow/handler success. |
| `token_parses14` | `AspisDepositTokenImages14.lean:109` | Symbolic byte scan or positive mint/token parser from explicit constructors; no account borrow/handler success. |
| `unique_eight14` | `AspisDepositUnique14.lean:9` | Actual eight-key duplicate scan from injectivity and the adopted rows; no SDK-return assumptions for helpers. |
