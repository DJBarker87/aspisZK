Consumer: Layer 2, through `deposit_layer2_plug11`; the withdrawal consequence is `withdraw_layer2_with_debit24`, with the same physical-transaction, solvency and positive-debit conclusion as `withdraw_layer2_with_debit22`.
Answer (3): `withdraw_layer1_24 : Statement24` and `relative_whole_and_consistent24` compile. The joint witness includes the whole antecedent and the complete Layer 1 conclusion for ONE execution, relative to round 22's Closed22c targets and finite-consistent primitive observations. The new universal `poolThenSomeUsize24` equation is a **candidate std premise**. The V1 registry-entry claim additionally uses the **candidate legacy-policy case restriction** `LegacyRegistryMode24`, proved for the joint witness. No suspension is lifted.

# Round 24 — withdrawal clauses, derived write admission and joint conclusion

20 November 2026. Status: target not yet established.

Statement22's conclusion is discharged clause by clause under the premises below. `withdraw_layer1_18_24` proves the full earlier Statement18 under the candidate std equation alone. Statement24 gives the complete Statement22 conclusion under that equation and the explicit legacy-mode restriction. No physical conclusion, source-site success, instruction, verifier key, returned value or write guard is added as a hypothesis.

The V1-only registration clause is proved under a named extra configuration premise. The emitted authentication function also has a V2 branch. This round does not establish the unrestricted V1-only registration claim or classify it false without a complete counterexample. The physical result and Layer 2 consumer do not require the legacy-mode restriction.

[Full statements and proofs](BORROW-FIX-ROUND24-20261118-evidence/STATEMENTS.md), [theorem locations and kinds](BORROW-FIX-ROUND24-20261118-evidence/THEOREMS.md), [every hypothesis and its justification](BORROW-FIX-ROUND24-20261118-evidence/PREMISES.md), [compile receipts](BORROW-FIX-ROUND24-20261118-evidence/COMPILES.json), [exact-source final manifest](BORROW-FIX-ROUND24-20261118-evidence/FINAL.json), [axiom audit](BORROW-FIX-ROUND24-20261118-evidence/AXIOMS.md), [ordered search path](BORROW-FIX-ROUND24-20261118-evidence/LEAN-PATH.txt).

## Clause results

Each listed clause has its own module and clean compile receipt, from the same WithdrawAntecedent18. SourceProjection24 and CallProjection24 retain the common successful source snapshots. Source inputs and plan uniqueness are proved, so the final conjunction uses one handler's values.

| Clause | Theorem | Classification |
|---|---|---|
| Accepted depth | depth24 | Proved from the antecedent |
| Signed Token instruction, ordered account infos and signer seeds | signed_instruction24 | Proved under candidate std equation |
| Token program, vault, mint, destination, authority and TransferChecked fields | token_instruction24 | Proved under candidate std equation |
| Exact positive debit amount and decoded operation | debit_amount24 | Proved under candidate std equation |
| Vault PDA, stored bump and full seed list | vault_pda24 | Proved under candidate std equation |
| Authority PDA and signer seed list including its actual bump | authority_pda24 | Proved under candidate std equation |
| Registered verifier key and V1 entry borrow/decode | registered_key24 | Proved under candidate std equation and named candidate legacy-mode restriction |
| Verifier instruction, request data and seven read-only metas | verifier_instruction24 | Proved under candidate std equation |
| Successful combined verifier call outcome | verifier_outcome24 | Proved under candidate std equation |
| Once-read reported return program, checked against selected verifier/key 9 | return_program24 | Proved under candidate std equation |
| The same once-read bytes, boxed allocation and result decode | return_bytes24 | Proved under candidate std equation |
| Exact singleton scoped Token receipt | receipts24 | Proved under candidate std equation |
| RootSuccess | root_success24 | Proved from the antecedent |
| Endpoints4 | endpoints24 | Proved under candidate std equation |
| Frames4 | frames24 | Proved under candidate std equation; write admission derived |
| Nested4 | nested24 | Proved under candidate std equation |
| TokenEffects4 | token_effects24 | Proved under candidate std equation |
| Scope4 | scope24 | Proved under candidate std equation |

The candidate std equation supplies the opaque checkpoint-selector value needed to identify the successful 17-account layout. It has no account or execution arguments. Its exact return equation, pinned Rust source hash and HM-C classification are in PREMISES.md and the new contract module. It is not claimed adopted by the existing owner decisions.

LegacyRegistryMode24 concerns only the loaded policy's flags. It is a candidate case restriction, not a universal runtime claim. The joint witness's MasterValue12 has flags zero; deterministic load equality proves the restriction for that same invocation. No successful registry decode or registered-key equality is included in this premise.

## Physical admission and the two CPI frames

`write_physical_admission24` derives all four numerical/physical guards. The adopted METAS-form Token row leaves lane 2, page 3 and marker 4 untouched. At the verifier call, the already present read-only row covers every key: all seven matching metas are read-only, and an unpassed key has no writable matching meta. `readonly_unpassed24` proves its explicit METAS-form unpassed projection; `verifier_frame24` proves equality of the verifier's physical pre/post account maps.

The emitted fit checks provide the lane, root, filled-count and marker ranges and payload lengths. Carried entry borrows supply the actual physical lengths. The CPI frames preserve those lengths until writing starts; exact write semantics preserve other accounts, and the root overwrite preserves page length for the following filled-count write. No WritePhysicalAdmission24 premise remains. The deposit's accepted WritePhysicalAdmission16 result is reused unchanged; its earlier Frames4 gap is not reintroduced at either withdrawal CPI.

`physical24` assembles the six independently compiled physical clauses. `withdraw_layer1_18_24` joins them to the same source-determined values, receipt and PDAs. `withdraw_layer1_24` additionally joins the registered V1 entry and the exact single return-data observation. These are conditional source/runtime refinements, not proofs of the external Token implementation, the verifier's internal acceptance reasons, or source-to-ELF fidelity.

## Joint witness and Layer 2

`relative_whole_and_consistent24` reuses `relative_whole_and_consistent22c`. It retains the thirteen Closed22c computation targets, exact-width tuple domains, adopted boundary inputs and primitive Obs22 boundary. Independent ObsConsistent21 and allocation consistency still precede Obs22. Completed24 now contains Completed22, the derived legacy-mode predicate, and the entire Layer1Conclusion24 for the same constructed root. The signed settlement remains vault 1 to 0 and destination 0 to 1. `then_some_observation24` connects the candidate universal equation to the witness's finite true/16 observation.

`withdraw_layer2_with_debit24` uses the now-proved Statement18 projection. Its transaction assumptions are unchanged: committed sole root, runtime custody preprocessing, root enumeration, threading, receipt assembly and one Pool call. It concludes PhysicalTransaction, the solvency inequality and an exact positive debit. It assumes no Layer 1 theorem and needs no legacy-mode restriction.

The remaining trust decision is adoption of the new universal std return equation. Generalizing the V1-only registration conclusion to nonzero policy modes is separate work. The source-computation targets and deployed-observation join retained by the relative witness remain as recorded in round 22. These limitations prevent treating this as an unconditional deployed release result.

## Validation and scope

Origin/future-version was merged first and checked again before landing; base `256e2410370`. All 47 new Lean source hashes have clean receipts in the X21 environment at pin `25693841f3e`, overlay first and read-only references thereafter. The final import audit is BFIX24-audit-01. The two later source-comment classification updates have their own exact-source receipts, BFIX24-then-row-03 and BFIX24-joint-02. Unchanged successful compiles are reused.

COMPILES.json records all 113 compile attempts, including unsuccessful source-proof iterations. FINAL.json selects only clean exact-source evidence. Every compile used an 8 GiB cap, 6 GiB MemoryHigh and zero swap allowance; recorded swap is zero. Largest final peak RSS is 5,050,056 KiB. No limits were raised. The failed proof iterations were replaced by symbolic byte lemmas, product/residual inversion, coherent observation tuples and direct source-fact matching. No package-wide build, concrete tree/hash normalization, dense arithmetic gate, adversarial/runtime suite or SBF rebuild was run. The existing runner and reference caches were reused; the lane footprint is 142 MiB.

Final axiom closures contain only propext, Classical.choice, Quot.sound and 63 mapped pinned emitted declarations. Full literal outputs and every declaration's trust row are published in the evidence. No new axiom is declared.

Out of scope: other execution kinds; P1-ACC, STATE-RAW and VAULT-CONFIG re-establishments; installing the corrected failed-transaction relation. No suspension is lifted. Any lift requires the lead's review of the complete Layer 1 theorem and its joint satisfier, with the candidate premises and exact case scope visible.

landing check exits 0.

Status: target not yet established.
